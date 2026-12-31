"""Work units: self-describing computations that can run anywhere and be brought back.

A *unit* is a JSON file::

    {"id": "thin-A3-3x11", "kind": "thin-lp", "params": {...},
     "resources": {"partition": "gpu", "gpus": 1, "cpus": 8, "mem_gb": 120, "hours": 6},
     "why": "one sentence: which question of ROADMAP.md this answers"}

``run_unit`` executes it into an output directory and writes

* ``result.json``: the unit, the outcome (numbers a human would quote), timings and provenance
  (git commit, package version, host, library versions, devices);
* ``log.txt``: progress lines;
* artifacts named in the result (certificates as ``.npz``, class lists, witnesses);
* ``MANIFEST.sha256``: checksums of every file, written last.  A directory without it is an
  unfinished run.

``ingest`` checks the manifest and files the result under ``results/<id>/`` (artifacts above
``max_artifact_mb`` stay where they are and are referenced by path and checksum).

Unit kinds are registered in ``KINDS``; each is a function ``(params, outdir, log) -> dict``.
"""
from __future__ import annotations

import hashlib
import json
import os
import platform
import re
import shutil
import socket
import subprocess
import sys
import time
import traceback
from fractions import Fraction
from pathlib import Path

import numpy as np

from . import __version__


def provenance() -> dict:
    info = {"package": __version__, "python": sys.version.split()[0], "host": socket.gethostname(),
            "platform": platform.platform(), "numpy": np.__version__,
            "time_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            "slurm_job": os.environ.get("SLURM_JOB_ID"), "container": os.environ.get("GOL_DENSITY_IMAGE")}
    # Which code ran: an installed copy inside a container image, or a source checkout.
    root = Path(__file__).resolve().parents[2]
    info["code_source"] = "checkout" if (root / "pyproject.toml").exists() else "installed"
    image_commit = Path("/opt/gol-density/COMMIT")
    if image_commit.exists():
        info["image_commit"] = image_commit.read_text().strip()
    info["git_commit"] = os.environ.get("GOL_DENSITY_COMMIT")
    info["git_dirty"] = os.environ.get("GOL_DENSITY_DIRTY")
    if info["code_source"] == "checkout" and not info["git_commit"]:
        try:
            def git(*a):
                return subprocess.run(["git", "-C", str(root), *a], capture_output=True, text=True).stdout.strip()
            info["git_commit"] = git("rev-parse", "HEAD") or None
            info["git_dirty"] = bool(git("status", "--porcelain", "-uno"))
        except Exception:
            pass
    if info["code_source"] == "installed" and not info["git_commit"]:
        info["git_commit"] = info.get("image_commit")
    try:
        import highspy
        info["highs"] = ".".join(str(v) for v in (highspy.HIGHS_VERSION_MAJOR, highspy.HIGHS_VERSION_MINOR,
                                                  highspy.HIGHS_VERSION_PATCH))
    except Exception:
        pass
    try:
        import torch
        info["torch"] = torch.__version__
        if torch.cuda.is_available():
            info["gpus"] = [torch.cuda.get_device_name(i) for i in range(torch.cuda.device_count())]
    except Exception:
        pass
    return info


# ---------------------------------------------------------------------------------------------
# unit kinds
# ---------------------------------------------------------------------------------------------

def _frac(v, limit=5000):
    f = Fraction(float(v)).limit_denominator(limit)
    return str(f) if abs(float(f) - float(v)) < 1e-8 else None


def _time_left(params: dict, log=None) -> float | None:
    """Seconds a solver may still use: the unit's ``time_limit`` and the job's deadline (minus
    ``deadline_reserve`` for the certificate bound and the files: 30 min, or 8% of a job shorter than
    6 h but at least 10 min), whichever is less."""
    tl = params.get("time_limit")
    dl = params.get("_deadline")
    if dl:
        reserve = params.get("deadline_reserve")
        if reserve is None:               # 30 min, or 8% of a short job (but at least 10 min)
            reserve = min(1800.0, max(600.0, 0.08 * float(params.get("_job_seconds", 1e9))))
        left = float(dl) - time.time() - float(reserve)
        tl = left if tl is None else min(float(tl), left)
    return None if tl is None else float(tl)


def _checkpointer(path: Path, lp, log):
    """A PDHG checkpoint callback writing ``path`` atomically (y and mu in float64)."""
    def save(y, mu, info):
        tmp = path.with_name(path.name + ".tmp")
        with open(tmp, "wb") as f:
            np.savez(f, y=np.asarray(y, dtype=np.float64), mu=np.asarray(mu, dtype=np.float64),
                     N=lp.N, nv=lp.nv, **{k: v for k, v in info.items() if np.isscalar(v)})
        os.replace(tmp, path)
        log(f"  checkpoint {path.name}: iteration {info.get('iterations')}"
            + (f", kkt {info['kkt']:.2e}" if "kkt" in info else ""))
    return save


def _resume(path: Path, lp, log) -> dict:
    """Warm-start arguments from a checkpoint of the same LP, if there is one."""
    if not path.exists():
        return {}
    z = np.load(path)
    if int(z["N"]) != lp.N or int(z["nv"]) != lp.nv:
        log(f"  {path.name} is for another LP; ignored")
        return {}
    log(f"  resuming from {path.name} (iteration {int(z['iterations']) if 'iterations' in z else '?'})")
    kw = {"y0": z["y"], "mu0": z["mu"].astype(np.float64), "omega0": float(z["omega"]) if "omega" in z else None}
    if "eta" in z:                       # checkpoints from 2026-12-01 on: resume as from a restart
        kw.update(it0=int(z["iterations"]), eta0=float(z["eta"]))
    return kw


_FINAL = ("Optimal", "Converged")


def _thin_row_complete(row: dict, params: dict) -> bool:
    """A row that a resubmission of the unit does not have to redo."""
    if "value" not in row:
        return params.get("solver") == "none" and row.get("status") != "NotStarted" and "words" in row
    if row.get("status") not in _FINAL:
        return False
    return not (params.get("exact") == "vertex" and (row.get("exact") or {}).get("interrupted"))


def _save_basis(path: Path, lp, sol):
    """The optimal basis and the float solution, so that a resubmission skips the solve."""
    tmp = path.with_name(path.name + ".tmp")
    with open(tmp, "wb") as f:
        np.savez(f, col_status=sol.info["col_status"], row_status=sol.info["row_status"], y=sol.y,
                 mu=sol.mu if sol.mu is not None else np.zeros(0), N=lp.N, nv=lp.nv, value=sol.value,
                 bound=sol.bound, max_violation=sol.max_violation, seconds=sol.seconds, status=sol.status)
    os.replace(tmp, path)


def _load_basis(path: Path, lp, log):
    from .thin.solve import Solution

    z = np.load(path)
    if int(z["N"]) != lp.N or int(z["nv"]) != lp.nv:
        log(f"  {path.name} is for another LP; ignored")
        return None
    log(f"  optimal basis loaded from {path.name} (the solve is not repeated)")
    mu = z["mu"] if len(z["mu"]) else None
    return Solution(value=float(z["value"]), y=z["y"], mu=mu, status=str(z["status"]),
                    seconds=float(z["seconds"]), bound=float(z["bound"]), max_violation=float(z["max_violation"]),
                    info={"col_status": z["col_status"], "row_status": z["row_status"], "from_basis_file": True})


def unit_thin_lp(params: dict, outdir: Path, log) -> dict:
    """Coupled thin LP for one sector and a list of heights.

    params: width (3), heights [..], sector ("A3"), extra_classes [hex], restrict_classes [hex] or a
    file, max_glue, rot (true), solver ("ipm" | "pdlp" | "pdhg" | "none"), pdhg_algorithm ("average" (default) | "halpern"), tol, devices, max_iter,
    time_limit, exact ("none" | "vertex" | "bf"), target ("1/2"), report_allowed ("A3"),
    save_certificate (false), save_support (true), lp_cache (directory).

    ``lp_cache``: the enumerated LP of each height is stored there and reused, keyed by the sector
    and options.  With ``solver: "none"`` the unit only enumerates (a CPU job that prepares a GPU
    job).
    """
    from . import allowed as allowed_mod
    from .thin import exact as E
    from .thin import lp as L
    from .thin import solve as S
    from .thin import words as W

    width = int(params.get("width", 3))
    spec = params.get("sector", "A3")
    extra = allowed_mod.parse_classes(params.get("extra_classes"))
    restrict = params.get("restrict_classes")
    if isinstance(restrict, str) and restrict.endswith(".json"):
        # a class list in a file, looked up as given, then next to the unit file
        cands = [Path(restrict), Path(params.get("_unit_dir", ".")) / restrict]
        found = next((c for c in cands if c.exists()), None)
        if found is None:
            raise FileNotFoundError(f"class list {restrict} not found (tried {[str(c) for c in cands]})")
        restrict = [int(c, 16) if isinstance(c, str) else int(c) for c in json.load(open(found))]
    elif restrict is not None:
        restrict = allowed_mod.parse_classes(restrict)
    max_glue = int(params.get("max_glue", 1))
    rot = bool(params.get("rot", True))
    solver = params.get("solver", "ipm")
    report_allowed = params.get("report_allowed", spec.replace("+g", "") if spec != "full" else "A3")
    sector = W.make_sector(spec, extra, restrict, max_glue)
    T = W.row_triples(width, sector)
    ml = sector.max_limited if sector.limited is not None else None
    log(f"sector {sector.name}: {len(T)} row triples; windows allowed {int(sector.allowed.sum())}"
        + (f", limited {int(sector.limited.sum())} (max {ml} per word)" if ml is not None else ""))
    rows = []
    cache = os.path.expandvars(params.get("lp_cache") or "")
    cache = Path(cache) if cache and not cache.startswith("$") else None      # unset variable: no cache
    key = hashlib.sha1(sector.allowed.tobytes() + (sector.limited.tobytes() if ml is not None else b"")
                       + repr((ml, rot, params.get("hkey"), params.get("vkey"))).encode()).hexdigest()[:12]
    done = {(r.get("width"), r.get("height")): r for r in (params.get("_previous") or {}).get("rows", [])
            if _thin_row_complete(r, params)}
    save_partial = params.get("_save_partial") or (lambda outcome: None)
    heights = [int(k) for k in params["heights"]]
    for n, k in enumerate(heights):
        if (width, k) in done:
            log(f"{width}x{k}: finished in an earlier run of this unit; kept")
            rows.append(done[(width, k)])
            continue
        t0 = time.time()
        cfile = cache / f"lp_{width}x{k}_{key}.npz" if cache else None
        # An LP that is not cached is built only while at least ``build_min_fraction`` (0.5) of the
        # job is left: the build has no checkpoints, and a job killed in it loses the build.  The
        # next job of the chain starts with it (2026-12-03).
        job = params.get("_job_seconds")
        if job and not (cfile is not None and cfile.exists()) and (left := _time_left(params)) is not None \
                and left < float(params.get("build_min_fraction", 0.5)) * float(job):
            log(f"{width}x{k}: LP not cached and {left / 3600:.1f} h of the job left; "
                f"it is built at the start of the next job")
            rows += [done.get((width, h), {"width": width, "height": h, "status": "NotStarted"})
                     for h in heights[n:]]
            break
        if cfile is not None and cfile.exists():
            lp = L.ThinLP.load(cfile)
            log(f"{width}x{k}: LP loaded from {cfile}")
        else:
            lp = L.build_lp(width, int(k), T, rot=rot, max_limited=ml,
                            hkey=params.get("hkey"), vkey=params.get("vkey"))
            if cfile is not None:
                cache.mkdir(parents=True, exist_ok=True)
                lp.save(cfile)
        t_build = time.time() - t0
        log(f"{width}x{k}: {lp.n_all} words, {lp.N} orbit rows, {lp.nv} variables ({lp.nZ} rotation); "
            f"ready in {t_build:.0f}s")
        if solver == "none":
            rows.append({"width": width, "height": int(k), "words": int(lp.n_all), "orbit_rows": int(lp.N),
                         "variables": int(lp.nv), "seconds_build": t_build, "lp_file": str(cfile)})
            save_partial({"sector": sector.name, "rot": rot, "solver": solver, "rows": list(rows)})
            continue
        time_limit = _time_left(params, log)
        if time_limit is not None and time_limit < float(params.get("min_solve_seconds", 60)):
            log(f"{width}x{k}: not solved, the job's time is used up")
            rows.append({"width": width, "height": int(k), "words": int(lp.n_all), "orbit_rows": int(lp.N),
                         "variables": int(lp.nv), "seconds_build": t_build, "status": "NotStarted"})
            continue
        kw = {}
        ckpt = outdir / f"ckpt_{width}x{k}.npz"
        if solver == "pdhg":
            kw = dict(tol=float(params.get("tol", 1e-8)), devices=params.get("devices"),
                      max_iter=int(params.get("max_iter", 500000)), time_limit=time_limit, log=log,
                      log_every=0.0 if params.get("verbose") else float(params.get("log_every", 900)),
                      checkpoint=_checkpointer(ckpt, lp, log),
                      checkpoint_every=float(params.get("checkpoint_every", 3600)),
                      algorithm=params.get("pdhg_algorithm", "average"))
            kw.update(_resume(ckpt, lp, log))
        else:
            kw = dict(tol=params.get("tol"), threads=params.get("threads"), time_limit=time_limit,
                      crossover=params.get("exact") == "vertex",
                      log_file=str(outdir / f"highs_{width}x{k}.log") if params.get("solver_log") else None)
        bfile = outdir / f"basis_{width}x{k}.npz"
        if params.get("exact") == "vertex" and solver != "pdhg" and bfile.exists() \
                and (sol := _load_basis(bfile, lp, log)) is not None:
            pass                          # the optimal basis of an earlier run of this unit
        else:
            sol = S.solve(lp, solver, **kw)
            if params.get("exact") == "vertex" and sol.status == "Optimal" and "col_status" in sol.info:
                _save_basis(bfile, lp, sol)
        if solver == "pdhg":
            if sol.status == "Converged":
                ckpt.unlink(missing_ok=True)
            else:                         # resubmitting the unit continues from here
                # the raw dual iterate (sol.mu is normalized for the certificate)
                _checkpointer(ckpt, lp, log)(sol.y, sol.info.get("mu_raw", sol.mu),
                                             {"omega": sol.info.get("omega", 1.0), "eta": sol.info.get("eta", 1.0),
                                              "iterations": sol.info.get("iterations", 0)})
        row = {"width": width, "height": int(k), "words": int(lp.n_all), "orbit_rows": int(lp.N),
               "variables": int(lp.nv), "rotation_variables": int(lp.nZ), "value": sol.value,
               "value_fraction_guess": _frac(sol.value), "bound": sol.bound, "max_violation": sol.max_violation,
               "status": sol.status, "seconds_build": t_build, "seconds_solve": sol.seconds,
               "solver_info": {a: b for a, b in sol.info.items() if not isinstance(b, np.ndarray)}}
        log(f"{width}x{k}: value {sol.value:.9f}, verified bound {sol.bound:.9f} "
            f"(max violation {sol.max_violation:.2e}); {sol.status}; solve {sol.seconds:.0f}s")
        if width == 3 and sol.mu is not None and params.get("save_support", True):
            rep = S.glue_report(lp, sol.mu, report_allowed)
            row["outside_" + report_allowed] = {"frequency": rep["frequency"], "classes": rep["classes"][:40]}
            row["support_classes"] = rep["support_classes"]
            log(f"{width}x{k}: outside {report_allowed}: frequency {rep['frequency']:.6f}, "
                + ", ".join(f"{c} {m:.2e}" for c, m in rep["classes"][:8]))
        exact = params.get("exact", "none")
        if exact == "vertex":
            vr = E.vertex_certificate(lp, sol.info["col_status"], sol.info["row_status"], log=log,
                                      rounds=int(params.get("refine_rounds", 4000)),
                                      max_bits=int(params.get("refine_max_bits", 1 << 18)),
                                      state_file=outdir / f"refine_{width}x{k}.pkl",
                                      time_left=lambda: _time_left(params),
                                      checkpoint_every=float(params.get("checkpoint_every", 1800)))
            row["exact"] = {"method": "vertex", "ok": vr.ok, "message": vr.message, "rounds": vr.rounds}
            if vr.interrupted:
                row["exact"]["interrupted"] = True
                log(f"{width}x{k}: {vr.message}")
            if vr.ok:
                cert = E.to_integer_certificate(vr.yq)
                worst, n = E.verify_exact(lp, T, cert, ml)
                row["exact"].update(value=str(vr.value), verified_on_all_words=bool(worst <= 0), words_checked=n,
                                    max_denominator_digits=len(str(vr.max_denominator)),
                                    common_denominator_digits=len(str(cert.den)))
                log(f"{width}x{k}: exact vertex value {vr.value}; verified on all {n} words: {worst <= 0}")
                (outdir / f"refine_{width}x{k}.pkl").unlink(missing_ok=True)
                if worst <= 0 and params.get("save_certificate"):
                    f = outdir / f"exact_cert_{width}x{k}.npz"
                    np.savez_compressed(f, y=np.array([str(int(v)) for v in cert.y]), den=str(cert.den),
                                        oH=lp.oH, oV=lp.oV, orbs=lp.orbs)
                    row["exact"]["certificate"] = f.name
        elif exact == "bf":
            target = Fraction(params.get("target", "1/2"))
            bf = E.bellman_ford_certificate(lp, T, sol.y, target, Q=int(params.get("Q", 1 << 24)), max_limited=ml)
            row["exact"] = {"method": "bellman-ford", "target": str(bf.c), "valid": bf.valid, "passes": bf.passes,
                            "cycle_len": bf.cycle_len, "cycle_excess": float(bf.cycle_excess)}
            log(f"{width}x{k}: Bellman-Ford at c = {bf.c} ({float(bf.c):.9f}): "
                + ("EXACT CERTIFICATE" if bf.valid else f"positive cycle of {bf.cycle_len} words"))
        if params.get("save_certificate") and exact != "vertex":
            f = outdir / f"cert_{width}x{k}.npz"
            np.savez_compressed(f, y=sol.y, oH=lp.oH, oV=lp.oV, orbs=lp.orbs)
            row["certificate"] = f.name
        rows.append(row)
        save_partial({"sector": sector.name, "rot": rot, "solver": solver, "rows": list(rows)})
    return {"sector": sector.name, "rot": rot, "solver": solver, "rows": rows}


def unit_family_closure(params: dict, outdir: Path, log) -> dict:
    """Closure tests for translation families.  params: families [[a, b], ...], allowed ("A3"),
    threads, depth (16), core_tool ("fam_core_fast"), keep_core (false)."""
    from . import ctools

    out = []
    done = {(r["params"]["a"], r["params"]["b"]): r for r in (params.get("_previous") or {}).get("closures", [])
            if not r.get("interrupted")}
    for a, b in params["families"]:
        if (int(a), int(b)) in done:
            log(f"family ({a},{b}): finished in an earlier run of this unit; kept")
            out.append(done[(int(a), int(b))])
            continue
        try:
            r = ctools.family_closure(int(a), int(b), params.get("allowed", "A3"), outdir,
                                      threads=int(params.get("threads", os.cpu_count() or 4)),
                                      depth=int(params.get("depth", 16)),
                                      core_tool=params.get("core_tool", "fam_core_fast"),
                                      keep_core=bool(params.get("keep_core", False)),
                                      deadline=params.get("_deadline"), reserve=params.get("tool_reserve"))
        except ctools.ToolInterrupted as e:
            log(f"family ({a},{b}): {e}; resubmit to continue")
            out.append({"params": {"a": int(a), "b": int(b)}, "interrupted": True})
            break
        log(f"family ({a},{b}): density <= 1/2: {r.density_le_half}; core {r.core_states}; "
            f"{r.codes_on_cycles} codes on density-1/2 cycles; new classes {r.new_classes} ({r.seconds:.0f}s)")
        out.append(r.to_json())
    fin = [r for r in out if not r.get("interrupted")]
    return {"closures": out, "any_new_classes": any(r["new_classes"] for r in fin),
            "all_density_le_half": all(r["density_le_half"] for r in fin)}


def unit_vperiod_closure(params: dict, outdir: Path, log) -> dict:
    """Closure tests for vertical periods.  params: periods [..], allowed, threads, hashbits."""
    from . import ctools

    out = []
    done = {r["params"]["p"]: r for r in (params.get("_previous") or {}).get("closures", [])
            if not r.get("interrupted")}
    for p in params["periods"]:
        if int(p) in done:
            log(f"vertical period {p}: finished in an earlier run of this unit; kept")
            out.append(done[int(p)])
            continue
        try:
            r = ctools.vperiod_closure(int(p), params.get("allowed", "A3"), outdir,
                                       threads=int(params.get("threads", os.cpu_count() or 4)),
                                       hashbits=params.get("hashbits"),
                                       deadline=params.get("_deadline"), reserve=params.get("tool_reserve"))
        except ctools.ToolInterrupted as e:
            log(f"vertical period {p}: {e}; resubmit to continue")
            out.append({"params": {"p": int(p)}, "interrupted": True})
            break
        log(f"vertical period {p}: density <= 1/2: {r.density_le_half}; max potential {r.max_potential}; "
            f"{r.codes_on_cycles} codes on density-1/2 cycles; new classes {r.new_classes} ({r.seconds:.0f}s)")
        out.append(r.to_json())
    fin = [r for r in out if not r.get("interrupted")]
    return {"closures": out, "any_new_classes": any(r["new_classes"] for r in fin),
            "all_density_le_half": all(r["density_le_half"] for r in fin)}


def unit_hall_family(params: dict, outdir: Path, log) -> dict:
    """The matching conjecture H1 in translation families (track B): no Hall violator among all
    configurations and stator sets invariant under (a, b).  params: families [[a, b], ...],
    threads, adjacency ("king"), keep_core (false), engine ("c" | "python"), core_dir (directories
    with finished fam_core_<a>_<b>.u64 files, e.g. the run directories of closure units, used when
    present; ``$GOL_DENSITY_RUNS`` is the runs directory in a cluster job).

    The core (states on bi-infinite walks; independent of any allowed set) comes from
    ``csrc/fam_core_fast``.  The labelled graph and its longest paths: ``csrc/hall_fam`` (default;
    one byte per labelled state: 22 GB for (10,1), checkpointed for deadlines) or
    :func:`gol_density.hall.family_hall_test` (NumPy edge lists, about 100 bytes per labelled edge).
    """
    import resource

    from . import ctools, hall

    out = []
    done = {(r["a"], r["b"]): r for r in (params.get("_previous") or {}).get("families", [])
            if not r.get("interrupted")}
    for a, b in params["families"]:
        a, b = int(a), int(b)
        if (a, b) in done:
            log(f"family ({a},{b}): finished in an earlier run of this unit; kept")
            out.append(done[(a, b)])
            continue
        t0 = time.time()
        core_file = outdir / f"fam_core_{a}_{b}.u64"
        dirs = params.get("core_dir") or []
        for d in [dirs] if isinstance(dirs, str) else dirs:
            given = Path(os.path.expandvars(d)) / f"fam_core_{a}_{b}.u64"
            if given.exists() and not (given.parent / (given.name + ".ckpt")).exists():
                core_file = given
                break
        if not core_file.exists():
            try:
                ctools.family_closure(a, b, "A3", outdir, threads=int(params.get("threads", os.cpu_count() or 4)),
                                      keep_core=True, save_cycles=False,
                                      deadline=params.get("_deadline"), reserve=params.get("tool_reserve"))
            except ctools.ToolInterrupted as e:
                log(f"family ({a},{b}): {e}; resubmit to continue")
                out.append({"a": a, "b": b, "holds": None, "interrupted": True})
                break
        log(f"family ({a},{b}): core {core_file.stat().st_size // 8} states ({time.time() - t0:.0f}s)")
        if params.get("engine", "c") == "c":
            try:
                rec = ctools.hall_family(a, b, core_file, outdir, threads=int(params.get("threads", os.cpu_count() or 4)),
                                         adjacency=params.get("adjacency", "king"),
                                         deadline=params.get("_deadline"), reserve=params.get("tool_reserve"))
            except ctools.ToolInterrupted as e:
                log(f"family ({a},{b}): {e}; resubmit to continue")
                out.append({"a": a, "b": b, "holds": None, "interrupted": True})
                break
            rusage = resource.RUSAGE_CHILDREN
        else:
            st = np.fromfile(core_file, dtype=np.uint64).astype(np.int64)
            res = hall.family_hall_test(a, b, core=hall.core_from_states(a, b, st),
                                        adjacency=params.get("adjacency", "king"))
            rec = {k: (bool(v) if isinstance(v, (bool, np.bool_)) else int(v) if isinstance(v, (int, np.integer)) else v)
                   for k, v in res.__dict__.items()}
            rec["engine"] = "python"
            rusage = resource.RUSAGE_SELF
        rec.update(seconds=time.time() - t0,
                   peak_rss_gib=resource.getrusage(rusage).ru_maxrss / (2 ** 30 if sys.platform == "darwin" else 2 ** 20))
        log(f"family ({a},{b}): H1 holds: {rec['holds']}; labelled states {rec['labelled_states']}, edges "
            f"{rec['labelled_edges']}; max lead {rec['max_lead']}; passes {rec['passes']} ({rec['seconds']:.0f}s, "
            f"peak {rec['peak_rss_gib']:.1f} GiB)")
        out.append(rec)
        if not params.get("keep_core", False) and core_file.parent == outdir:
            core_file.unlink(missing_ok=True)
    return {"families": out, "all_hold": all(r["holds"] for r in out if not r.get("interrupted"))}


def unit_lean_build(params: dict, outdir: Path, log) -> dict:
    """Build Lean targets with lake and record the outcome.  params: targets [..], threads (3),
    audit (true: run scripts/print_axioms.lean afterwards), root (repository root)."""
    here = Path.cwd()
    root = Path(params.get("root") or (here if (here / "lakefile.toml").exists()
                                       else Path(__file__).resolve().parents[2]))
    if not (root / "lakefile.toml").exists():
        raise FileNotFoundError(f"no lakefile.toml in {root}: run from the repository root or set params.root")
    env = dict(os.environ, LEAN_NUM_THREADS=str(params.get("threads", 3)))
    lake = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")
    out = {"targets": []}
    for tgt in params["targets"]:
        t0 = time.time()
        r = subprocess.run([lake, "build", tgt], cwd=root, env=env, capture_output=True, text=True)
        (outdir / f"lake_{tgt.replace('.', '_')}.log").write_text(r.stdout + r.stderr)
        ok = r.returncode == 0
        log(f"lake build {tgt}: {'ok' if ok else 'FAILED'} ({time.time() - t0:.0f}s)")
        out["targets"].append({"target": tgt, "ok": ok, "seconds": time.time() - t0})
    out["all_ok"] = all(t["ok"] for t in out["targets"])
    if params.get("audit", True) and out["all_ok"]:
        r = subprocess.run([lake, "env", "lean", "scripts/print_axioms.lean"], cwd=root, env=env,
                           capture_output=True, text=True)
        (outdir / "print_axioms.log").write_text(r.stdout + r.stderr)
        std = {"propext", "Classical.choice", "Quot.sound"}
        bad = [ln for ln in r.stdout.splitlines() if "depends on axioms" in ln
               and not set(ln.split("[")[-1].rstrip("]").replace(" ", "").split(",")) <= std]
        out["audit"] = {"ok": r.returncode == 0 and not bad, "nonstandard": bad,
                        "theorems": sum("depends on axioms" in ln for ln in r.stdout.splitlines())}
        log(f"axiom audit: {out['audit']}")
    return out


def unit_selftest(params: dict, outdir: Path, log) -> dict:
    """Check the installation on the machine that will run the big units.

    Solves a small coupled LP (A2, 3x6; value 39/77) with HiGHS and with the PDHG solver on the CPU,
    on every visible GPU separately, and with the rows split over all GPUs; runs one C closure
    test.  params: height (6), tol (1e-7).  Run this first on a new cluster or a new image.
    """
    from .thin import lp as L
    from .thin import solve as S
    from .thin import words as W

    k = int(params.get("height", 6))
    tol = float(params.get("tol", 1e-7))
    T = W.row_triples(3, W.make_sector("A2"))
    lp = L.build_lp(3, k, T, rot=True)
    ref = S.solve_highs(lp)
    log(f"HiGHS: 3x{k} A2 value {ref.value:.9f} ({ref.seconds:.1f}s)")
    out = {"reference": ref.value, "expected": 39 / 77 if k == 6 else None, "devices": {}}
    ok = abs(ref.value - 39 / 77) < 1e-8 if k == 6 else True
    try:
        import torch

        from . import pdhg
        devs = ["cpu"] + ([f"cuda:{i}" for i in range(torch.cuda.device_count())] if torch.cuda.is_available() else [])
        runs = [[d] for d in devs] + ([devs[1:]] if len(devs) > 2 else [])
        for dl in runs:
            name = ",".join(dl)
            sol = pdhg.solve_thin(lp, tol=tol, devices=dl)
            good = sol.status == "Converged" and abs(sol.value - ref.value) < 1e-5 and sol.bound >= ref.value - 1e-9
            ok &= good
            out["devices"][name] = {"value": sol.value, "bound": sol.bound, "iterations": sol.info["iterations"],
                                    "seconds": sol.seconds, "ok": good,
                                    "gpu": [torch.cuda.get_device_name(int(d.split(":")[1])) for d in dl
                                            if d.startswith("cuda")]}
            log(f"pdhg on {name}: value {sol.value:.9f}, bound {sol.bound:.9f}, {sol.info['iterations']} iterations, "
                f"{sol.seconds:.1f}s: {'ok' if good else 'MISMATCH'}")
    except ImportError:
        out["devices"] = "torch not installed"
        log("torch not installed: PDHG not tested")
    try:
        from . import ctools
        r = ctools.family_closure(5, 2, "A3", outdir, threads=2)
        out["ctools"] = {"ok": r.density_le_half and r.core_states == 41604 and not r.new_classes}
        ok &= out["ctools"]["ok"]
        log(f"C tools: family (5,2) closure {'ok' if out['ctools']['ok'] else 'MISMATCH'}")
    except FileNotFoundError as e:
        out["ctools"] = {"ok": False, "error": str(e)}
        ok = False
        log(f"C tools: {e}")
    out["all_ok"] = bool(ok)
    if not ok:
        raise RuntimeError(f"self-test failed: {json.dumps(out, default=str)}")
    return out


def unit_pdhg_bench(params: dict, outdir: Path, log) -> dict:
    """Seconds per PDHG iteration and peak GPU memory on several device layouts, for one LP.

    params: lp_file (an LP saved by a thin-lp unit's ``lp_cache``; ``$VAR`` expanded) or sector +
    height; iterations (640); layouts (list of device lists; default: 1, 2 and all GPUs).  The rate
    is measured between the first and the last KKT check, so preconditioning is excluded.  Answers:
    does splitting the rows over several GPUs pay, and how many rows fit on one GPU.
    """
    import torch

    from . import pdhg
    from .thin import lp as L
    from .thin import words as W

    lf = params.get("lp_file")
    if lf:
        lf = Path(os.path.expandvars(lf))
        lp = L.ThinLP.load(lf)
        log(f"LP loaded from {lf}: {lp.N} orbit rows, {lp.nv} variables")
    else:
        T = W.row_triples(3, W.make_sector(params.get("sector", "A3")))
        lp = L.build_lp(3, int(params.get("height", 9)), T, rot=True)
        log(f"LP built: {lp.N} orbit rows, {lp.nv} variables")
    n = torch.cuda.device_count() if torch.cuda.is_available() else 0
    gpus = [f"cuda:{i}" for i in range(n)]
    layouts = params.get("layouts") or ([gpus[:1], gpus[:2], gpus] if n >= 4 else [gpus[:m] for m in range(1, n + 1)]
                                        if n else [["cpu"]])
    seen, out = set(), []
    for dl in layouts:
        if not dl or tuple(dl) in seen:
            continue
        seen.add(tuple(dl))
        for d in dl:
            if d.startswith("cuda"):
                torch.cuda.reset_peak_memory_stats(d)
        t0 = time.time()
        try:
            op = pdhg.ThinOperator(lp, dl, torch.float64)
            t_setup = time.time() - t0
            res = pdhg.solve_operator(op, tol=-1.0, max_iter=int(params.get("iterations", 640)))
        except torch.cuda.OutOfMemoryError as e:
            log(f"{','.join(dl)}: out of memory ({str(e).splitlines()[0]})")
            out.append({"devices": dl, "error": "out of memory"})
            continue
        h = res.history
        rate = (h[-1][4] - h[0][4]) / (h[-1][0] - h[0][0]) if len(h) > 1 else res.seconds / max(1, res.iterations)
        peak = {d: torch.cuda.max_memory_allocated(d) / 2 ** 30 for d in dl if d.startswith("cuda")}
        rec = {"devices": dl, "seconds_per_iteration": rate, "ns_per_row_iteration": 1e9 * rate / lp.N,
               "setup_seconds": t_setup, "iterations": res.iterations, "kkt": res.kkt, "peak_gib": peak,
               "gib_per_million_rows": max(peak.values()) * len(dl) / (lp.N / 1e6) if peak else None}
        out.append(rec)
        log(f"{','.join(dl)}: {rate:.4f} s/iteration ({rec['ns_per_row_iteration']:.2f} ns per row), "
            f"peak {', '.join(f'{v:.1f}' for v in peak.values())} GiB, setup {t_setup:.0f}s")
        del op
        if n:
            torch.cuda.empty_cache()
    return {"orbit_rows": int(lp.N), "variables": int(lp.nv), "layouts": out}


def unit_sat_cubes(params: dict, outdir: Path, log) -> dict:
    """Cube-and-conquer SAT for the box and torus searches of track B (``search/cube_solve.py``),
    resumable across a chain of short jobs.  params: problem ("hb-box": an HB violator in a box;
    "hb-torus": on a whole torus, size N or "RxC+s"; "excess": a box patch with excess >= target),
    size, margin (boxes), qlocal (hb-box: impose the period-2 rule only at the cells of Q, margin 0),
    target (excess), workers (default: all CPUs), shard [i, k] (only the cubes
    with index = i mod k, for job arrays).  The cubes found UNSAT are recorded; a resubmission
    solves only the others.  SAT in any cube ends the unit with the solution's picture."""
    import sys as _sys

    if "sizes" in params:                     # a list of problems, one after another (resumable)
        prev = params.get("_previous") or {}
        done_sizes = {str(r["size"]): r for r in prev.get("runs", []) if not r.get("interrupted") and
                      (r.get("unsat") or r.get("sat_cube") is not None)}
        runs = []
        for size in params["sizes"]:
            if str(size) in done_sizes:
                runs.append(done_sizes[str(size)])
                continue
            sub = {k: v for k, v in params.items() if k != "sizes"}
            sub["size"] = size
            sub["_previous"] = next((r for r in prev.get("runs", []) if str(r["size"]) == str(size)), None)
            r = unit_sat_cubes(sub, outdir, log)
            runs.append(r)
            if r.get("interrupted") or r.get("sat_cube") is not None:
                break
        unsat = len(runs) == len(params["sizes"]) and all(r.get("unsat") for r in runs)
        sat = next((r for r in runs if r.get("sat_cube") is not None), None)
        return {"problem": params["problem"], "sizes": params["sizes"], "runs": runs, "unsat": unsat,
                "sat_cube": None if sat is None else sat["sat_cube"], "sat_size": None if sat is None else sat["size"],
                "interrupted": any(r.get("interrupted") for r in runs)}

    search = Path(__file__).resolve().parents[2] / "search"
    _sys.path.insert(0, str(search))
    if params.get("qlocal"):
        params = dict(params, margin=0)
        os.environ["QLIFE"] = "1"
    else:
        os.environ.pop("QLIFE", None)
    os.environ["MARGIN"] = str(params.get("margin", 1))
    import cube_solve as CS                                  # noqa: E402  (search/, not the package)
    prob, size = params["problem"], params["size"]
    if prob == "hb-box":
        import hb_violator_sat as H
        H.K = int(params.get("margin", 1))
        # gap (default 1: a violator; 0: a tight set or worse, which turns the pruning off) and
        # rotor (Q must contain a rotor): gap 0 with rotor asks whether a tight set can hold a rotor
        gap0, rot0 = H.GAP, os.environ.pop("ROTOR", None)
        H.GAP = int(params.get("gap", 1))
        if params.get("rotor"):
            os.environ["ROTOR"] = "1"
        try:
            clauses, x, q, W, inner = H.build(int(size))
        finally:                              # build reads both; restore them for other units
            H.GAP = gap0
            os.environ.pop("ROTOR", None)
            if rot0 is not None:
                os.environ["ROTOR"] = rot0
        cubes, extra = CS.canonical_cubes(x, (W - 1) / 2, q), []
        cells = CS.spiral(((W - 1) / 2, (W - 1) / 2), cells=[k[:2] for k in x])
        groups = CS.branch_groups(cells, x, q)
    elif prob == "hb-torus":
        import hb_violator_sat as H
        spec = str(size)
        shear = int(spec.split("+")[1]) if "+" in spec else 0
        dims = spec.split("+")[0]
        N, C = (map(int, dims.split("x")) if "x" in dims else (int(dims), int(dims)))

        def cellw(i, j):
            k, i0 = divmod(i, N)
            return i0, (j - k * shear) % C

        class Wrap(dict):
            def __init__(self, d):
                super().__init__()
                self.d = d

            def __getitem__(self, k):
                return self.d[cellw(k[0], k[1]) + tuple(k[2:])]
        clauses, x, q = H.build_torus(N, C, shear)
        cubes = CS.canonical_cubes(Wrap(x), 0, Wrap(q)) if (N == C and shear == 0) else CS._plain_cubes(Wrap(x), Wrap(q))
        extra = []
        groups = CS.branch_groups(CS.spiral((0, 0), radius=max(N, C)), Wrap(x), Wrap(q))
    elif prob == "excess":
        import excess_sat as E
        E.K = int(params.get("margin", 1))
        clauses, x, W, inner, assume, tot = E.build_excess(int(size))
        cubes, extra = CS.canonical_cubes(x, (W - 1) / 2), assume(int(params["target"]))
        groups = CS.branch_groups(CS.spiral(((W - 1) / 2, (W - 1) / 2), cells=[k[:2] for k in x]), x)
    else:
        raise ValueError(f"unknown problem {prob!r}")
    shard = params.get("shard")
    idx_all = [i for i in range(len(cubes)) if not shard or i % int(shard[1]) == int(shard[0])]
    # state: top-level cubes found UNSAT ("done") and the open leaves of split cubes ("open"); a job
    # killed before it could write result.json leaves the state in the side file
    side = outdir / f"cubes_{prob}_{str(size).replace('+', 'p')}.json"
    prev = params.get("_previous") or {}
    if side.exists():
        try:
            prev = json.loads(side.read_text())
        except ValueError:
            pass
    done = set(prev.get("done", []))
    open_map = {str(i): [list(map(int, c)) for c in prev.get("open", {}).get(str(i), [cubes[i]])]
                for i in idx_all if i not in done}
    budget = float(params.get("cube_budget", 1800))
    nleaves = sum(len(v) for v in open_map.values())
    log(f"{prob} {size}: {len(clauses)} clauses, {len(cubes)} cubes ({len(idx_all)} in this shard), "
        f"{len(done)} done earlier, {len(open_map)} to solve ({nleaves} leaves; "
        f"{prev.get('splits', 0)} splits earlier); budget {budget:.0f} s per leaf")
    workers = int(params.get("workers") or CS.usable_cpus())
    sat, picture, interrupted = None, None, False
    splits = int(prev.get("splits", 0))

    def state(om, st=None):
        d = sorted(done | {int(k) for k, v in om.items() if not v})
        return {"done": d, "open": {k: v for k, v in om.items() if v and v != [cubes[int(k)]]},
                "splits": splits + (st or {}).get("splits", 0)}

    def save(om, st):
        tmp = side.with_name(side.name + ".tmp")
        tmp.write_text(json.dumps(state(om, st)))
        os.replace(tmp, side)

    stats = {}
    if open_map:
        left = _time_left(params)
        deadline = None if left is None else time.time() + left
        status, hit, stats = CS.conquer(clauses, extra, open_map, workers, budget,
                                        CS.splitter(groups), deadline=deadline, log=log, save=save)
        if status == "sat":
            key, cube, model = hit
            sat = int(key)
            mdl = set(l for l in model if l > 0)
            rows = sorted({k[0] for k in x}) if isinstance(x, dict) else []
            cols = sorted({k[1] for k in x}) if isinstance(x, dict) else []
            picture = ["".join("S" if x[(a, b, 0)] in mdl and x[(a, b, 1)] in mdl else
                               "." if x[(a, b, 0)] not in mdl and x[(a, b, 1)] not in mdl else
                               "a" if x[(a, b, 0)] in mdl else "b" for b in cols) for a in rows]
            log(f"SAT in cube {key} (leaf {cube})")
        elif status == "deadline":
            interrupted = True
    st = state(open_map, stats)
    done = set(st["done"])
    remaining = [i for i in idx_all if i not in done]
    if interrupted:
        save(open_map, stats)
        log(f"deadline: {len(done)} cubes done, {sum(len(v) for v in open_map.values())} leaves open "
            f"({st['splits']} splits); resubmit to continue")
    else:
        side.unlink(missing_ok=True)
    if sat is None and not remaining:
        log(f"UNSAT in all {len(idx_all)} cubes" + (f" ({st['splits']} splits, longest leaf "
                                                    f"{stats.get('longest_leaf', 0):.0f} s)" if stats else ""))
    return {"problem": prob, "size": size, "margin": params.get("margin"), "qlocal": bool(params.get("qlocal")),
            "target": params.get("target"), "cubes": len(cubes), "shard": shard, "done": st["done"],
            "open": st["open"], "splits": st["splits"], "sat_cube": sat, "picture": picture,
            "unsat": sat is None and not remaining, "interrupted": interrupted}


def unit_strip_cegar(params: dict, outdir: Path, log) -> dict:
    """Regular strip certificates by refinement (ROADMAP 1.1; ``strips.cegar_loop``), resumable.
    params: window ("full", an allowed-set name such as "A3", or "classes:PATH" with PATH relative to
    the unit file), couple (list of "rot", "flip", "swap"; default all three), L (factor length),
    iterations, per (sequences added per iteration), ext (extension depth d: run
    ``strips.extension_skeleton(W, d, "up"/"down")`` alongside, default 0), method (default "highspy-ipm": HiGHS interior
    point without crossover, ~9x faster than scipy's highs-ipm on these LPs).
    Each iteration's eta is verified exactly (``strips.verify_exact``: rounded potentials, integer
    maximum over the bulk edges); density <= 1/2 + verified_eta / 2 on the window set.  The chosen
    sequences are saved after every iteration, so a resubmission continues where the last job
    stopped; the best certificate is saved as ``best_cert.npz``."""
    from . import strips as S

    save_partial = params.get("_save_partial") or (lambda outcome: None)
    name = params.get("window", "A3")
    if name.startswith("classes:") and params.get("_unit_dir"):
        path = name.split(":", 1)[1]
        if not os.path.isabs(path) and not os.path.exists(path):
            name = "classes:" + os.path.join(params["_unit_dir"], path)
    W = S.window_set(name)
    couple = S.symmetry_tables(params.get("couple", ["rot", "flip", "swap"]))
    L, per = int(params.get("L", 8)), int(params.get("per", 8))
    prev = params.get("_previous") or {}
    rows = list(prev.get("iterations", []))
    chosen = prev.get("chosen_next")
    todo = int(params.get("iterations", 10)) - len(rows)
    best = min((r["verified_eta"] for r in rows), default=None)
    log(f"window set {name}: {len(W)} codes; couple {params.get('couple', ['rot', 'flip', 'swap'])}; "
        f"L={L} per={per} ext={params.get('ext', 0)}; {len(rows)} iterations done earlier")
    outcome = {}
    ext = int(params.get("ext", 0))
    base = [S.extension_skeleton(W, ext, "up"), S.extension_skeleton(W, ext, "down")] if ext else []
    for r in S.cegar_loop(W, couple, L, max(0, todo), per, chosen=chosen,
                          method=params.get("method", "highspy-ipm"), base=base):
        ev = r["verified_eta"]
        row = {"iteration": len(rows), "K": r["K"], "edges": r["edges"], "eta": r["eta"],
               "verified_eta": float(ev), "verified_eta_exact": str(ev),
               "verified_density": float(Fraction(1, 2) + ev / 2), "seconds": r["seconds"],
               "top_bands": [(w, S.band_picture(letters), mc) for w, letters, mc in r["bands"][:6]]}
        rows.append(row)
        log(f"iteration {row['iteration']}: K={r['K']} edges={r['edges']} eta={r['eta']:.6f} "
            f"verified density <= {row['verified_density']:.7f} ({r['seconds']:.0f}s)")
        if best is None or ev < best:
            best = ev
            c = r["cert"]
            np.savez_compressed(outdir / "best_cert.npz", phi=c.phi, psi=c.psi, eta=c.eta, C=c.C,
                                chosen=json.dumps(r["chosen"]), L=L)
        outcome = {"window": name, "L": L, "per": per, "iterations": rows,
                   "chosen_next": r.get("chosen_next", r["chosen"]),
                   "best_verified_density": float(Fraction(1, 2) + best / 2)}
        save_partial(outcome)
    if not outcome:
        outcome = {"window": name, "L": L, "per": per, "iterations": rows, "chosen_next": chosen,
                   "best_verified_density": float(Fraction(1, 2) + best / 2) if best is not None else None}
    return outcome


def unit_strip_ext_depth(params: dict, outdir: Path, log) -> dict:
    """Extension-depth sweep (compute roadmap M.1): for each depth d in params["depths"], the
    extension automata (up and down) as the only skeleton on the window set, the product graph built
    in C (``strips.build_product_arrays``), the uncoupled strip LP from arrays (``strips.solve_arrays``,
    method default "pdhg:1e-6:400000", GPU when available), and the exact slack of the solution's
    letter potentials by maximum cycle mean (``strips.exact_slack``: Howard + integer Bellman-Ford),
    on the 2^-30 grid.  params: window, depths, method, directions (default ["up", "down"]).  Each
    finished depth is saved (resumable);
    the potentials are written to phi_d<d>.npz."""
    from . import strips as S

    save_partial = params.get("_save_partial") or (lambda outcome: None)
    name = params.get("window", "A3")
    if name.startswith("classes:") and params.get("_unit_dir"):
        path = name.split(":", 1)[1]
        if not os.path.isabs(path) and not os.path.exists(path):
            name = "classes:" + os.path.join(params["_unit_dir"], path)
    W = S.window_set(name)
    method = params.get("method", "pdhg:1e-6:400000")
    prev = params.get("_previous") or {}
    rows = list(prev.get("depths", []))
    done = {r["depth"] for r in rows}
    for d in params.get("depths", [2]):
        if d in done:
            continue
        t0 = time.time()
        dirs = params.get("directions", ["up", "down"])
        sk = S.product_skeleton(*[S.extension_skeleton(W, d, x) for x in dirs])
        t1 = time.time()
        PA = S.build_product_arrays(W, sk)
        log(f"depth {d}: {sk.K} skeleton states ({t1 - t0:.0f}s), product {PA.nverts} vertices, "
            f"{PA.nedges} edges ({time.time() - t1:.0f}s)")
        c = S.solve_arrays(PA, method=method)
        t2 = time.time()
        np.savez_compressed(outdir / f"phi_d{d}.npz", phi=c.phi, psi=c.psi, eta=c.eta)
        ev, ok, _ = S.exact_slack(PA, c.phi, 1 << 30)
        row = {"depth": d, "skeleton_states": int(sk.K), "vertices": int(PA.nverts), "edges": int(PA.nedges),
               "lp_eta": c.eta, "exact_eta": str(ev), "exact_eta_float": float(ev) if ev is not None else None,
               "certified": bool(ok),
               "verified_density": float(Fraction(1, 2) + ev / 2) if ev is not None else None,
               "seconds": time.time() - t0, "solve_seconds": t2 - t1}
        rows.append(row)
        log(f"depth {d}: LP eta {c.eta:.6g}; exact slack {ev} = {row['exact_eta_float']:.6g} "
            f"(certified {ok}); density <= {row['verified_density']:.9f}")
        save_partial({"window": name, "depths": rows})
    return {"window": name, "depths": rows}


def _coupled_eta_of(lines) -> float | None:
    """The value of a ``strip_coupled_eta.py`` run from its output lines ("eta = x" or "eta = np.float64(x)")."""
    eta = None
    for ln in lines:
        if ln.startswith("eta = "):
            m_ = re.match(r"eta = (?:np\.float64\()?([-+0-9.eE]+|None)", ln)   # numpy 2 reprs np.float64(x)
            try:
                eta = float(m_.group(1)) if m_ else None
            except ValueError:
                pass
    return eta


def unit_strip_coupled_eta(params: dict, outdir: Path, log) -> dict:
    """The coupled strip LP of ``search/strip_coupled_eta.py`` (B.3, B.14; 2026-12-13), one run per job
    {key, depth, extra (hex+hex), env}.  ``env`` sets the script's variables (SKEL_CLASSES, BASE_CLASSES,
    COUPLE, METHOD, DUAL_CLASSES, RESTART, ...); a value "unit:PATH" is a file relative to the unit
    directory, "out:NAME" a file in the unit's results directory (e.g. DUMP_DUAL).  PDHG methods ("hpdhg:TOL:ITER:v") run on the GPU when one is available; the value is
    approximate (an exploration: whether eta reaches 0), claims need an exact certificate.  Each finished
    job is a line of coupled_eta.jsonl (resumable)."""
    root = _repo_root(params)
    out = outdir / "coupled_eta.jsonl"
    done = {}
    if out.exists():
        for ln in out.read_text().splitlines():
            if ln.strip():
                r_ = json.loads(ln)
                if r_.get("eta") is None and not r_.get("cancelled"):   # records from before the np.float64 fix
                    r_["eta"] = _coupled_eta_of(r_.get("lines", []))
                done[r_["key"]] = r_
    res = []
    for job in params["jobs"]:
        key = job["key"]
        if key in done and job.get("retry") and done[key].get("returncode"):
            log(f"{key}: ended with code {done[key]['returncode']} before, once more")   # (2026-12-28) for scripts that go on where they were
        elif key in done:
            log(f"{key}: done")
            res.append(done[key])             # (2026-12-14) a resumed unit keeps its finished jobs in the outcome
            continue
        env = dict(os.environ, PYTHONUNBUFFERED="1")
        for k, v in job.get("env", {}).items():
            v = str(v)
            if v.startswith("unit:") and params.get("_unit_dir"):
                v = os.path.join(params["_unit_dir"], v[5:])
            elif v.startswith("out:"):            # (2026-12-14) a file written into the unit's results
                v = str(outdir / v[4:])
            env[k] = v
        # (2026-12-19) a job may run another script of search/ with its own arguments, e.g. the exact bound of
        # a point saved by an earlier job: {"script": "strip_coupled_exact.py", "args": ["3", "", "out:b.npz"],
        # "env": {"X0": "out:x.npy", ...}}; "out:" in an argument is a file in the unit's results
        if job.get("script"):
            args = [str(outdir / a_[4:]) if str(a_).startswith("out:") else str(a_) for a_ in job.get("args", [])]
            cmd = [sys.executable, str(root / "search" / job["script"])] + args
        else:
            cmd = [sys.executable, str(root / "search" / "strip_coupled_eta.py"), str(int(job["depth"])), job.get("extra", "")]
        t0 = time.time()
        lines = []
        log(f"{key}: depth {job['depth']}, env {job.get('env', {})}")
        with subprocess.Popen(cmd, cwd=root, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True) as p:
            for ln in p.stdout:
                ln = ln.rstrip()
                if "Warn" in ln:
                    continue
                lines.append(ln)
                log(f"{key}: {ln}")
        eta = _coupled_eta_of(lines)
        bound = None
        for ln in lines:
            m_ = re.match(r"EXACT coupled certificate \(eta <= ([-0-9/]+) =", ln)
            if m_:
                bound = m_.group(1)
        rec = {"key": key, "depth": int(job["depth"]), "env": job.get("env", {}), "eta": eta, "eta_bound": bound,
               "returncode": p.returncode, "seconds": time.time() - t0,
               "lines": [ln for ln in lines if ln.startswith(("eta", "LP:", "dual", "RESTART", "SKEL", "3103", "69 ",
                                                              "X0", "exact max", "at eta_t", "independent", "EXACT"))][-12:]}
        with open(out, "a") as fh:
            fh.write(json.dumps(rec) + "\n")
        res.append(rec)
    return {"jobs": res}


def unit_strip_bf_check(params: dict, outdir: Path, log) -> dict:
    """Independent check of an exact strip certificate (2026-12-13): ``search/strip_bf_check.py``, an integer
    Bellman-Ford in numpy over every step edge of the product (no SCC restriction, no cycle_mean.c, no warm
    start).  Params: classes, cert ("runs:<unit id>/<file>" or a repo path), words, depth, bonus_classes
    (comma-separated hex), bonus_scale, cascade_classes and sea_classes (implicit only), max_sweeps.  The certificate holds iff a fixed point is reached.
    With ``implicit`` true, ``search/strip_bf_implicit.py`` instead ([WS] E.1-E.2): the same check in C over an
    implicit product (vertex hash table, edges regenerated per sweep, OpenMP; ~40 bytes per vertex)."""
    root = _repo_root(params)

    def resolve(path):
        return str(outdir.parent / path[5:]) if path.startswith("runs:") else str(root / path)
    env = dict(os.environ, PYTHONUNBUFFERED="1", DEPTH=str(params.get("depth", 4)))
    if params.get("words"):
        env["WORDS"] = params["words"]
    env.pop("RECENCY", None)
    if params.get("recency"):             # (2026-12-19, [CA] I.3) memory across deaths (strip_cascade_skel.scarred_cascade)
        env["RECENCY"] = str(params["recency"])
    if params.get("forbid"):              # (2026-12-16) D_w pruning (search/strip_forbid.py)
        env["FORBID"] = str(int(params["forbid"]))
        if params.get("forbid_split"):
            env["FORBID_SPLIT"] = "1"
    if params.get("bonus_classes"):
        env["BONUS_CLASSES"] = params["bonus_classes"]
        env["BONUS_SCALE"] = str(params.get("bonus_scale", 1))
    if params.get("cascade_classes"):     # (2026-12-14) the cascade skeleton (implicit check only)
        env["CASCADE_CLASSES"] = resolve(params["cascade_classes"])
    env.pop("SEA_CLASSES", None)
    if params.get("sea_classes"):         # (2026-12-25) an eta = 0 certificate on the sea of these classes (implicit check only)
        assert params.get("implicit")
        env["SEA_CLASSES"] = resolve(params["sea_classes"])
    script = "strip_bf_implicit.py" if params.get("implicit") else "strip_bf_check.py"
    if params.get("implicit"):
        env.setdefault("OMP_NUM_THREADS", str(params.get("threads", os.cpu_count() or 1)))
        if params.get("implicit_cap"):    # (2026-12-15) hash slots; the default (256 K) is too small for cascades
            env["IMPLICIT_CAP"] = str(int(params["implicit_cap"]))   # on all windows (~600 vertices a run)
    cls = params.get("classes", "-")      # "-": a coupled certificate carries its classes and skeleton (implicit only)
    cmd = [sys.executable, str(root / "search" / script), cls if cls == "-" else resolve(cls),
           resolve(params["cert"]), str(params.get("max_sweeps", 100000))]
    log(" ".join(cmd[1:]))
    lines = []
    with subprocess.Popen(cmd, cwd=root, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True) as p:
        for ln in p.stdout:
            ln = ln.rstrip()
            if "Warn" in ln:
                continue
            lines.append(ln)
            log(ln)
    ok = p.returncode == 0 and any("CERTIFIED" in ln for ln in lines)
    return {"certified": ok, "returncode": p.returncode, "tail": lines[-8:]}


def _repo_root(params: dict) -> Path:
    here = Path.cwd()
    root = Path(params.get("root") or (here if (here / "lakefile.toml").exists()
                                       else Path(__file__).resolve().parents[2]))
    if not (root / "lakefile.toml").exists():
        raise FileNotFoundError(f"no lakefile.toml in {root}: run from the repository root or set params.root")
    return root


def _lean_local_copy(root: Path, mods: list, log, made=()) -> Path:
    """(2026-12-25) The part of the checkout that ``mods`` need, on the node's own disk: their sources and those of every
    GolDensity module they import, the build products that exist, and the packages.  Every lake and lean process opens thousands
    of Mathlib files; on the shared file system the processes of one job already fill the server's queue (15 ms per open).
    made: modules whose sources the job writes itself; what is built of them is copied all the same."""
    import re
    import tempfile
    t0 = time.time()
    loc = Path(tempfile.mkdtemp(prefix="gol-lean-", dir=os.environ.get("TMPDIR", "/tmp")))
    todo, need = list(mods), set()
    while todo:
        m = todo.pop()
        if m in need or not m.startswith("GolDensity"):
            continue
        need.add(m)
        if m in made and not (root / (m.replace(".", "/") + ".lean")).exists():
            continue
        with open(root / (m.replace(".", "/") + ".lean")) as fh:
            for ln in fh:
                q = re.match(r"\s*(?:public )?import (\S+)", ln)
                if q:
                    todo.append(q.group(1))
                elif ln.startswith(("/-!", "namespace", "open ", "theorem", "def ")):
                    break
    for f in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        shutil.copy2(root / f, loc / f)
    (loc / ".lake").mkdir()
    image = Path("/opt/gol-lean-deps/.lake/packages")        # the copy inside the container image, if there is one
    src = image if image.exists() else root / ".lake" / "packages"
    subprocess.run(["cp", "-r", "--preserve=mode,timestamps,links", str(src), str(loc / ".lake" / "packages")], check=True)
    log(f"local copy: packages from {src} ({time.time() - t0:.0f}s)")
    built = {}                                               # module -> its files, from directory listings
    for sub in ("lib/lean", "ir"):
        for d, _, fs in os.walk(root / ".lake" / "build" / sub):
            rel = os.path.relpath(d, root / ".lake" / "build" / sub)
            pre = "" if rel == "." else rel.replace("/", ".") + "."
            for f in fs:
                built.setdefault(pre + f.split(".")[0], []).append(os.path.relpath(os.path.join(d, f), root))
    files = []
    for m in need:
        if m not in made or (root / (m.replace(".", "/") + ".lean")).exists():
            files.append(m.replace(".", "/") + ".lean")
            if (root / (m.replace(".", "/") + ".bin")).exists():      # numbers that `load_nats` or `load_blocks` reads (2026-12-31)
                files.append(m.replace(".", "/") + ".bin")
        files += built.get(m, [])
    for d in {os.path.dirname(f) for f in files}:
        (loc / d).mkdir(parents=True, exist_ok=True)
    import concurrent.futures as cf
    with cf.ThreadPoolExecutor(16) as ex:
        list(ex.map(lambda f: shutil.copy2(root / f, loc / f), files))
    log(f"local copy: {len(need)} modules, {len(files)} files in {loc} ({time.time() - t0:.0f}s)")
    return loc


def unit_lean_blocks(params: dict, outdir: Path, log) -> dict:
    """Kernel-check an exported strip certificate block by block, ``jobs`` blocks at a time (roadmap
    H.1, 2026-12-09).  ``lake build`` of a top module would start every missing block at once (20-26 GB
    each), so the blocks are built as separate targets by a pool of workers, after the shared data
    modules (``pre``, built one at a time), and the top modules only when every block has built.
    params: shards [..] (built in parallel first, shard_jobs at a time), pre [..], blocks [..], tops [..],
    jobs (default 8), threads (LEAN_NUM_THREADS per process, default 1), axioms [theorem names to audit
    after the tops]; or manifest (a JSON with those lists, relative to the repository; listed params
    override it, omit [names] drops some), blocks_slice [i, n] (every n-th block from the i-th), shuffle (a seed: the blocks in random order).  Resumable: lake skips built modules,
    and finished blocks are recorded; no new block starts in the last 40 minutes before the deadline.
    local (2026-12-25): build in a copy on the node's own disk (_lean_local_copy); finished modules are copied back.
    make (2026-12-31, roadmap L.7): {prefix, command}: the sources of the blocks prefix<k> are not in the repository; the command (with {dir}, {i}, {j} = the folder, k, k + 1)
    writes one just before it is checked, and it is deleted when it is built.  Then `tops` are compiled by lean itself: lake would ask for these sources."""
    import concurrent.futures as cf
    import resource  # noqa: F401  (os.wait4 returns a struct_rusage)

    root = _repo_root(params)
    if params.get("manifest"):              # (2026-12-11) module lists written by a strip-lean-export unit
        man = json.loads((root / params["manifest"]).read_text())
        params = {**{k: man[k] for k in ("shards", "pre", "blocks", "tops", "axioms", "make") if k in man}, "_shared": man.get("pre", []), **params}
        for k in params.get("omit", []):    # e.g. omit ["tops"] in a job that builds a slice of the blocks
            params.pop(k, None)
    if params.get("blocks_slice"):          # [i, n]: every n-th block from the i-th, for parallel jobs
        i, n = params["blocks_slice"]
        params = {**params, "blocks": params["blocks"][i::n]}
    if params.get("shuffle"):               # (2026-12-26) a seed: neighbouring blocks need alike much memory, the heaviest are not to run together
        import random
        params = {**params, "blocks": random.Random(params["shuffle"]).sample(params["blocks"], len(params["blocks"]))}
    env = dict(os.environ, LEAN_NUM_THREADS=str(params.get("threads", 1)))
    lake = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")
    save_partial = params.get("_save_partial") or (lambda outcome: None)
    deadline = params.get("_deadline")
    prev = params.get("_previous") or {}
    rec = {r["module"]: r for r in prev.get("modules", []) if r.get("ok")}
    logs = outdir / "lake"
    logs.mkdir(exist_ok=True)
    mult = 1 if sys.platform == "darwin" else 1024          # ru_maxrss: bytes on macOS, KiB on Linux

    home = root
    make = params.get("make")
    made = {m for m in params.get("blocks", []) if m.startswith(make["prefix"]) and m[len(make["prefix"]):].isdigit()} if make else set()
    if params.get("local"):
        import atexit
        root = _lean_local_copy(root, [m for k in ("shards", "pre", "blocks", "tops") for m in params.get(k, [])] + (params.get("_shared", []) if made else []), log, made)
        atexit.register(shutil.rmtree, root, ignore_errors=True)
        env.update(GIT_CONFIG_COUNT="1", GIT_CONFIG_KEY_0="core.fileMode", GIT_CONFIG_VALUE_0="false")

    def copy_back(mod):
        where, name = os.path.split(mod.replace(".", "/"))
        for sub in ("lib/lean", "ir"):
            for f in (root / ".lake" / "build" / sub / where).glob(f"{name}.*"):
                to = home / f.relative_to(root)
                to.parent.mkdir(parents=True, exist_ok=True)
                tmp = to.with_name(to.name + ".part")
                shutil.copy2(f, tmp)
                os.replace(tmp, to)

    def build(mod):
        t0 = time.time()
        src = root / (mod.replace(".", "/") + ".lean")
        own = mod in made and not src.exists()               # written here, deleted here; a source that was there stays
        what = [lake, "build", mod]
        if made and mod in params.get("tops", []):
            lib = root / ".lake" / "build" / "lib" / "lean" / mod.replace(".", "/")
            lib.parent.mkdir(parents=True, exist_ok=True)
            what = [lake, "env", "lean", "-DautoImplicit=false", "-o", f"{lib}.olean", "-i", f"{lib}.ilean", str(src)]
        with open(logs / f"{mod}.log", "w") as fh:
            if own:
                i = int(mod[len(make["prefix"]):])
                src.parent.mkdir(parents=True, exist_ok=True)
                w = subprocess.run([str(c).format(dir=src.parent, i=i, j=i + 1) for c in make["command"]], cwd=home, env=dict(env, OMP_NUM_THREADS="1"), stdout=fh, stderr=subprocess.STDOUT)
                if w.returncode or not src.exists():
                    fh.write(f"the source was not written: exit code {w.returncode}\n")
                    what = ["false"]
            p = subprocess.Popen(what, cwd=root, env=env, stdout=fh, stderr=subprocess.STDOUT)
            _, status, ru = os.wait4(p.pid, 0)
        p.returncode = os.waitstatus_to_exitcode(status)
        if own:
            src.unlink(missing_ok=True)
            src.with_suffix(".bin").unlink(missing_ok=True)
        if root != home and p.returncode == 0:
            copy_back(mod)
        if p.returncode:                                     # the next try writes a new log: keep this one
            shutil.copy2(logs / f"{mod}.log", logs / f"{mod}.failed-{int(time.time())}.log")
        return {"module": mod, "ok": p.returncode == 0, "seconds": round(time.time() - t0),
                "peak_gb": round(ru.ru_maxrss * mult / 1e9, 1)}

    def note(r):
        rec[r["module"]] = r
        log(f"{r['module']}: {'ok' if r['ok'] else 'FAILED'}, {r['seconds']} s, {r['peak_gb']} GB peak")
        save_partial({"modules": list(rec.values())})

    def time_left():
        return deadline - time.time() if deadline else float("inf")

    def pool(mods, jobs, what, again=True):
        """again (2026-12-30): what failed is tried once more at the end.  The first job of unit 303 lost 21 of its first 22 data shards in 18 s, and its other three hours with them; the next job built all of them."""
        todo = [m for m in mods if m not in rec]
        log(f"{len(mods) - len(todo)} {what} built earlier, {len(todo)} to build, {jobs} at a time")
        run_pool(todo, jobs)
        bad = [m for m in todo if m in rec and not rec[m]["ok"]]
        if bad and again:
            log(f"{len(bad)} {what} failed; once more")
            run_pool(bad, jobs)

    def run_pool(todo, jobs):
        with cf.ThreadPoolExecutor(max_workers=jobs) as ex:
            futs = set()
            it = iter(todo)
            while True:
                while len(futs) < jobs and time_left() > 2400:
                    m = next(it, None)
                    if m is None:
                        break
                    futs.add(ex.submit(build, m))
                if not futs:
                    break
                done, futs = cf.wait(futs, return_when=cf.FIRST_COMPLETED)
                for f in done:
                    note(f.result())

    # (2026-12-11) data shards of a sharded export (search/strip_lean_export3.py) are independent:
    # built in parallel, shard_jobs at a time, before the modules of `pre`
    if params.get("shards"):
        import re
        under = set()                        # (2026-12-30) what the shards import, by one lake process before twenty start at once in a new copy
        for m in params["shards"]:
            f = root / (m.replace(".", "/") + ".lean")
            if m not in rec and f.exists():
                with open(f) as fh:
                    under |= set(re.findall(r"^import (GolDensity\.\S+)", fh.read(4000), re.M))
        if under:
            t0 = time.time()
            with open(logs / "under_shards.log", "w") as fh:
                r = subprocess.run([lake, "build", *sorted(under)], cwd=root, env=env, stdout=fh, stderr=subprocess.STDOUT)
            log(f"modules under the shards: {'ok' if r.returncode == 0 else 'FAILED, see lake/under_shards.log'}, {time.time() - t0:.0f} s")
        pool(params["shards"], int(params.get("shard_jobs", params.get("jobs", 8))), "data shards")
        bad = [m for m in params["shards"] if not rec.get(m, {}).get("ok")]
        if bad:
            return {"modules": list(rec.values()), "all_ok": False, "failed": bad[0]}
    fresh = False                            # was a module of `pre` built in this job (and with it, by one lake process, the library under the blocks)?
    for mod in params.get("pre", []):
        if mod not in rec:
            fresh = True
            note(build(mod))
            if not rec[mod]["ok"]:
                return {"modules": list(rec.values()), "all_ok": False, "failed": mod}
    # (2026-12-29) a slice without `pre`: the library modules under the blocks are not in the shared folder (copy_back takes the listed modules only), and the first `jobs` lake
    # processes would all build them at once and read each other's half-written files (units 298a-d: 19 blocks failed like that).  So they are built once before the pool starts.
    todo = [m for m in params.get("blocks", []) if m not in rec]
    shared = [m for m in params.get("_shared", []) if root == home or (root / (m.replace(".", "/") + ".lean")).exists()]       # the local copy has only what the blocks import
    # (2026-12-30) the same in a job that resumes: `pre` is recorded as built, the library under it is not in the new local copy.
    if shared and not fresh and len(todo) > 1 and int(params.get("jobs", 8)) > 1:
        t0 = time.time()
        with open(logs / "shared.log", "w") as fh:
            r = subprocess.run([lake, "build", *shared], cwd=root, env=env, stdout=fh, stderr=subprocess.STDOUT)
        log(f"modules under the blocks: {'ok' if r.returncode == 0 else 'FAILED, see lake/shared.log; the blocks try themselves'}, {time.time() - t0:.0f} s")
    pool(params.get("blocks", []), int(params.get("jobs", 8)), "blocks")
    blocks_ok = all(rec.get(m, {}).get("ok") for m in params.get("blocks", []))
    out = {"modules": list(rec.values()), "blocks_ok": blocks_ok}
    if not blocks_ok:
        out["all_ok"] = False
        return out
    if not params.get("tops"):               # a slice of the blocks: its blocks are the result
        out["all_ok"] = blocks_ok
        return out
    for mod in params.get("tops", []):
        if mod not in rec:
            note(build(mod))
    out["all_ok"] = all(rec.get(m, {}).get("ok") for m in params.get("tops", []))
    if out["all_ok"] and params.get("axioms"):
        imports = "\n".join(f"import {m}" for m in params.get("tops", []))
        src = imports + "\n" + "\n".join(f"#print axioms {t}" for t in params["axioms"]) + "\n"
        (outdir / "axioms.lean").write_text(src)
        r = subprocess.run([lake, "env", "lean", str(outdir / "axioms.lean")], cwd=root, env=env,
                           capture_output=True, text=True)
        (outdir / "axioms.log").write_text(r.stdout + r.stderr)
        std = {"propext", "Classical.choice", "Quot.sound"}
        lines = [ln for ln in r.stdout.splitlines() if "depends on axioms" in ln]
        bad = [ln for ln in lines if not set(ln.split("[")[-1].rstrip("]").replace(" ", "").split(",")) <= std]
        out["audit"] = {"ok": r.returncode == 0 and len(lines) == len(params["axioms"]) and not bad,
                        "lines": lines, "nonstandard": bad}
        log(f"axiom audit: {out['audit']}")
    return out


def unit_strip_lean_export(params: dict, outdir: Path, log) -> dict:
    """Export an exact strip certificate to Lean at scale (roadmap S.6d, 2026-12-11):
    search/strip_lean_export3.py (the certificate, sharded) and search/strip_lean_alive_export.py (the
    soundness of the skeleton), in one process by search/strip_lean_export_all.py, and search/strip_lean_sector_gen.py (density and sector theorems), into
    GolDensity/ of the checkout, and a manifest of the modules for lean-blocks units.
    params: name (certificate modules Strip<name>*), alive (Strip<alive>*), classes, cert (paths
    relative to the repository, absolute, or "runs:<unit id>/<file>" for an earlier unit's output),
    words ("5555,aaaa" or ""), fast (the mask checker), sym (the orbit checker, implies fast), depth (4),
    chunk_bits (16384), shard_mb
    (32), block (1024), per_file (8), desc.  Output: manifest.json (also written to manifest_path,
    relative to the repository, default GolDensity/Strip<name>.manifest.json).
    (2026-12-14) cascade_classes (a coupled cascade certificate; alive unused) and all_adm (the
    certificate's classes are all admissible classes: Strip<name>Final proves period2_density_<name>);
    cascade_keep (2026-12-25): the run lists of a truncated cascade (CASCADE_KEEP), also for the independent check;
    with sym the coupled orbit checker (GolDensity/StripSymC, ~1/3 of the vertex blocks); with stream the
    graph from csrc/implicit_bf.c's fixed point instead of the product arrays (threads, implicit_cap)."""
    import re
    root = _repo_root(params)
    name, alive = params["name"], params.get("alive", "")

    def resolve(path):                       # "runs:<unit id>/<file>": the output of an earlier unit
        if path.startswith("runs:"):
            return str(outdir.parent / path[5:])
        return str(Path(path) if Path(path).is_absolute() else root / path)
    classes, cert = resolve(params["classes"]), resolve(params["cert"])
    env = dict(os.environ, CHUNK_BITS=str(params.get("chunk_bits", 16384)),
               SHARD_MB=str(params.get("shard_mb", 32)), BLOCK=str(params.get("block", 1024)),
               PER_FILE=str(params.get("per_file", 8)), STRIP_CLASSES=classes, PACK="2",
               DESC=params.get("desc", f"the window classes of `{classes}`"),
               BF_CACHE=str(outdir / "bf_cache.npz"))   # a chained resubmission skips the Bellman-Ford sweeps
    env.pop("WORDS", None)
    if params.get("words"):
        env["WORDS"] = params["words"]
    for k_ in ("FORBID", "FORBID_SPLIT", "RECENCY"):
        env.pop(k_, None)
    if params.get("forbid"):                 # (2026-12-19) an eta = 0 certificate of a pruned skeleton (strip-union
        env["FORBID"] = str(int(params["forbid"]))   # forbid/forbid_split); bound certificates carry these fields
        if params.get("forbid_split"):
            env["FORBID_SPLIT"] = "1"
    if params.get("recency"):                # (2026-12-19, [CA] I.3) memory across deaths
        env["RECENCY"] = str(params["recency"])
    env.pop("CASCADE_KEEP", None)            # (2026-12-25) a truncated cascade (search/strip_refine.py): its run lists
    if params.get("cascade_keep"):
        env["CASCADE_KEEP"] = resolve(params["cascade_keep"])
    env.pop("SKEL_TABLE", None)              # (2026-12-25) an explicit automaton in split form (search/strip_table_split.py)
    if params.get("skel_table"):
        env["SKEL_TABLE"] = resolve(params["skel_table"])
    for k_ in ("h0", "h0_keys", "h0_table"):  # (2026-12-26) the potentials to start from (stream)
        env.pop(k_.upper(), None)
        if params.get(k_):
            env[k_.upper()] = resolve(params[k_])
    for flag in ("FAST", "SYM"):             # (2026-12-11) GolDensity/StripCheck3, GolDensity/StripSym
        env.pop(flag, None)
        if params.get(flag.lower()):
            env[flag] = "1"
    depth = str(params.get("depth", 4))
    coupled = bool(params.get("cascade_classes"))
    if coupled:
        # (2026-12-14, C-d) a coupled cascade certificate (uD; search/strip_group_cert.py COUPLE_C=1): the cascade
        # skeleton is total (`sound_total`), so no soundness export; the window checks, the density bound and
        # with all_adm the theorem for every period-2 configuration are in Strip<name>Final
        env.update(FAST="1", CASCADE_CLASSES=resolve(params["cascade_classes"]))
        env.pop("SYM", None)
        if params.get("sym"):                # (2026-12-15) the coupled orbit checker (GolDensity/StripSymC)
            env["SYM"] = "1"
        env.pop("STREAM", None)
        if params.get("stream"):             # (2026-12-15) no product arrays: csrc/implicit_bf.c's fixed point
            env.update(STREAM="1", STREAM_TMP=str(outdir),
                       OMP_NUM_THREADS=str(params.get("threads", os.cpu_count() or 1)))
            if params.get("implicit_cap"):
                env["IMPLICIT_CAP"] = str(int(params["implicit_cap"]))
        env.pop("ALL_ADM", None)
        if params.get("all_adm"):
            env["ALL_ADM"] = "1"
        steps = [("export", [sys.executable, "search/strip_lean_export3.py", name, classes, cert, "GolDensity/",
                             depth])]
    else:
        # one process for both exports: the skeleton is built once (search/strip_lean_export_all.py)
        steps = [("export", [sys.executable, "search/strip_lean_export_all.py", name, alive, classes, cert,
                             "GolDensity/", depth]),
                 ("sector", [sys.executable, "search/strip_lean_sector_gen.py", name, alive, classes, "GolDensity/",
                             env["DESC"]])]
    out = {"steps": []}
    for tag, cmd in steps:
        t0 = time.time()
        with open(outdir / f"{tag}.log", "w") as fh:
            r = subprocess.run(cmd, cwd=root, env=env, stdout=fh, stderr=subprocess.STDOUT)
        log(f"{tag}: exit {r.returncode} ({time.time() - t0:.0f}s)")
        out["steps"].append({"step": tag, "ok": r.returncode == 0, "seconds": round(time.time() - t0)})
        if r.returncode != 0:
            out["all_ok"] = False
            return out
    files = sorted(os.listdir(root / "GolDensity"))
    mods = lambda pat: sorted((f"GolDensity.{f[:-5]}" for f in files if re.fullmatch(pat, f)),  # noqa: E731
                              key=lambda m: int(re.findall(r"\d+$", m)[0]))
    if coupled:
        man = {"shards": mods(rf"Strip{name}D\d+\.lean"),
               "pre": [f"GolDensity.Strip{name}"],
               "blocks": (mods(rf"Strip{name}Blk\d+\.lean") + mods(rf"Strip{name}SBlk\d+\.lean")
                          + mods(rf"Strip{name}BlkW\d+\.lean") + mods(rf"Strip{name}Adm\d+\.lean")),
               "tops": [f"GolDensity.Strip{name}Edges", f"GolDensity.Strip{name}Final"],
               "axioms": [f"StripRegular.period2_density_{name}" if params.get("all_adm")
                          else f"StripRegular.{name}_density"]}
        if f"Strip{name}FData.lean" in files:
            # (2026-12-19) a pruned skeleton: its soundness modules (search/strip_lean_forbid_sound.py)
            man["pre"].append(f"GolDensity.Strip{name}FData")
            man["blocks"] += mods(rf"Strip{name}FBlk\d+\.lean")
            man["tops"].insert(1, f"GolDensity.Strip{name}FSound")
    else:
        man = None
    man = man or {"shards": mods(rf"Strip{name}D\d+\.lean"),
           "pre": [f"GolDensity.Strip{name}", f"GolDensity.Strip{alive}Data"],
           "blocks": (mods(rf"Strip{name}Blk\d+\.lean") + mods(rf"Strip{name}SBlk\d+\.lean")
                      + mods(rf"Strip{alive}Blk\d+\.lean")),
           "tops": [f"GolDensity.Strip{name}Edges", f"GolDensity.Strip{alive}Sound", f"GolDensity.Strip{name}Density",
                    f"GolDensity.Strip{name}Classes", f"GolDensity.Strip{name}Sector"],
           "axioms": [f"StripRegular.{name}_sector_density_half"]}
    text = json.dumps(man, indent=1)
    (outdir / "manifest.json").write_text(text)
    mp = params.get("manifest_path", f"GolDensity/Strip{name}.manifest.json")
    (root / mp).write_text(text)
    out.update(all_ok=True, manifest=mp, n_shards=len(man["shards"]), n_blocks=len(man["blocks"]),
               source_gb=round(sum((root / "GolDensity" / f).stat().st_size for f in files
                                   if f.startswith(f"Strip{name}") or (alive and f.startswith(f"Strip{alive}"))) / 1e9, 2))
    log(f"manifest {mp}: {out['n_shards']} shards, {out['n_blocks']} block files, {out['source_gb']} GB of source")
    return out


def unit_strip_union(params: dict, outdir: Path, log) -> dict:
    """Exact eta = 0 certificate for a union of window classes by centre rounding (roadmap S.0 / H.1,
    2026-12-09): runs search/strip_group_cert.py (carry-over of the base certificate's phi; if that
    fails, the eta = 0 LP with zero objective by interior point and exact rounding on its tight edges).
    params: base_classes, base_cert (paths relative to the repository, or "runs:<unit id>/<file>"), group ("hex+hex+...")
    or group_from (a class file: the group is its classes outside base_classes),
    name (output stem), fallback ("center"), skip_restricted (true), depth (4), bonus_classes and
    bonus_scale b (2026-12-12: the defect-cost certificate kappa(X) >= 1/b, F.1), cascade_classes, couple (true:
    the coupled LP, COUPLE_C).  The interior-point solve cannot
    resume: submit as one long job.  A previous run with an exact certificate in the directory is final."""
    root = _repo_root(params)
    name = params.get("name", "union")
    out = outdir / f"{name}.npz"
    exact = outdir / f"{name}_exact.npz"
    if exact.exists():
        log(f"{exact.name} exists: done")
        return {"exact": exact.name, "certified": True}
    def resolve(path):                       # "runs:<unit id>/<file>": the output of an earlier unit
        return str(outdir.parent / path[5:]) if path.startswith("runs:") else str(root / path)
    env = dict(os.environ, BASE_CLASSES=resolve(params["base_classes"]), BASE_CERT=resolve(params["base_cert"]),
               FALLBACK=params.get("fallback", "center"), PYTHONUNBUFFERED="1")
    if params.get("skip_restricted", True):
        env["SKIP_RESTRICTED"] = "1"
    if params.get("scc_only", True):      # centre LP on edges of cycles only (D2: 4.2 h -> 57 min, same certificate)
        env["SCC_ONLY"] = "1"
    if params.get("sym", True):           # symmetric points (generation swap, vertical flip): D2 LP 41 min -> 2 min
        env["SYM"] = "1"
    if params.get("skip_carry", False):
        env["SKIP_CARRY"] = "1"
    if params.get("words"):               # Aho-Corasick word automaton factor (R.2: {5555, aaaa} removes 0db6d's fake)
        env["WORDS"] = params["words"]
    env.pop("RECENCY", None)
    if params.get("recency"):             # (2026-12-19, [CA] I.3) memory across deaths (strip_cascade_skel.scarred_cascade)
        env["RECENCY"] = str(params["recency"])
    if params.get("forbid"):              # (2026-12-16, [CA] I.1) D_w pruning on all windows (search/strip_forbid.py)
        env["FORBID"] = str(int(params["forbid"]))
        if params.get("forbid_split"):
            env["FORBID_SPLIT"] = "1"
    if params.get("eps_interior"):        # (2026-12-10, S.6c) eps-interior LP in place of the analytic centre: any
        env["EPS_INTERIOR"] = str(params["eps_interior"])   # optimal point identifies T, so PDHG on the GPU can solve it
        env["CENTER_METHOD"] = params.get("center_method", "highspy-ipm")   # e.g. "pdhg:1e-9:400000:v"
    if params.get("eps3"):                # (2026-12-11, S.6c) three-phase PDHG solve (search/strip_eps3.py): no IPM,
        env["EPS3"] = "1"                 # no scipy LP assembly; exact in round 0 on D2 and union I
        env["EPS3_EPS"] = str(params.get("eps3_eps", 1e-4))
        env["EPS3_THETA"] = str(params.get("eps3_theta", 100))
        env["EPS3_N1"] = str(params.get("eps3_n1", 8192))
        env.pop("EPS3_STOP_SLACK", None)
        if params.get("eps3_stop_slack"):    # (2026-12-15) stop when phase 1 shows no eta = 0 point
            env["EPS3_STOP_SLACK"] = str(params["eps3_stop_slack"])
    if params.get("lean_fold"):           # (2026-12-13, [WS] E.4) the folded LP straight from the product arrays,
        env["LEAN_FOLD"] = "1"            # never the full matrix A (search/strip_lean_fold.py; same certificate)
    if params.get("bonus_classes"):       # (2026-12-12, F.1 [SR def:kappa]) certify b * chi + 1[window in X]:
        bc = params["bonus_classes"]      # an exact eta = 0 certificate proves the defect cost kappa(X) >= 1/b
        env["BONUS_CLASSES"] = bc if isinstance(bc, str) else ",".join(bc)
        env["BONUS_SCALE"] = str(int(params.get("bonus_scale", 1)))
    if params.get("depth"):               # extension depth (default 4; != 4 skips the carry-over)
        env["DEPTH"] = str(int(params["depth"]))
    if params.get("cascade_classes"):     # (2026-12-14) the cascade skeleton of these classes at depths 1..depth
        env["CASCADE_CLASSES"] = resolve(params["cascade_classes"])   # (search/strip_cascade_skel.py)
    if params.get("couple"):              # (2026-12-14, C-b) rotation coupling as zero-orbit-sum window adjustments
        env["COUPLE_C"] = "1"             # (search/strip_cpl.py; unknowns u, saved as uD in the exact certificate)
    env.pop("SEA_CLASSES", None)
    if params.get("sea_classes"):         # (2026-12-24, [SG] Q.1) eta = 0 on the sea of these classes only: the edges
        env["SEA_CLASSES"] = resolve(params["sea_classes"])   # reading their windows inside the product of all of W
    if params.get("series", 0):           # Fourier-Motzkin series reduction of the folded LP (D2: IPM 139 s -> 20 s at 8,
        env["SERIES"] = str(int(params["series"]))   # exact in round 0; but the IPM stalled at union I scale: off by default)
    group = params.get("group", "")
    if params.get("group_from"):          # (2026-12-13, B.13) the group is a class file minus the base, e.g. the
        from . import pairwin              # final iterated core of unit 121 (runs:strip-core-iter-full/core_d4.classes.json)
        canon = pairwin.canon_table()
        base = {int(canon[int(c)]) for c in json.loads(Path(resolve(params["base_classes"])).read_text())}
        core = {int(canon[int(c)]) for c in json.loads(Path(resolve(params["group_from"])).read_text())}
        extra = sorted(core - base)
        log(f"group_from {params['group_from']}: {len(core)} classes, {len(core & base)} of the base's {len(base)}, "
            f"{len(extra)} outside it (the group)")
        group = "+".join("%05x" % c for c in extra)
    cmd = [sys.executable, str(root / "search" / "strip_group_cert.py"), str(out), group,
           str(params.get("thresh", 1e-6))]
    lines = []
    with subprocess.Popen(cmd, cwd=root, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True) as p:
        for ln in p.stdout:
            ln = ln.rstrip()
            lines.append(ln)
            log(ln)
    ok = exact.exists()
    rec = {"returncode": p.returncode, "certified": ok, "exact": exact.name if ok else None,
           "classes": f"{name}_classes.json", "tail": lines[-8:]}
    if any(ln.startswith("NO ETA = 0 POINT") or "eps3 stop: no eta = 0 point" in ln for ln in lines):
        rec["stopped"] = "no eta = 0 point (eps3 stop rule)"     # an answer, not a failure (2026-12-19)
    return rec


def unit_strip_skel_size(params: dict, outdir: Path, log) -> dict:
    """Sizes and strongly connected components of union skeletons E_d(up) x E_d(down) (roadmap S.6,
    2026-12-11): runs search/strip_skel_scc.py for each job {classes (path relative to the repository),
    extra ("hex+hex"), depth}.  The final A3 skeleton and the blowup unions (H + C2, H + 0c663) no
    longer fit the laptop (H + C2 was killed above 10 GB while building the up automaton).
    Output: skel_scc.jsonl, one line per job (K, states on cycles, largest components, seconds)."""
    root = _repo_root(params)
    out = outdir / "skel_scc.jsonl"
    done = set()
    if out.exists():
        done = {(json.loads(ln)["classes"], json.loads(ln)["extra"], json.loads(ln)["depth"]) for ln in out.read_text().splitlines() if ln}
    res = []
    for job in params["jobs"]:
        cl = str(root / job["classes"])
        key = (os.path.basename(cl), job.get("extra", ""), int(job.get("depth", 4)))
        if key in done:
            log(f"{key} done")
            continue
        env = dict(os.environ, DEPTH=str(job.get("depth", 4)), PYTHONUNBUFFERED="1")
        t0 = time.time()
        p = subprocess.run([sys.executable, str(root / "search" / "strip_skel_scc.py"), str(out), cl, job.get("extra", "")],
                           cwd=root, env=env, capture_output=True, text=True)
        log(f"{key}: returncode {p.returncode} in {time.time() - t0:.0f}s; {p.stdout.strip()[-400:]} {p.stderr.strip()[-400:]}")
        res.append({"job": list(key), "returncode": p.returncode})
    return {"jobs": res, "out": out.name}


def unit_strip_family_filter(params: dict, outdir: Path, log) -> dict:
    """Cooperating defect families at a larger depth (roadmap F.0, 2026-12-12): search/strip_family_filter.py
    on BASE + X for every family X of a JSONL file (lines with "family" or "survivors"), split over
    ``workers`` processes (each a resumable family_w<k>.jsonl).  params: depth (4), base_classes,
    families (paths relative to the repository, or "runs:<unit id>/<file>"), workers (4), min_size (1).
    At depth 4 one family next to the 165 classes is an A3-size product (1.5e9 edges, ~100 GB in the
    Python build).  Outcome: the survivor set of each family."""
    root = _repo_root(params)

    def resolve(path):
        if path.startswith("runs:"):
            return str(outdir.parent / path[5:])
        return str(Path(path) if Path(path).is_absolute() else root / path)
    base = resolve(params["base_classes"])
    fams = []
    for ln in Path(resolve(params["families"])).read_text().splitlines():
        if ln.strip():
            r = json.loads(ln)
            f = sorted(r.get("survivors", r.get("family")))
            if len(f) >= int(params.get("min_size", 1)) and f not in fams:
                fams.append(f)
    nw = max(1, min(int(params.get("workers", 4)), len(fams)))
    log(f"{len(fams)} families, depth {params.get('depth', 4)}, {nw} workers")
    procs = []
    for w in range(nw):
        part = outdir / f"families_in_w{w}.jsonl"
        part.write_text("".join(json.dumps({"family": f}) + "\n" for f in fams[w::nw]))
        args = [sys.executable, str(root / "search" / "strip_family_filter.py"), str(params.get("depth", 4)),
                str(outdir / f"family_w{w}.jsonl"), base, str(part)]
        procs.append(subprocess.Popen(args, cwd=root, env=dict(os.environ, PYTHONUNBUFFERED="1"),
                                      stdout=subprocess.DEVNULL, stderr=open(outdir / f"family_w{w}.err", "a")))
    codes = [p.wait() for p in procs]
    recs = []
    for w in range(nw):
        f = outdir / f"family_w{w}.jsonl"
        if f.exists():
            recs += [json.loads(ln) for ln in f.read_text().splitlines() if ln.strip()]
    log(f"{len(recs)} of {len(fams)} families done; return codes {codes}")
    return {"done": len(recs), "families": len(fams), "returncodes": codes,
            "survivors": [{"family": r["family"], "survivors": r["survivors"], "K": r.get("K")} for r in recs]}


def unit_strip_core_iter(params: dict, outdir: Path, log) -> dict:
    """Iterated cycle core with growing depth (roadmap B.13, 2026-12-13): search/strip_cycle_core.py at each
    depth of ``depths`` in turn, each starting from the previous core.  Rigorous by B.13(a) with plain
    products: on the row segments between columns with a window outside the current set within d + 1
    rows, the extension skeleton is locally sound, so a segment is a path of the plain product and a rank
    on it bounds the dropped windows per row (Lean: `GolDensity/StripCount.lean`, `RankTab` in
    `GolDensity/StripRank.lean`); the final core is what the block lemma needs.  params: base_classes (JSON
    list), extra_from (optional: a strip-family-filter result.json, whose survivors are added; paths may be
    "runs:<unit id>/<file>"), depths ([1, 2, 3, 4]), rounds (50), max_up (stop at a depth whose upward
    extension automaton exceeds this many states), implicit (use search/strip_core_implicit.py; implicit_cap,
    implicit_maxcap: hash slots to start with / to give up at), down_depths (one downward depth per depth:
    asymmetric skeletons, CORE_DD), skip_too_large (go on to the next depth instead of stopping).  Resumable: a depth whose core_d<d>.json
    reached its fixpoint is skipped.  Outcome: per depth, the core size, its outside part and the product
    size of the last round."""
    root = _repo_root(params)

    def resolve(path):
        if path.startswith("runs:"):
            return str(outdir.parent / path[5:])
        return str(Path(path) if Path(path).is_absolute() else root / path)
    from . import pairwin
    canon = pairwin.canon_table()
    base = sorted({int(canon[int(c)]) for c in json.loads(Path(resolve(params["base_classes"])).read_text())})
    cls = set(base)
    if params.get("extra_from"):
        r = json.loads(Path(resolve(params["extra_from"])).read_text())
        for rec in r.get("outcome", r).get("survivors", []):
            cls |= {int(x, 16) if isinstance(x, str) else int(x) for x in rec["survivors"]}
    cur = outdir / "core_in.json"
    cur.write_text(json.dumps(sorted(cls)))
    log(f"{len(cls)} classes in ({len(cls) - len(base)} outside the base)")
    out = []
    dds = params.get("down_depths")               # (2026-12-13) asymmetric (d, dd) skeletons, one dd per depth
    for i_d, d in enumerate(params.get("depths", [1, 2, 3, 4])):
        dd = dds[i_d] if dds else None
        f = outdir / (f"core_d{d}.json" if dd in (None, d) else f"core_d{d}_{dd}.json")
        rec = json.loads(f.read_text()) if f.exists() else None
        if not (rec and rec.get("fixpoint")):
            if rec and rec.get("core"):              # resume this depth from its last finished round
                cur = outdir / f"core_d{d}.resume.json"
                cur.write_text(json.dumps(rec["core"]))
                log(f"depth {d}: resuming from round {len(rec.get('rounds', []))} ({len(rec['core'])} classes)")
            left = _time_left(params, log)
            # (2026-12-13, [WS] E.3) implicit: search/strip_core_implicit.py (Pearce SCC over generated successors,
            # no joint skeleton table, no edge list; implicit_cap / implicit_maxcap set its hash table in slots)
            script = "strip_core_implicit.py" if params.get("implicit") else "strip_cycle_core.py"
            args = [sys.executable, str(root / "search" / script), str(d), str(f), str(cur),
                    str(params.get("rounds", 50))]
            log(f"depth {d}: " + " ".join(args[1:]))
            env = dict(os.environ, PYTHONUNBUFFERED="1")
            if params.get("max_up"):
                env["MAX_UP"] = str(params["max_up"])
            if params.get("max_k"):           # (2026-12-13) joint skeleton guard before the product build
                env["MAX_K"] = str(params["max_k"])
            if dd is not None:
                env["CORE_DD"] = str(int(dd))
            if params.get("implicit_cap"):
                env["IMPLICIT_CAP"] = str(int(params["implicit_cap"]))
            if params.get("implicit_maxcap"):
                env["IMPLICIT_MAXCAP"] = str(int(params["implicit_maxcap"]))
            p = subprocess.run(args, cwd=root, env=env,
                               stdout=open(f.with_suffix(".log"), "a"), stderr=subprocess.STDOUT,
                               timeout=None if left is None else max(60, left - 300))
            rec = json.loads(f.read_text()) if f.exists() else None
            if rec and rec.get("too_large"):
                out.append({"depth": d, "down_depth": dd, "fixpoint": False, "too_large": rec["rounds"][-1]})
                if params.get("skip_too_large"):
                    # (2026-12-13) go on to the next (depth, down depth) from the last finished round's core,
                    # which is rigorous (each round is)
                    log(f"depth ({d}, {dd}): too large ({rec['rounds'][-1]}); skipping")
                    cur = f.with_suffix(".classes.json")
                    cur.write_text(json.dumps(rec["core"]))
                    continue
                log(f"depth {d}: too large ({rec['rounds'][-1]}); stopping")
                break
            if not (rec and rec.get("fixpoint")):
                log(f"depth {d}: no fixpoint (return code {p.returncode}); stopping")
                out.append({"depth": d, "fixpoint": False, "rounds": (rec or {}).get("rounds", [])})
                break
        core = rec["core"]
        last = rec["rounds"][-1]
        out.append({"depth": d, "down_depth": dd, "fixpoint": True, "core": len(core),
                    "outside": len(set(core) - set(base)), "K": last.get("K"), "edges": last.get("edges"),
                    "nverts": last.get("nverts")})
        log(f"depth {d}: core {len(core)} ({len(set(core) - set(base))} outside the base), K {last.get('K')}, "
            f"{last.get('edges')} edges")
        cur = f.with_suffix(".classes.json")
        cur.write_text(json.dumps(core))
    return {"depths": out}


def unit_strip_kappa_triage(params: dict, outdir: Path, log) -> dict:
    """Defect-cost triage of window classes relative to an exact core certificate (roadmap F.1/K.1,
    2026-12-11): search/strip_kappa_triage.py on each class (exact: the core's letter table carried
    along the joint run, max cycle mean by csrc/cycle_mean.c, bisection on the bonus t).
    params: base_classes, base_cert (paths relative to the repository; default the 69-class core and
    its depth-4 exact certificate), classes ("glue:A3" = every admissible class outside A3, 2 942
    classes, or a list of hex codes), slice [i, n] (every n-th class from the i-th, for job arrays),
    workers (parallel processes, default 8), depth (4), tmax, bits, kmin; words (the base
    certificate's word factor); base paths may be "runs:<unit id>/<file>"; classes may be
    "json:<path>" (a JSON list of codes).  Each worker appends to
    triage_w<k>.jsonl and skips classes already there, so a resubmission continues.  ~6 min a class
    at depth 4 on the 69 (search/logs/strip_kappa_triage_pilot.log).  Outcome: counts per triage
    outcome and the classes that need the LP (weak, carry fails)."""
    from . import allowed
    root = _repo_root(params)

    def resolve(path):                       # "runs:<unit id>/<file>": the output of an earlier unit
        if path.startswith("runs:"):
            return str(outdir.parent / path[5:])
        return str(Path(path) if Path(path).is_absolute() else root / path)
    base_cl = resolve(params.get("base_classes", "hpc/units/data/support_A2D_3x10.json"))
    base_cert = resolve(params.get("base_cert", "results/local/S69_depth4_exact_certificate.npz"))
    spec = params.get("classes", "glue:A3")
    if isinstance(spec, str) and spec.startswith("glue:"):
        cls = [int(c) for c in allowed.glue_classes(spec.split(":", 1)[1])]
    elif isinstance(spec, str) and spec.startswith("json:"):   # a JSON list of class codes
        cls = [int(c) for c in json.loads(Path(resolve(spec[5:])).read_text())]
    else:
        cls = allowed.parse_classes(spec)
    i, n = params.get("slice", [0, 1])
    cls = sorted(cls)[int(i)::int(n)]
    nw = max(1, min(int(params.get("workers", 8)), len(cls)))
    env = dict(os.environ, PYTHONUNBUFFERED="1", DEPTH=str(params.get("depth", 4)))
    env.pop("WORDS", None)
    if params.get("words"):                  # the base certificate's word factor (A3: "5555,aaaa")
        env["WORDS"] = str(params["words"])
    for k in ("tmax", "bits", "kmin"):
        if k in params:
            env[k.upper()] = str(params[k])
    log(f"{len(cls)} classes (slice {i}/{n}) relative to {os.path.basename(base_cl)}; {nw} workers")
    procs = []
    for w in range(nw):
        out = outdir / f"triage_w{w}.jsonl"
        args = [sys.executable, str(root / "search" / "strip_kappa_triage.py"), str(out), base_cl, base_cert]
        args += [f"0x{c:05x}" for c in cls[w::nw]]
        procs.append(subprocess.Popen(args, cwd=root, env=env, stdout=subprocess.DEVNULL,
                                      stderr=open(outdir / f"triage_w{w}.err", "a")))
    codes = [p.wait() for p in procs]
    recs = {}
    for w in range(nw):
        f = outdir / f"triage_w{w}.jsonl"
        if f.exists():
            for ln in f.read_text().splitlines():
                if ln.strip():
                    r = json.loads(ln)
                    recs[r["class"]] = r
    counts = {}
    for r in recs.values():
        counts[r["outcome"]] = counts.get(r["outcome"], 0) + 1
    to_lp = sorted(c for c, r in recs.items() if r["outcome"] in ("weak", "carry fails"))
    log(f"{len(recs)} of {len(cls)} classes triaged: {counts}; return codes {codes}")
    return {"classes": len(cls), "triaged": len(recs), "counts": counts, "to_lp": to_lp,
            "returncodes": codes}


KINDS = {
    "strip-core-iter": unit_strip_core_iter,
    "strip-family-filter": unit_strip_family_filter,
    "strip-kappa-triage": unit_strip_kappa_triage,
    "strip-skel-size": unit_strip_skel_size,
    "lean-blocks": unit_lean_blocks,
    "strip-lean-export": unit_strip_lean_export,
    "strip-union": unit_strip_union,
    "selftest": unit_selftest,
    "pdhg-bench": unit_pdhg_bench,
    "thin-lp": unit_thin_lp,
    "family-closure": unit_family_closure,
    "vperiod-closure": unit_vperiod_closure,
    "hall-family": unit_hall_family,
    "lean-build": unit_lean_build,
    "sat-cubes": unit_sat_cubes,
    "strip-cegar": unit_strip_cegar,
    "strip-ext-depth": unit_strip_ext_depth,
    "strip-coupled-eta": unit_strip_coupled_eta,
    "strip-bf-check": unit_strip_bf_check,
}


# ---------------------------------------------------------------------------------------------
# running and ingesting
# ---------------------------------------------------------------------------------------------

def _sha256(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for blk in iter(lambda: f.read(1 << 20), b""):
            h.update(blk)
    return h.hexdigest()


def _job_deadline(unit: dict, t0: float) -> float | None:
    """When the batch system will stop the job (epoch seconds), if known: ``GOL_DENSITY_DEADLINE``,
    then ``SLURM_JOB_END_TIME``, then (inside a SLURM job) the start plus the unit's hours."""
    for var in ("GOL_DENSITY_DEADLINE", "SLURM_JOB_END_TIME"):
        v = os.environ.get(var, "")
        if v.isdigit():
            return float(v)
    hours = unit.get("resources", {}).get("hours")
    if os.environ.get("SLURM_JOB_ID") and hours:
        return t0 + 3600 * float(hours)
    return None


def run_unit(unit: dict | str | Path, outdir: str | Path | None = None, echo: bool = True) -> dict:
    """Run a unit (dict or path to its JSON) into ``outdir`` (default ``runs/<id>``)."""
    if not isinstance(unit, dict):
        unit_dir = str(Path(unit).resolve().parent)
        unit = json.load(open(unit))
        unit.setdefault("params", {})["_unit_dir"] = unit_dir
    else:
        unit = json.loads(json.dumps(unit))           # the caller's dict is not modified
    unit.setdefault("params", {})
    if unit["kind"] not in KINDS:
        raise KeyError(f"unknown unit kind {unit['kind']!r}; known: {', '.join(KINDS)}")
    out = Path(outdir or Path("runs") / unit["id"])
    out.mkdir(parents=True, exist_ok=True)
    prev = _previous_result(unit, out)
    if prev is not None and prev.get("complete") and not check_manifest(out):
        if echo:
            print(f"unit {unit['id']} is already complete in {out}; nothing to do", flush=True)
        return prev
    (out / "MANIFEST.sha256").unlink(missing_ok=True)
    logf = open(out / "log.txt", "a")
    t0 = time.time()

    def log(msg):
        line = f"[{time.time() - t0:8.0f}s] {msg}"
        logf.write(line + "\n")
        logf.flush()
        if echo:
            print(line, flush=True)

    log(f"unit {unit['id']} ({unit['kind']}) started")
    deadline = _job_deadline(unit, t0)
    if deadline:
        unit["params"]["_deadline"] = deadline
        unit["params"]["_job_seconds"] = deadline - t0
        log(f"job deadline in {(deadline - t0) / 3600:.1f} h")
    if prev is not None and (prev.get("ok") or prev.get("partial")) and prev.get("outcome"):
        unit["params"]["_previous"] = prev["outcome"]
        log("an earlier run of this unit is in the directory; its finished parts are kept")
    result = {"unit": unit, "provenance": provenance(), "ok": False, "complete": False}
    partial = {}

    def save_partial(outcome):
        """Write the finished parts to result.json now (marked partial, with no manifest), so that a
        job the batch system kills later in the unit keeps them (2026-12-03: the A3g1 unit lost its
        converged 3x9 and 3x10 rows in every job, because each job was killed while building 3x11
        and result.json is otherwise written only at the end)."""
        partial["outcome"] = outcome
        rec = {"unit": {**unit, "params": {k: v for k, v in unit["params"].items()
                                           if k not in ("_previous", "_save_partial")}},
               "provenance": result["provenance"], "ok": False, "partial": True, "complete": False,
               "outcome": outcome, "seconds": time.time() - t0}
        if prev is not None:
            rec["earlier_runs"] = prev.get("earlier_runs", 0)
            rec["seconds_all_runs"] = prev.get("seconds_all_runs", prev.get("seconds", 0))
        tmp = out / "result.json.tmp"
        with open(tmp, "w") as f:
            json.dump(rec, f, indent=1, default=str)
        os.replace(tmp, out / "result.json")

    unit["params"]["_save_partial"] = save_partial
    try:
        result["outcome"] = KINDS[unit["kind"]](unit.get("params", {}), out, log)
        result["ok"] = True
        result["complete"] = _complete(unit, result["outcome"])
    except Exception as e:  # the failure is part of the record
        result["error"] = f"{type(e).__name__}: {e}"
        result["traceback"] = traceback.format_exc()
        log(f"FAILED: {result['error']}")
        if "outcome" in partial:              # what finished before the failure is kept
            result["outcome"], result["partial"] = partial["outcome"], True
    unit["params"].pop("_previous", None)
    unit["params"].pop("_save_partial", None)
    if prev is not None:
        result["earlier_runs"] = prev.get("earlier_runs", 0) + 1
        result["seconds_all_runs"] = prev.get("seconds_all_runs", prev.get("seconds", 0)) + time.time() - t0
    result["seconds"] = time.time() - t0
    log(f"unit finished: ok = {result['ok']}, complete = {result['complete']} ({result['seconds']:.0f}s)")
    logf.close()
    with open(out / "result.json", "w") as f:
        json.dump(result, f, indent=1, default=str)
    files = sorted(p for p in out.rglob("*") if p.is_file() and p.name != "MANIFEST.sha256"
                   and not _external_log(p.name))
    with open(out / "MANIFEST.sha256", "w") as f:
        for p in files:
            f.write(f"{_sha256(p)}  {p.relative_to(out)}\n")
    return result


def _public(unit: dict) -> dict:
    """The unit without the bookkeeping keys that run_unit adds (``_deadline``, ``_unit_dir``, ...)."""
    u = json.loads(json.dumps(unit, default=str))
    u["params"] = {k: v for k, v in u.get("params", {}).items() if not k.startswith("_")}
    return u


def _previous_result(unit: dict, out: Path) -> dict | None:
    """The result of an earlier run of the same unit (same kind and parameters) in ``out``."""
    rf = out / "result.json"
    if not rf.exists():
        return None
    try:
        prev = json.load(open(rf))
    except (OSError, ValueError):
        return None
    if _public(prev.get("unit", {})).get("params") != _public(unit)["params"] or prev["unit"].get("kind") != unit["kind"]:
        return None
    if prev.get("ok"):
        # recomputed, not read: results written before 2026-11-25 have no flag, and the rule can change
        # (2026-12-19: a failed lean-blocks unit was stored complete, so its resubmission did nothing)
        prev["complete"] = _complete(unit, prev.get("outcome", {}))
    return prev


def _complete(unit: dict, outcome: dict) -> bool:
    """Whether a resubmission would have anything left to do."""
    params = unit.get("params", {})
    if unit["kind"] == "thin-lp":
        rows = outcome.get("rows", [])
        return len(rows) == len(params.get("heights", [])) and all(_thin_row_complete(r, params) for r in rows)
    if unit["kind"] in ("family-closure", "vperiod-closure"):
        return len([r for r in outcome.get("closures", []) if not r.get("interrupted")]) == \
            len(params.get("families", params.get("periods", [])))
    if unit["kind"] == "hall-family":
        return len([r for r in outcome.get("families", []) if not r.get("interrupted")]) == len(params.get("families", []))
    if unit["kind"] == "sat-cubes":
        return outcome.get("sat_cube") is not None or bool(outcome.get("unsat"))
    if unit["kind"] == "lean-blocks":
        # (2026-12-19) a failed module leaves work: a resubmission (after a fix) rebuilds what failed and
        # skips what built (unit 190 failed at StripBnd2 and was recorded complete)
        return bool(outcome.get("all_ok")) and outcome.get("audit", {}).get("ok", True)
    return True


def _external_log(name: str) -> bool:
    """Files written by the batch system, which keeps appending to them after the unit has finished
    (the job script echoes a summary and a finishing time).  They are copied but not checksummed."""
    return name.startswith("slurm-") and name.endswith(".out")


def check_manifest(rundir: str | Path) -> list[str]:
    """Problems with a run directory (empty list: complete and intact)."""
    rd = Path(rundir)
    man = rd / "MANIFEST.sha256"
    if not man.exists():
        return ["no MANIFEST.sha256: the run did not finish"]
    bad = []
    for line in man.read_text().splitlines():
        digest, name = line.split("  ", 1)
        if _external_log(Path(name).name):          # manifests written before 2026-11-25 list it
            continue
        p = rd / name
        if not p.exists():
            bad.append(f"missing file {name}")
        elif _sha256(p) != digest:
            bad.append(f"checksum mismatch for {name}")
    return bad


def ingest(rundir: str | Path, results_dir: str | Path = "results", max_artifact_mb: float = 5.0) -> dict:
    """Validate a finished run and file it under ``results/<id>/``.  Returns the result."""
    rd = Path(rundir)
    problems = check_manifest(rd)
    if problems:
        raise RuntimeError(f"{rd}: " + "; ".join(problems))
    result = json.load(open(rd / "result.json"))
    dest = Path(results_dir) / result["unit"]["id"]
    dest.mkdir(parents=True, exist_ok=True)
    kept, left = [], []
    for p in sorted(rd.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(rd)
        if p.stat().st_size <= max_artifact_mb * 2 ** 20:
            (dest / rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(p, dest / rel)
            kept.append(str(rel))
        else:
            left.append({"file": str(rel), "bytes": p.stat().st_size, "sha256": _sha256(p),
                         "location": str(p.resolve())})
    if left:
        with open(dest / "LARGE_ARTIFACTS.json", "w") as f:
            json.dump(left, f, indent=1)
    index = Path(results_dir) / "index.jsonl"
    line = {"id": result["unit"]["id"], "kind": result["unit"]["kind"], "ok": result["ok"],
            "why": result["unit"].get("why"), "commit": result["provenance"].get("git_commit"),
            "host": result["provenance"].get("host"), "time_utc": result["provenance"].get("time_utc"),
            "seconds": result.get("seconds"), "summary": summarize(result)}
    old = [json.loads(ln) for ln in index.read_text().splitlines()] if index.exists() else []
    old = [o for o in old if o["id"] != line["id"]] + [line]
    index.write_text("".join(json.dumps(o) + "\n" for o in old))
    return result


def summarize(result: dict) -> str:
    """One-line human summary of a result."""
    if not result.get("ok"):
        return "FAILED: " + str(result.get("error"))
    o, kind = result["outcome"], result["unit"]["kind"]
    if result.get("complete") is False:
        return "INCOMPLETE (resubmit to continue): " + summarize(dict(result, complete=None))
    if kind == "thin-lp":
        parts = []
        for r in o["rows"]:
            if "value" not in r:
                parts.append(f"{r['width']}x{r['height']}: {r['words']} words enumerated"
                             + (" (not solved: no time left)" if r.get("status") == "NotStarted" else ""))
                continue
            s = f"{r['width']}x{r['height']}: {r['value']:.6f} (bound {r['bound']:.6f})"
            if r.get("status") not in (None, "Optimal", "Converged"):
                s += f" [{r['status']}: the bound is valid, the value is not optimal]"
            ex = r.get("exact")
            if ex and ex.get("interrupted"):
                s += " exact: refinement interrupted (resubmit)"
            if ex and ex.get("method") == "vertex" and ex.get("ok"):
                s += f" exact {ex['value']}" + ("" if ex.get("verified_on_all_words") else " NOT VERIFIED")
            if ex and ex.get("method") == "bellman-ford":
                s += f" BF {ex['target']}: {'exact' if ex['valid'] else 'cycle'}"
            parts.append(s)
        return f"{o['sector']}{' +rot' if o['rot'] else ''}: " + "; ".join(parts)
    if kind in ("family-closure", "vperiod-closure"):
        new = sorted({c for r in o["closures"] for c in r.get("new_classes", [])})
        return (f"{sum(not r.get('interrupted') for r in o['closures'])} closure tests; density <= 1/2 in all: {o['all_density_le_half']}; "
                f"new classes: {new or 'none'}")
    if kind == "hall-family":
        return "H1 " + ("holds" if o["all_hold"] else "FAILS") + " in " + ", ".join(
            f"({r['a']},{r['b']})" + (" (interrupted)" if r.get("interrupted") else "" if r["holds"] else " VIOLATED")
            for r in o["families"])
    if kind == "pdhg-bench":
        return f"{o['orbit_rows']} rows: " + "; ".join(
            f"{len(r['devices'])} dev " + (f"{r['seconds_per_iteration']:.3f} s/it" if "error" not in r else r["error"])
            for r in o["layouts"])
    if kind == "selftest":
        devs = o["devices"] if isinstance(o["devices"], dict) else {}
        return "self-test ok; pdhg on " + ", ".join(f"{d} ({v['seconds']:.1f}s)" for d, v in devs.items())
    if kind == "sat-cubes" and "runs" in o:
        if o.get("sat_cube") is not None:
            return f"{o['problem']}: SAT at size {o['sat_size']} (cube {o['sat_cube']})"
        n = sum(1 for r in o["runs"] if r.get("unsat"))
        return f"{o['problem']}: UNSAT for {n}/{len(o['sizes'])} sizes" + ("" if o.get("unsat") else " (resubmit to continue)")
    if kind == "sat-cubes":
        what = f"{o['problem']} {o['size']}" + (f" margin {o['margin']}" if o.get("margin") else "") + \
            (" (rule only on Q)" if o.get("qlocal") else "")
        if o.get("sat_cube") is not None:
            return f"{what}: SAT (cube {o['sat_cube']})"
        return f"{what}: " + ("UNSAT in all cubes" if o.get("unsat") else f"{len(o['done'])}/{o['cubes']} cubes done")
    if kind == "strip-coupled-eta" and "jobs" in o:
        return "; ".join(f"{j['key']}: " + ("cancelled" + (f" (~{j['eta_estimate']:.6g})" if j.get("eta_estimate") is not None else "")
                                            if j.get("cancelled") else "eta " + (f"{j['eta']:.6g}" if j.get("eta") is not None else "?"))
                         for j in o["jobs"])
    if kind == "lean-build":
        return f"{sum(t['ok'] for t in o['targets'])}/{len(o['targets'])} targets built; audit {o.get('audit')}"
    return "ok"
