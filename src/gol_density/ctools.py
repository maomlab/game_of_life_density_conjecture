"""Wrappers for the C tools in ``csrc/`` (exact closure tests on families and vertical periods).

The tools read a *table file*: 2^18 bytes indexed by the pair-window code, bit 0 = admissible,
bit 1 = allowed.  They decide, for one translation family or one vertical period,

* whether every period-2 configuration of the family has density <= 1/2 (Bellman-Ford converges on
  the transfer graph), and
* which window codes occur on its density-1/2 cycles (the cycles of the tight subgraph).

Windows on density-1/2 cycles that are outside the allowed set are *new genuine classes*: the
allowed set was incomplete.  This is how A1, A2 and A3 were found.

Binaries are looked up in ``$GOL_DENSITY_BIN``, then ``csrc/bin`` of the source tree, then PATH.
Build them with ``make -C csrc``.
"""
from __future__ import annotations

import os
import re
import shutil
import subprocess
import time
from dataclasses import dataclass, field
from pathlib import Path

import numpy as np

from . import allowed as allowed_mod
from . import pairwin


def find_tool(name: str) -> str:
    cands = []
    if os.environ.get("GOL_DENSITY_BIN"):
        cands.append(Path(os.environ["GOL_DENSITY_BIN"]) / name)
    cands.append(Path(__file__).resolve().parents[2] / "csrc" / "bin" / name)
    for c in cands:
        if c.exists():
            return str(c)
    w = shutil.which(name)
    if w:
        return w
    raise FileNotFoundError(f"C tool {name!r} not found; run `make -C csrc` or set GOL_DENSITY_BIN")


def write_tables(path, allowed_table: np.ndarray) -> None:
    """Write the 2^18-byte table file (bit 0 admissible, bit 1 allowed)."""
    adm = pairwin.admissible_table()
    assert (allowed_table <= adm).all()
    (adm.astype(np.uint8) | (allowed_table.astype(np.uint8) << 1)).tofile(str(path))


@dataclass
class ClosureResult:
    """Outcome of a closure test."""

    kind: str                       #: 'family' or 'vperiod'
    params: dict
    density_le_half: bool           #: Bellman-Ford converged: no configuration above 1/2
    codes_on_cycles: int            #: window codes on density-1/2 cycles
    new_codes: list = field(default_factory=list)      #: of those, the codes outside the allowed set
    new_classes: list = field(default_factory=list)    #: their classes (hex strings)
    core_states: int | None = None
    max_potential: int | None = None
    seconds: float = 0.0
    log: str = ""

    def to_json(self) -> dict:
        d = dict(self.__dict__)
        d["new_codes"] = [f"{c:#07x}" for c in self.new_codes]
        return d


def _run(cmd):
    """Run a tool.  Exit code 2 means a positive cycle: a configuration of density above 1/2 (a
    counterexample to the conjecture, or a bug); it is returned, not raised."""
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode not in (0, 2):
        raise RuntimeError(f"{cmd[0]} failed with exit code {r.returncode}:\n{r.stderr[-2000:]}")
    return r


def _classify(win_file, allowed_table):
    on = np.flatnonzero(np.fromfile(str(win_file), dtype=np.uint8))
    new = on[~allowed_table[on]]
    canon = pairwin.canon_table()
    return len(on), [int(c) for c in new], sorted({f"{int(c):#07x}" for c in canon[new]})


def family_closure(a: int, b: int, allowed: str | np.ndarray = "A3", workdir=".", threads: int = 4,
                   depth: int = 16, core_tool: str = "fam_core_fast", keep_core: bool = True,
                   save_cycles: bool = True) -> ClosureResult:
    """Closure test for the family of period-2 configurations invariant under the primitive (a, b).

    Builds the core of the family's de Bruijn graph (states on bi-infinite walks; the expensive
    step: 2^(4r) candidate states, r = |a| + |b|) and runs Bellman-Ford on it.  Files are written to
    ``workdir``; the core is reused if present.
    """
    t0 = time.time()
    wd = Path(workdir)
    wd.mkdir(parents=True, exist_ok=True)
    table = allowed_mod.allowed_table(allowed) if isinstance(allowed, str) else allowed
    tab = wd / "tables.bin"
    write_tables(tab, table)
    core = wd / f"fam_core_{a}_{b}.u64"
    log = ""
    if not (core.exists() and core.stat().st_size > 0):
        r = _run([find_tool(core_tool), str(a), str(b), str(tab), str(core), str(depth), str(threads)])
        log += r.stdout
    win = wd / f"win_{a}_{b}.bin"
    cmd = [find_tool("fam_tight"), str(a), str(b), str(core), str(tab), str(win), str(threads)]
    if save_cycles:
        cmd.append(str(wd / f"cycles_{a}_{b}.bin"))
    r = _run(cmd)
    log += r.stdout + (r.stderr if r.returncode == 2 else "")
    conv = r.returncode == 0 and "converged" in r.stdout and "density <= 1/2" in r.stdout
    m = re.search(r"(\d+) core states", r.stdout)
    mp = re.search(r"max potential (\d+)", r.stdout)
    n_on, new, cls = _classify(win, table) if win.exists() else (0, [], [])
    if not keep_core:
        core.unlink(missing_ok=True)
    return ClosureResult("family", {"a": a, "b": b, "allowed": allowed if isinstance(allowed, str) else "custom"},
                         conv, n_on, new, cls, int(m.group(1)) if m else None,
                         int(mp.group(1)) if mp else None, time.time() - t0, log)


def vperiod_closure(p: int, allowed: str | np.ndarray = "A3", workdir=".", threads: int = 4,
                    symmetric: bool | None = None, hashbits: int | None = None) -> ClosureResult:
    """Closure test for period-2 configurations with vertical period p (invariant under (0, p)).

    Uses ``vper_tight`` for p <= 7 and ``vper_sym`` (potentials on symmetry classes of keys) above,
    unless ``symmetric`` is given.  Cost grows by about 15x per unit of p: p = 8 takes minutes, p = 9
    about 2 hours on 11 threads, p = 10 needs a large node (see hpc/).
    """
    t0 = time.time()
    wd = Path(workdir)
    out = wd / f"vper_{p}"
    out.mkdir(parents=True, exist_ok=True)
    table = allowed_mod.allowed_table(allowed) if isinstance(allowed, str) else allowed
    tab = wd / "tables.bin"
    write_tables(tab, table)
    sym = (p >= 8) if symmetric is None else symmetric
    cmd = [find_tool("vper_sym" if sym else "vper_tight"), str(p), str(tab), str(out), str(threads)]
    if sym and hashbits:
        cmd.append(str(hashbits))
    r = _run(cmd)
    win = out / "cyc_windows.bin"
    conv = r.returncode == 0 and "density <= 1/2" in r.stdout
    n_on, new, cls = _classify(win, table) if (conv and win.exists()) else (0, [], [])
    mp = re.search(r"max potential (\d+)", r.stdout)
    return ClosureResult("vperiod", {"p": p, "allowed": allowed if isinstance(allowed, str) else "custom"},
                         conv, n_on, new, cls, None, int(mp.group(1)) if mp else None, time.time() - t0,
                         r.stdout + (r.stderr if r.returncode == 2 else ""))
