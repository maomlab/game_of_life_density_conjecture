"""Command-line interface: ``gol-density <command>``.

Commands
    info                 versions, devices, C tools found
    thin-lp              solve coupled thin LPs for one sector (writes a result directory)
    closure              closure test of an allowed set on families and vertical periods
    witness              check the stored witness oscillators and report their window classes
    unit run FILE        run a work unit (hpc/units/*.json)
    unit ingest DIR      validate a finished run and file it under results/
    unit list [DIR]      one line per ingested result

Every command that computes something writes ``result.json`` with provenance; nothing is quoted
from solver output without the verified bound next to it.
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from . import __version__


def _cmd_info(args):
    from . import allowed, ctools, pairwin, units

    print(f"gol-density {__version__}")
    for k, v in units.provenance().items():
        print(f"  {k}: {v}")
    adm = pairwin.admissible_table()
    print(f"  admissible pair windows: {int(adm.sum())} in {len(pairwin.classes(adm))} classes")
    for n in allowed.NAMES:
        t = allowed.allowed_table(n)
        print(f"  allowed set {n}: {int(t.sum())} windows, {len(pairwin.classes(t))} classes")
    for tool in ("fam_core_fast", "fam_tight", "vper_tight", "vper_sym"):
        try:
            print(f"  {tool}: {ctools.find_tool(tool)}")
        except FileNotFoundError:
            print(f"  {tool}: not built (make -C csrc)")
    try:
        from . import pdhg
        print(f"  pdhg devices: {pdhg.pick_devices()}")
    except ImportError:
        print("  pdhg devices: torch not installed")


def _cmd_thin_lp(args):
    from . import units

    params = {"width": args.width, "heights": args.heights, "sector": args.sector,
              "extra_classes": args.extra, "restrict_classes": args.classes, "max_glue": args.max_glue,
              "rot": not args.no_rot, "solver": args.solver, "tol": args.tol, "devices": args.devices,
              "exact": args.exact, "target": args.target, "save_certificate": args.save_certificate,
              "report_allowed": args.report_allowed, "threads": args.threads, "verbose": args.verbose}
    params = {k: v for k, v in params.items() if v is not None}
    heights = "-".join(map(str, args.heights))
    uid = args.id or f"thin-{args.sector.replace('+', '')}-{args.width}x{heights}-{args.solver}"
    res = units.run_unit({"id": uid, "kind": "thin-lp", "params": params, "why": args.why},
                         args.out or Path("runs") / uid)
    print(units.summarize(res))
    return 0 if res["ok"] else 1


def _cmd_closure(args):
    from . import units

    rc = 0
    if args.families:
        fams = [[int(v) for v in f.split(",")] for f in args.families]
        uid = args.id or "closure-fam-" + "-".join(f"{a}_{b}" for a, b in fams)
        res = units.run_unit({"id": uid, "kind": "family-closure", "why": args.why,
                              "params": {"families": fams, "allowed": args.allowed, "threads": args.threads}},
                             args.out or Path("runs") / uid)
        print(units.summarize(res))
        rc |= 0 if res["ok"] else 1
    if args.periods:
        uid = args.id or "closure-vper-" + "-".join(map(str, args.periods))
        res = units.run_unit({"id": uid, "kind": "vperiod-closure", "why": args.why,
                              "params": {"periods": args.periods, "allowed": args.allowed, "threads": args.threads}},
                             args.out or Path("runs") / uid)
        print(units.summarize(res))
        rc |= 0 if res["ok"] else 1
    return rc


def _cmd_witness(args):
    from . import witnesses

    ok = True
    for name, rep in witnesses.check_all().items():
        ok &= rep["ok"]
        print(f"{name}: period-2 {rep['period2']}, density {rep['density']}, cells per period {rep['cells']}; "
              f"classes outside base {len(rep['outside']['base'])}, A1 {len(rep['outside']['A1'])}, "
              f"A2 {len(rep['outside']['A2'])}, A3 {len(rep['outside']['A3'])}")
        if args.verbose:
            for n, cl in rep["outside"].items():
                print(f"    outside {n}: {cl}")
    return 0 if ok else 1


def _cmd_unit(args):
    from . import units

    if args.action == "run":
        res = units.run_unit(args.path, args.out)
        print(units.summarize(res))
        return 0 if res["ok"] else 1
    if args.action == "ingest":
        res = units.ingest(args.path, args.results)
        print(f"ingested {res['unit']['id']}: {units.summarize(res)}")
        return 0
    if args.action == "list":
        index = Path(args.path or "results") / "index.jsonl"
        if not index.exists():
            print("no results yet")
            return 0
        for ln in index.read_text().splitlines():
            o = json.loads(ln)
            print(f"{o['id']:40s} {'ok ' if o['ok'] else 'FAIL'} {o.get('time_utc', '')[:10]}  {o['summary']}")
        return 0


def main(argv=None):
    ap = argparse.ArgumentParser(prog="gol-density", description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--version", action="version", version=__version__)
    sub = ap.add_subparsers(dest="cmd", required=True)

    sub.add_parser("info", help="versions, devices, tools").set_defaults(fn=_cmd_info)

    p = sub.add_parser("thin-lp", help="coupled thin LP for one sector")
    p.add_argument("heights", type=int, nargs="+", help="window heights k")
    p.add_argument("--width", type=int, default=3)
    p.add_argument("--sector", default="A3", help="base | A1 | A2 | A3 | full | <set>+g (default A3)")
    p.add_argument("--extra", help="extra classes allowed without limit (hex, comma separated)")
    p.add_argument("--classes", help="restrict to these classes (hex list or JSON file): a lower bound")
    p.add_argument("--max-glue", type=int, default=None, help="for <set>+g sectors: glue windows per word")
    p.add_argument("--no-rot", action="store_true", help="without the rotation coupling")
    p.add_argument("--solver", default="ipm", choices=["ipm", "pdlp", "simplex", "pdhg"])
    p.add_argument("--tol", type=float, default=None)
    p.add_argument("--devices", default=None, help="pdhg devices: auto | cpu | cuda | cuda:0,cuda:1")
    p.add_argument("--threads", type=int, default=None)
    p.add_argument("--exact", default="none", choices=["none", "vertex", "bf"])
    p.add_argument("--target", default=None, help="target bound for --exact bf (e.g. 1/2)")
    p.add_argument("--report-allowed", default=None, help="allowed set used to report glue classes")
    p.add_argument("--save-certificate", action="store_true")
    p.add_argument("--verbose", action="store_true")
    p.add_argument("--id", default=None)
    p.add_argument("--out", default=None)
    p.add_argument("--why", default=None)
    p.set_defaults(fn=_cmd_thin_lp)

    p = sub.add_parser("closure", help="closure test of an allowed set")
    p.add_argument("--allowed", default="A3")
    p.add_argument("--families", nargs="*", help="translation vectors a,b")
    p.add_argument("--periods", type=int, nargs="*", help="vertical periods")
    p.add_argument("--threads", type=int, default=4)
    p.add_argument("--id", default=None)
    p.add_argument("--out", default=None)
    p.add_argument("--why", default=None)
    p.set_defaults(fn=_cmd_closure)

    p = sub.add_parser("witness", help="check the stored witness oscillators")
    p.add_argument("--verbose", action="store_true")
    p.set_defaults(fn=_cmd_witness)

    p = sub.add_parser("unit", help="work units")
    p.add_argument("action", choices=["run", "ingest", "list"])
    p.add_argument("path", nargs="?")
    p.add_argument("--out", default=None)
    p.add_argument("--results", default="results")
    p.set_defaults(fn=_cmd_unit)

    args = ap.parse_args(argv)
    return args.fn(args) or 0


if __name__ == "__main__":
    sys.exit(main())
