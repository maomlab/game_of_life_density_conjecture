#!/usr/bin/env python3
"""Rebuild cost of editing a Lean module: how many generated certificate-check modules depend on it.

    python3 scripts/lean_upstream.py                 # table for every hand-written module
    python3 scripts/lean_upstream.py GolDensity/BnB.lean GolDensity/Rigidity.lean   # just these

Lake rebuilds every module downstream of an edited file, even after a comment change.  The
generated modules (GolDensity/Certs, ThinCoupled/Proto6, ThinCoupled/P6) hold the kernel checks:
about 84 CPU-hours in total.  A module with a nonzero count must not be touched casually.
"""
import collections
import glob
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
GENERATED = ("GolDensity.Certs.", "GolDensity.ThinCoupled.Proto6.", "GolDensity.ThinCoupled.P6.",
             "GolDensity.ThinCoupled.Proto8.")


def main():
    mods = {}
    for f in glob.glob(str(ROOT / "GolDensity" / "**" / "*.lean"), recursive=True):
        name = str(Path(f).relative_to(ROOT))[:-5].replace("/", ".")
        mods[name] = re.findall(r"^import (GolDensity\.[\w.]+)", Path(f).read_text(), re.M)
    rev = collections.defaultdict(set)
    for m, imps in mods.items():
        for i in imps:
            rev[i].add(m)

    def downstream(m):
        seen, stack = set(), [m]
        while stack:
            for d in rev.get(stack.pop(), ()):
                if d not in seen:
                    seen.add(d)
                    stack.append(d)
        return seen

    want = [a[:-5].replace("/", ".") if a.endswith(".lean") else a for a in sys.argv[1:]]
    names = want or sorted(m for m in mods if not m.startswith(GENERATED))
    rows = []
    for m in names:
        if m not in mods:
            print(f"{m}: not a module of this library")
            continue
        ds = downstream(m)
        rows.append((sum(d.startswith(GENERATED) for d in ds), len(ds), m))
    rows.sort(reverse=True)
    print(f"{'check modules downstream':>26}  {'all downstream':>14}  module")
    for n, total, m in rows:
        print(f"{n:>26}  {total:>14}  {m}")
    print(f"\n{len(mods)} modules, {sum(m.startswith(GENERATED) for m in mods)} generated")


if __name__ == "__main__":
    main()
