# 379 window classes: density at most 1/2, exact (2026-12-26)

G⁺ (135 classes) with 216 outside classes, united with the 165-class sector (`cert_classes.json` = `hpc/units/data/X216_union_165.json`).

- `split8.npz`: the automaton (1 193 761 states; round 8 of the letters loop started at X's table; `loop_log.txt`), `words_split.npz`: the 128 forbidden words behind it.
- `exact8_fast.bound.npz`: the exact certificate, η = 0 over D = 2²⁶ (`hpc/tools/exact_fast.sh`; `exact_fast_log.txt`).
- `check_log.txt`: the independent checker, CERTIFIED (36 542 083 vertices, 274 571 444 step edges, 98 sweeps). To repeat (about 50 minutes with 3 threads, 9 GB):

      SKEL_TABLE=results/strip-X216-union-165-exact/split8.npz TABLE_FORBID=4 TABLE_WORDS=results/strip-X216-union-165-exact/words_split.npz \
        hpc/tools/run.sh python3 search/strip_bf_implicit.py - results/strip-X216-union-165-exact/exact8_fast.bound.npz 3000

Not in Lean.
