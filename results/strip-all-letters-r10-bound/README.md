# All windows: density <= 0.500119992 (exact, checked independently)

2026-12-26. Every period-2 configuration has phase-averaged density at most 1/2 + eta/2 with **eta = 16105/2^26 = 0.000239983**. Not in Lean (there: 0.501071453).

- Table: round 10 of the all-window letter loop (`gl-all5`): 1 736 779 states with five letters of memory, over D_4 x the loop's forbidden words. 47 672 077 vertex orbits, 692 204 195 edge orbits.
- Point: the unconverged solve (primal 0.000010, dual 0.000037), phi and the window term rounded to multiples of 2^-26.
- `bound.log`: every edge orbit checked in integers by `csrc/orbit_bf.c` (`search/strip_implicit_cert.py`, 9 sweeps).
- `check.log`: the independent checker (`search/strip_bf_implicit.py`): 193 433 401 vertices and 2 848 570 703 step edges, built by itself; fixed point after 12 sweeps, started from the certificate's potentials (only a hint).

The files are too large for git: `$RUNS/keep/all5r10/` (`SHA256SUMS`). To check again:

    SKEL_TABLE=split10.npz TABLE_FORBID=4 TABLE_WORDS=results/strip-all-letters-r10-bound/words.npz H0=r10.exact.npz H0_KEYS=edges_r10.key OMP_NUM_THREADS=4 \
      hpc/tools/run.sh python3 search/strip_bf_implicit.py - r10.bound.npz 300
