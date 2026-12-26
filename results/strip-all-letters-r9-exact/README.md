# All windows at eta = 0: density <= 1/2 for period 2, an exact certificate

2026-12-26. **Exact certificate, written and checked in integers by `search/strip_fast_exact.py`: eta = 0 on all 44 919 admissible pair windows (3 103 classes).** By the soundness argument of the
coupled strip certificates this gives phase-averaged density <= 1/2 for every configuration of period 2.

Status of the statement, exactly:

- integer check by the program that made the certificate: every one of the 557 951 896 edge orbits (36 290 468 vertex orbits), 48 sweeps, 7 s;
- **independent checker** (`search/strip_bf_implicit.py`, `check.log`): CERTIFIED. It built its own graph, 146 338 114 vertices and 2 287 643 691 step edges, showed again that each of the 7 694 forbidden words
  has no continuation and that the table rejects nothing else, and reached a fixed point after 13 sweeps (770 s), started from the certificate's potentials (only a hint);
- **not a Lean theorem.** The best bound for period 2 in Lean is 0.501071453 (`StripRegular.period2_density_Bnd5`). The target theorem `oscillator_density` (all periods) is not proved.

How it was found: round 9 of the all-window letter loop with merging (`gl-allM`): 1 372 236 states, five letters of memory, over D_4 x 7 694 forbidden words. LP value in floating point
-5e-10 / -3.7e-8 at KKT 1e-7 (`solve.log`). Exact stage (`exact.log`): centre LP on the 16 767 395 rows with slack < 0.01, 103 488 iterations (46 min), 303 414 tight rows, none between tight
and slack, all others with full slack 1e-5; the tight system (303 414 equations, 150 369 unknowns, rank 132 621) solved exactly over 2^26 in 40 s.

Files too large for git: `$RUNS/keep/allM9/` (`SHA256SUMS`). To check again:

    SKEL_TABLE=split9.npz TABLE_FORBID=4 TABLE_WORDS=results/strip-all-letters-r9-exact/words.npz H0=exact.h H0_KEYS=edges_r9.key OMP_NUM_THREADS=5 \
      hpc/tools/run.sh python3 search/strip_bf_implicit.py - exact.bound.npz 3000
