# A larger sector of all periods whose value is 0 (2026-12-27)

13 881 of the 94 592 windows (block of x, block of F(x)): `sector.npy` (window codes), the windows that carry 99 % of the mass of the dual of an earlier all-period round. 9 179 of them are
windows of period 2 (of 44 919), 4 702 are not. **Every oscillator, of any period, that shows only these windows has density <= 1/2.** Nothing follows for the other windows.

- `table.npz`: the automaton (1 825 875 states), round 7 of the loop `gl-time/m99w6`; every state knows the last five letters; coupling in time on 3 x 6 blocks.
- `large/x.bound.npz` (48 MB, not in git; checksum in `SHA256SUMS`): the certificate, eta = 0, denominator 2^26, from `search/strip_fast_exact.py` with `ALL_PERIODS=1 TIME_WIDTH=6`
  (`exact.log`: 377 340 tight rows, 61 minutes on a V100; all 528 622 627 edge orbits checked in integers by the program that made it).
- `solve.log`: the floating-point solve before it (eta -3e-9, dual 1e-9, KKT 4e-7).
- `check.log`: the independent checker, which builds its own graph:

      ALL_PERIODS=1 TIME_WIDTH=6 SECTOR=sector.npy SKEL_TABLE=table.npz H0=x.h H0_KEYS=edges_r7.key python3 search/strip_bf_implicit.py - large/x.bound.npz 3000

  It starts from the certificate's own potentials (a hint only: every step edge has to hold at the end). 91 609 064 vertices, 1 078 756 299 step edges, CERTIFIED after 10 sweeps (19 minutes).

A test of the method, not in Lean. The smaller sector is in `results/strip-time-sector-near90-exact` (9 066 windows, 3 x 5 blocks).
