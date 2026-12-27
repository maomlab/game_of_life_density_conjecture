# A sector of all periods whose value is 0 (2026-12-26)

9 066 of the 94 592 windows (block of x, block of F(x)): `sector.npy` (window codes), 69 core classes and the windows that carry 90 % of the neighbourhoods of the places with F(F(x)) != x in the dual of
round 9 of the all-period loop `allT`. **Every oscillator, of any period, that shows only these windows has density <= 1/2.** Nothing follows for the other windows.

- `table.npz`: the automaton (183 145 states), round 5 of `gl-time/n90w5b`; coupling in time on 3 x 5 blocks.
- `x.bound.npz`: the certificate (eta = 0, D = 2^26), from `search/strip_fast_exact.py` with `ALL_PERIODS=1 TIME_WIDTH=5` (`exact.log`: 23 436 tight rows, 156 s; all 20 086 887 edge orbits in integers).
- `check.log`: the independent checker, `ALL_PERIODS=1 SECTOR=sector.npy SKEL_TABLE=table.npz python3 search/strip_bf_implicit.py - x.bound.npz 3000`: 4 742 216 vertices, 41 868 713 step edges, CERTIFIED after 100 sweeps.

A test of the method, not in Lean.
