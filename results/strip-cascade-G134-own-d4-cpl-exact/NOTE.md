Unit 168 (strip-cascade-G134-own-d4-cpl-exact), cancelled 2026-12-15 after ~9 h (slurm 28333576).

G's coupled cascade on G's own 134 classes at depth 4: 449 603 975 cycle edges; LEAN_FOLD + SYM: 130 556 002
folded rows, 25 815 619 free columns, 7.2e8 nonzeros. eps3 phase 1 had a feasible profile (KKT 8.1 / 6.7 / 8.5 /
2.7 / 13 / 30, min slack -1.4e-2 -> -1.5e-3). Every phase-2 round stopped at its 500 000-iteration limit with
KKT 2.3e-5 ... 1.9e-8 (tol2 1e-9), T^ = 1 550 053 rows, band 0, min slack ~ -1e-15: clean points the driver
discarded because only a converged phase 2 was tested on all rows, so it looped. Fixed in search/strip_eps3.py
(commit 0586161: a band-0 point at the iteration limit is tested on every row). Not resubmitted: G lies inside
the 165, whose sector theorem is proved; 168 mattered only as a step to unit 170, which is on hold (item 12).
