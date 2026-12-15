Unit 163 (strip-cascade-S69-all-d4-cpl-exact), cancelled 2026-12-15 after ~4.2 h (slurm 28331312).

The 69's coupled cascade on all 3 103 admissible classes at depth 4: 706 467 737 cycle edges, LEAN_FOLD + SYM
176 663 117 folded rows, 8 365 816 columns, 8 409 coupling unknowns. eps3 phase 1 diverged (KKT 2.06e2 at 8 192
iterations -> 9.60e5 at 49 152; minimum slack stuck near -0.12; every phase-2 round's dual blew up to 1e22-1e30):
no eta = 0 point. Consistent with unit 162 (all windows at depth 3, coupled: eta ~ 0.01709 against 0.00330 on the
69's own windows). Not ingested by `unit ingest` (no MANIFEST: the run did not finish); this directory keeps the log.

sacct (2026-12-15): MaxRSS 81 364 988 KiB (81.4 GB) over 4:54:26 for 750 859 241 product edges (706 467 737 on
cycles; 176 663 117 folded rows, 986 975 291 nonzeros): ~110 bytes a product edge for the lean folded eps3
pipeline (unit 112's plain pipeline: 728 GB for 1.51e9 edges, ~480 bytes an edge).
