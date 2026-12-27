# The first exact certificate with a third generation: 53 660 windows of all periods (2026-12-27)

**Every oscillator, of any period, all of whose windows (3 x 3 block of x, the same block of F(x)) lie in `sector.npy` has density <= 1/2.** Checked twice in integers. Not a Lean theorem.

The set: **all 49 673 windows that are not of period 2**, and 3 987 of the 44 919 windows of period 2 (those of the earlier sector `near90` whose exchange of generations is in it too).
Nothing follows for oscillators that show another of the 40 932 windows of period 2, so this is not the conjecture.

Method (`docs/marked_strips.md`): cells are marked where F(F(x)) differs from x. Where no mark is near, a run uses a period-2 table (`sea_table.npz`, 121 788 states); it leaves the table two letters
before a defect and remembers three letters there. 2 494 841 vertices and 30 941 375 rows up to the flip. The earlier programme with two generations needed 528.6 M rows for 13 881 windows.

- `large/cert.npz` (not in git; checksums in `SHA256SUMS`): phi, f, Theta over 2^26, eta = 0. `large/part.npz`: the solver's table, the part of the whole one that this set reaches.
- `solve.log`: the floating-point solve (eta -1.0e-5, dual 1e-7, KKT 1.0e-5).
- `exact.log`: `search/marked_exact.py`; 1 897 649 nearly tight rows, 59 328 iterations in 64 bits, 44 059 tight rows of rank 24 450, solved exactly; every row checked by `csrc/marked_bf.c`. 7 minutes on a V100.
  Its line on blocks "that have an image that no row reads" counted wrongly (it did not know that a row of the folded graph stands for its flip too); the right number is 557 459. Corrected in the
  program afterwards; the certificate is not affected, and `check.log` tests the sums again.
- `check.log`: the independent checker, which makes its own graph from the table and the windows, without folding: 10 081 662 vertices, 98 204 213 steps, holds after 55 sweeps from zero. To repeat it:

      python3 -c "import sys; sys.path.insert(0, 'search'); import numpy as np, marked_sea as MS, marked_graph as MG; T = MS.drop_table(np.load('results/strip-marked-nd90-exact/sea_table.npz')['tab']); T.pop('flip', 0); MG.save(T, 'full.npz')"
      LOG2CAP=25 python3 search/marked_check.py results/strip-marked-nd90-exact/large/cert.npz full.npz results/strip-marked-nd90-exact/sector.npy work results/strip-marked-nd90-exact/large/part.npz

- `check_pruned.log`: the same check after the checker learnt to leave out steps that no oscillator can make (its own pruning, 4 094 626 vertices, 38 448 938 steps): holds.

What the set contains in the way of real oscillators with a longer period has not been studied. After removing every block of which some image is on no strip, 1 630 135 blocks remain, 1 626 972 with a mark.
