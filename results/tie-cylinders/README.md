# One tie in time for every configuration of vertical period 3, 4, 5 and 6 (2026-12-30, ROADMAP H.7)

**Every configuration x of Life with x(r + n, c) = x(r, c) for all cells, n = 3, 4, 5 or 6, oscillator or not, periodic along the strip or not, has long-time average density at most 1/2.**
Checked in whole numbers, n = 3, 4, 5 by two programs that share no code, n = 6 by one of them (`csrc/tie_cyl_check.c`); not in Lean. By symmetry the same holds for horizontal periods.

**What of this is new.** For oscillators, periods 1 to 4 were already proved in Lean, for every time period (`oscillator_density_le_half_of_period_v1`–`v4`, `h1`–`h4`, `GolDensity/Cylinder.lean`, October 2026, other certificates), and periods 5, 6, 7 for time period 2. New here: periods 5 and 6 for
oscillators of every time period, periods 3 to 6 for configurations that are not oscillators, and that one tie does it for all four. The tie was made with n = 3, 4, 5 only; n = 6 was tested afterwards and needed no change.

Why: `tie345.npz` holds one function T of the 3 × 3 blocks of (x, F(x)), 2¹⁸ whole numbers over 2²⁰, unchanged by the eight symmetries and by the exchange of its two arguments. For n = 3, 4, 5, 6 the mean of
e = x + F(x) − 1 + T(x, F(x)) − T(F(x), F(F(x))) is at most 0 on every configuration of vertical period n. Summed over the generations the terms T cancel, so 2 · density − 1 ≤ O(1/time).
That e is never above 0 on the mean is a question about longest paths over the columns of x, any number of them: potentials V on the states with V(target) ≥ V(source) + e for every step answer it.

| n | states of the check, up to symmetry | steps | largest potential | log |
|---|---|---|---|---|
| 3 | 1 926 | 15 408 | 4.83 | `check3.log` |
| 4 | 215 150 | 3 442 400 | 6.78 | `check4.log` |
| 5 | 7 428 884 | 237 724 288 | 8.22 | `check5.log` |
| 6 | 219 791 710 | 14 066 669 440 | 9.90 | `check6.log` (29 minutes, 5 threads) |

- Found by `search/tie_cyl.py` with `csrc/tie_cyl.cu` on a V100 (states: six columns of x, 2³⁰ for n = 5; `search.log`), 37 seconds. The tie is that of a strip programme (`results/tie-families`, full family), made symmetric; one pattern of period 5 along the
  strip asked for a correction. Before it was made symmetric the tie held for n = 3, 4, 5 up to 10⁻⁵ as it was (`search_full.log`).
- Checked by `csrc/tie_cyl_check.c` on other states (x on three columns, y on two, z on one): `bin/tie_cyl_check T n LOG2CAP`, T = the array of `tie345.npz` as int32. A tie of zeros is not accepted (control).
- Two bugs of the search on the way, both with a test now (`tests/test_tie_cyl.py`). A wrong tie passed for period 5: its potentials had run to the end of the 32-bit range (now capped, and capped states count as rising). From period 6 on the kernel read arrays that other threads had overwritten
  (64 threads and more; up to period 5 there are at most 32, and the C program has no such code and confirms every line of the table).

## The function of one 3 × 3 block: 102 numbers

`block345.npz`: T depends on the block of x alone, so e = x + F(x) − 1 + T(x) − T(F(x)) is an inequality about **one step**, without a third generation. After 133 corrections (14 848 patterns, `search_block.log`) a choice **holds for vertical periods 3, 4 and 5, any length**: up to 10⁻⁵ for all three
(density ≤ 1/2 + 5·10⁻⁶), exactly for 3 and 4 (both programs). **It fails at period 6**: a pattern of 6 × 10 cells has mean 0.019. That choice is superseded by the next one.

`block34567.npz`: after 121 more patterns (`search_block7.log`, 14 969 in all, the 102 numbers moved by at most 0.105) another choice **holds for vertical periods 3, 4, 5, 6 and 7 at once, any length**, up to 10⁻⁵ (density ≤ 1/2 + 5·10⁻⁶), and exactly for 3 and 4.
Confirmed by both programs for every one of the five periods. The C program for this tie:

| n | states up to symmetry | steps | largest potential | log |
|---|---|---|---|---|
| 6 | 13 141 633 | 841 064 512 | 8.16 | `check6_block.log` (108 s) |
| 7 | 287 578 042 | 36 809 989 376 | 9.42 | `check7_block.log` (97 minutes, 4 threads) |

Not a statement about all configurations: that would need one choice for every n.

What it means for the conjecture: the marked programme can reach 0 only if such a T(x, F(x)) exists for all n at once. This is the first complete test of that beyond small tori; annealing and enumeration are far weaker (the function of one block had survived 13 400 patterns, every torus up to 28 cells and
12 quiet rounds of annealing, and then needed 133 corrections at n = 4 and 5).
