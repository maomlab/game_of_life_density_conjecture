# Marked strips: every period with a third generation

Written 2026-12-27. The formulation behind unit `295` (ROADMAP 3a, P.1 to P.5): what a certificate is, why it is sound, what is tested, what is not
proved in Lean yet.

## Notation

x is a generation of an oscillator, y = F(x), z = F(y). χ = x + y − 1 per cell. The **mark** of a cell is m = 1 if z ≠ x there. A **block** at a cell is
the 3 × 3 block around it. A **strip** is three consecutive rows r − 1, r, r + 1 read by columns; its **top pair** is (r − 1, r), its **bottom pair**
(r, r + 1), read upside down (outer row first). A **letter** of a pair at column j is the values of x and y on its two cells in column j and
their marks in column j − 1: 16 · 4 = 64 letters. (Marks come one column late because the mark of the middle cell of column j needs column j + 1.)

## The run of a row pair

A deterministic table with states of four kinds (`search/marked_sea.py`, `drop_table`), built over a period-2 table P:

| kind | state | reads |
|---|---|---|
| near a defect | D(w, m): last three letters w, marks m ≠ 0 read with the last two | every letter |
| between | E(w): m = 0 | nothing: steps to A(w) if the next letter has a mark, otherwise into the sea at P's state after w |
| sea | S(s, v): state s of P, last three letters v | letters without marks; steps to B(v) when the letter after the next has a mark |
| before a defect | B(v), then A(v) | B one letter without a mark, A one letter with a mark |

If P rejects a letter in the sea, the run goes to E of the last three letters. If P rejects the word w itself, D(w, 0) stays and reads every letter.
The run is a function of the bi-infinite word of the row pair (with a look-ahead of two letters). Both strips that contain the pair see the same word,
so they see the same run. A step that reads nothing is a **silent step**.

## The programme

Vertices: (a, b, k, q), a and b the last two columns of the strip, k and q the states of its pairs. Unknowns:

- h on vertices;
- φ(state, letter) and φ(state, silent step), **odd** under turning the pair upside down;
- f on blocks (x, y, z), sum 0 over the eight images of every block;
- Θ on blocks (x, y).

Rows, with a′ the column before a (known to the states):

- a step that reads column c:
  h(b, c, k′, q′) − h(a, b, k, q) + φ(k, top letter) + φ(q, bottom letter) + f(block of a) + Θ((x, y) at a) − Θ((y, z) at a) + χ(b) − η ≤ 0;
- a silent step of the top pair: h(a, b, k′, q) − h(a, b, k, q) + φ(k, step) ≤ 0, and the same for the bottom pair.

A step is left out only if (x, y) on (a, b, c) or (y, z) on (a′, a, b) is not a possible window, or a table rejects.

**Soundness.** Take an oscillator, all its generations, all eight images, a large box. Sum the rows that its strips read. h telescopes along strips. φ
cancels between the strip in which a pair is the top pair and the one in which it is the bottom pair (odd). f cancels over the eight images. Θ cancels
over the generations, since the (y, z) of one is the (x, y) of the next. What is left is Σ χ ≤ η · cells + boundary. So the density is at most 1/2 + η/2.

Lean: `GolDensity/StripMarked.lean` has the cancellation of f and Θ for *any* observables, and the density bound from strip potentials
(`density_of_marked_strips`), or from one inequality a step (`density_of_steps`). `GolDensity/StripSilent.lean` has the step from a table with silent steps,
a rule when to take them, and potentials on pairs of states to the density (`density_of_silent_table`). `GolDensity/StripMarkedCert.lean` has the same
with hypotheses about finitely many states, letters and windows (`density_of_marked_certificate`): what `search/marked_check.py` checks, point by point,
except pruning. `density_of_folded_certificate` (`StripMarkedFold.lean`) needs one of every two pairs of states. `density_of_numbered`
(`StripMarkedNum.lean`, `StripMarkedCheck.lean`) has numbered states and vertices and Boolean tests. `density_of_pack` (`StripMarkedFast.lean`,
`StripMarkedPack.lean`) has the data as records in big natural numbers and tests made for the kernel; `search/marked_lean_export.py` writes them.

**Pruned certificates in Lean.** A block that pruning takes out needs no theory: give the image that no infinite path reads f = +7L and the other seven −L. The
rows of the first image lie on no cycle, so the potential h absorbs +7L once; every row of the others is satisfied for large L. Later rounds of
pruning take smaller L. The certificate then holds on the full graph. Not tried yet.

## The sea starts closed

A period-2 certificate of the table P with value 0 gives a certificate of the sea. Averaged over the exchange of the generations, its window term is
the same for (x, y) and (y, x). Its sum over the sixteen images is 0, so its sum over the eight images is 0 as well. The window term is booked on
(a, b, c) there and on (a′, a, b) here, so h changes by f(a′, a, b) (`from_period_two` in `search/marked_lp.py`).

## What is tested

`tests/test_marked_strips.py`: six oscillators on tori with cells of a longer period (one is a glider), all generations, all eight images, arbitrary
values of all unknowns. Every step is a row of the graph, and the rows sum to Σ (χ − η). Tables: plain words of 3 and 4 letters, a sea without and
with silent steps, without and with the tie on 3 × w blocks. This tests the graph, the kernel and the columns together. It does not replace an
exact check of a certificate: that needs P.5.

## Sizes

All 94 592 windows, P = the closed period-2 table (1 372 236 states): 210 877 683 vertices and 4 574 008 301 rows, up to the vertical flip.

## A working set of rows

`search/marked_work.py`. At a solution few rows are nearly tight: of 404.8 M rows (probe set 1) 5.1 % have slack below 0.01, and 962 852 have a
positive multiplier. The rows stay in main memory (5 bytes each) and pass through the card in pieces; a look at all 4.47·10⁹ rows takes about 3 seconds.
The LP is solved on a part of them. One round:

1. **Settle.** h of the vertices outside the last working set is lowered a little and raised again to what their rows ask for.
2. **Look.** The largest violation on all rows, and the rows with slack < θ.
3. **Trim.** Only rows between vertices with a row in and a row out stay. The multipliers are a circulation, so other rows carry none.
4. **Solve** on these, from the last point and multipliers, with every φ, u and Θ held within `move` of the last point.

The bound in step 4 is needed: rows left out read the same unknowns. Without it the largest violation on all rows went 0.0008, 2.4, 21 in three rounds.

What is certain about such a round: the value is a value of a part of the rows, so without the bounds it would be a lower bound for the whole LP; with
them it is neither bound. A point counts only through step 2 on all rows, and as a proof only through the exact stage and the independent checker.

**The value of a point** is the least η for which some h makes every row hold, found by value iteration on all rows (`relax`). `search/marked_stages.py` takes a step only
if the value falls; else the box shrinks and the nearly tight rows of the point that failed stay in the set. The η of the small programme can be far below the value (0.0027
against 0.042 at one point).

**Stages.** Solutions of different parts of the windows cannot be averaged: phi, f and Theta are not unique, and the mean of the five probe solutions
gains 0.84 a step on some cycles. So the set of windows grows from set 1, about 2 700 windows at a time. Each stage prunes its own rows on the card (blocks of which
an image is on no endless path go; without this some cycles gain although no oscillator runs along them). Unknowns that no earlier row read are free, and all rows that read
one of them, or touch a new vertex, are in the working set.

