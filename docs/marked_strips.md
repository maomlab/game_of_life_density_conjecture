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

**Ties on four columns (2026-12-29, `TIME_WIDTH=-5`).** A row that reads c after a′, a, b shows (x, y) on all four columns and z on a′, a, b (the marks at b are read with c). So two more ties cost
columns, but no rows:

- Ψ(x on a′, a, b, c; y on a′, a, b) − Ψ(y on a′, a, b, c; z on a′, a, b). It cancels over the generations as Θ does. 1 056 768 columns (one for a number and its flip).
- M(x, y on a′, a, b, c), **odd** under the mirror image (left and right). It cancels between a strip and its mirror image, which is a strip of one of the eight images. 663 630 columns.

Θ and f see blocks of three columns only; the older tie on four columns (`TIME_WIDTH=4`: ψ(x on a′, a, b, c) − ψ(y on a′, a, b, c)) is contained in Ψ. Ψ is a larger class of ties, so it also lowers what
unlimited memory would give (below); M does not, since a measure can be averaged over the images. It makes up for memory that reads only to the right.

`search/marked_lp.py` (`FourTies`) has the numbering; −4 is Ψ alone, −6 is M alone. The integers go into the certificate as `psi`, `mir` with their places by cells, and `search/marked_check.py` tests that M is odd. Tests:
`test_everything_telescopes` (the rows that real oscillators read sum to χ − η for random unknowns), `test_independent_check_has_the_same_threshold` (random ties; a function that is not odd is refused). Lean: `density_of_four_column_ties`
(`GolDensity/StripTies.lean`), the density from one inequality a step with f, Θ, Ψ and M. The mirror image of a window of four columns lies around the cell *beside* the image, so half of M is counted at each of two
neighbouring cells, which cancels exactly, and the difference goes into the potential of the strip. The finite tests of a certificate (`StripMarkedCert.lean` and what builds on it) do not know the ties yet.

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


## A smaller sea and memory where it pays

Added 2026-12-28 (ROADMAP P.6). The 4.57·10⁹ rows come from the closed period-2 table. Any period-2 table can be the sea: soundness does not ask that its period-2 value is 0. So the
loop `search/marked_loop.py` starts from a small sea with all windows and changes the table where the solution asks for it. One round:

1. **Merge** (`search/marked_coarsen.py`). Two states with the same steps, the same last letters and the same kind may be made one, whatever they were. The multipliers of
   merged rows are added; they stay balanced and stay on the same windows. The cost is estimated as mass times the distance of φ from its mean over the family, and a family is merged if that is
   less than `MERGE` times what the freed rows are worth. A family is left alone if a φ would move by more than `MOST` (states without mass can have any φ, and the carried point would be bad).
2. **Split** (`search/marked_split.py`). The word of a row pair has the same law in the strip where the pair is on top and in the one where it is below. φ enforces that for a state and
   the next letter. Where the multipliers break it one step further back (`csrc/marked_defect.c`, silent steps included), the state is split in two, its flip alike, until the rows have grown by `GROW`.
3. **Prune** (`csrc/marked_prune.c`): blocks of which some image is on no endless path go.
4. **Lift and solve** (`search/marked_lp.py`, `WARM=`): the last point goes to the new table, multipliers included.

A merged or split table is a deterministic table like any other, so every round gives a sound programme, and its value on all rows is a bound. No round is a proof before the exact stage.

**The value of a programme and of its point.** The solver stops with rows violated by about 10⁻³. The value of the point on all rows is therefore above the programme's (0.00765 against 0.00675 at
round 4).

**A fixed η for a bound.** A bound needs a point that satisfies every row, not the least η. So the last solve holds η a little above the value and has no objective (`FIX_ETA`, in `marked_lp.py` and
`marked_rowgen.py`). It starts from the solved point without its multipliers and takes minutes where the minimum took hours. The value on all rows, by value iteration, is what goes to the integers.

**Denominators.** At value 0 the tight equations are solved in integers. They may ask for an odd factor in the denominator (3 for `nd90`); `csrc/tight_solve.cpp` finds it. D is any positive integer
for the checker and for Lean.

**On a larger card**: `search/marked_grow.py` takes a seed file (table and point), runs the rounds with a budget of hours over a chain of jobs, then the last solve, the integers and the independent check.

## All rows in main memory, the nearly tight ones on the card

Added 2026-12-28 (ROADMAP P.7), `search/marked_rowgen.py`. A row costs 5 bytes in main memory and 14 on the card. Few rows carry a multiplier (about 1 %), so the card gets only a working set:

1. h outside the last working set is set back a little and raised by value iteration on all rows (`Full.settle`). After that a row can stay violated only near a cycle.
2. Rows with slack below θ are kept if they lie between vertices that have such a row in and one out. This trimming is done in passes over all rows (`Full.near_core`), because before it
   there are too many of them for the host. θ goes down only if trimming comes to rest above the limit.
3. The programme is solved on these rows for some thousand iterations. Rows that were in stay in (`Full.also`).
4. All rows are looked at again: "largest violation" there is the number to watch, not the η of the working set.

The dual value is one of the whole programme (rows left out have multiplier 0). The primal η is a bound only after a look at all rows.

**A bad start needs bounded moves.** φ, u and Θ are read by rows that are not on the card. From a start with violations of 2 the free solve ran away (2, 579, 3 300 from look to look). With `MOVES` they stay
within 0.02, 0.05, 0.1 of the last point in the first stretches and are free afterwards.

**Which rows, when much is violated.** A violated cycle that gains g a step lifts h by g a sweep, on it and on everything that leads to it. So (1) h settles on all vertices, not only outside the working set
(`BOTH`); otherwise the rows between the two are violated by g times the number of sweeps. (2) The slack of a row is counted from the worst row of its vertex. (3) The limit is θ + g, because a cycle that gains less
than g is violated too, and its rows lie up to g behind. (4) Rows with multipliers and rows that were in stay in. On a set of 7.7 M rows this brought the largest gain down from look to look: 0.74, 0.48, 0.34, 0.09, 0.

**A start over a table that does not refine the old one** (`search/marked_represent.py`). The closed table is not a splitting of the loop's table, so no state has a parent. Both tables run over the same random
words, drawn from the multipliers; every state of the new table gets the state of the old one that it is most often seen with, then those of its neighbours, then one with the same last letters. φ, h and the
multipliers are carried over this map. It is only a start: nothing is claimed about it.

## What unlimited memory would give

Let the memory of the row pairs grow without bound, for a fixed tie Θ. A solution of the dual programme is then a stationary measure on strips of three rows of (x, y, z) in which the upper and the lower row pair have
the same law as whole lines. Stacking such strips, each drawn given the row pair it shares with the one before, gives a translation invariant measure on the plane. In every strip the middle row of y is F(x) and the
middle row of z is F(y), so in the plane y = F(x) and z = F(y) everywhere. The coupling over the eight images costs nothing (average the measure over them). Hence the value is

    η(Θ) = sup over all configurations x of the mean over the cells of  x + F(x) − 1 + Θ(x, F(x)) − Θ(F(x), F(F(x)))

and the best the programme can do is the minimum over Θ (with Ψ: over Θ and Ψ, a larger class). (This is an argument, not a proof in Lean.) Two things follow.

- **The question with unlimited memory is about one generation.** x is any configuration, not an oscillator; y and z are functions of it. The programme can reach 0 if and only if some Θ on 3 × 3 windows makes that mean
  at most 0 for every x. A real pattern with a positive mean for *every* Θ would show that no table of this kind can work.
- **It can be tested on real patterns**, without any strip: `csrc/tie_anneal.c` flips single cells on a torus and maximizes the mean. No pattern may beat the value of a certificate with the same Θ (a test of both programs).

