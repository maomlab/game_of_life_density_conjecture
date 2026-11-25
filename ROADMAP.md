# Roadmap

Written 2026-11-14. This replaces the roadmap and log of 2026-10-30 to 2026-11-09, which is kept
unchanged in [`docs/archive/`](docs/archive/ROADMAP_2026-10-30_to_2026-11-09.md). Dated entries
from now on go to [`docs/RESEARCH_LOG.md`](docs/RESEARCH_LOG.md); this file states the current
strategy and is rewritten when the strategy changes.

**How to read it.** Sections 1–2 say what is known. Section 3 explains the period-2 problem as we
now understand it, including a correction found on 2026-11-14. Section 4 is the strategy, with the
decisions a human can steer. Section 5 lists what the cluster is asked. Sections 6–7 are the idea
lists (open, and tried-and-closed). Section 8 is the state of the software. A glossary is at the
end.

## 1. The problem

**Conjecture (Elkies 1998).** Every oscillator of Conway's Game of Life has average density at
most 1/2 (the density is averaged over a large box and over the period).

- Still lifes (period 1): proved by Elkies.
- Period 3: proved here, in Lean.
- All periods: density ≤ 0.5089, proved here in Lean. The previous record was 1176/2087 ≈ 0.5634.
- **Period 2 is the open core.** Every certificate we can compute for the general problem is
  limited by its period-2 value, and odd periods imitate period 2 on small windows.

**Period 2 in one line.** Write the two generations as a pair (A, B) with F(A) = B, F(B) = A. A
cell is a *stator* S (live in both), *dead* D (dead in both) or a *rotor* (live in one). Then

    density − 1/2 = (#S − #D) / (2 · #cells),

so the period-2 conjecture says: **stators are never more frequent than always-dead cells.** Rotors
are neutral.

## 2. What is established

Everything marked **Lean** is checked by the Lean 4 kernel with the standard axioms only
(`lake env lean scripts/print_axioms.lean`). The full list with file names is in `README.md`.

**Lean theorems.**

| statement | scope |
|---|---|
| density ≤ 1/2 | still lifes; **period 3**; every oscillator invariant under a translation of length ≤ √17; period 2 with a period vector (±5, ±1), (0, ≤ 7), (≤ 7, 0); oscillators that reappear translated after ≤ 2 generations (except pure period 2) |
| density ≤ 0.5089 | every oscillator |
| density ≤ 0.50825 | every period-2 oscillator |
| density ≤ 1/2 + activity/20; period 3: density + activity/400 ≤ 1/2 | stability forms; no such bound holds for period 2 |
| single phase of a period-2 oscillator ≤ 8/15, sharp; a phase of density 22/29 > 3/4 exists | Elkies' second and third questions, both answered |
| thin windows are exact: the period-2 LP values on 3×k windows converge to the true maximum | measure theory (Krylov–Bogolyubov) |
| a coupled thin certificate bounds the density of every configuration whose 3×3 windows lie in a rotation-closed set (`thinCoupled_sound`); first use: windows in A2 ⇒ density ≤ 0.506495 | the checker behind track A below |
| double stripes are rigid; complementary configurations are double stripes; laminated configurations (slabs of width ≤ 6) have density ≤ 1/2; glue costs density in five translation families | structure theorems |
| **the live cells of a still life inject into adjacent dead cells** (`stillLife_matching`; more generally whenever live cells have at most 3 live neighbours) | the matching conjecture H1 for still lifes; new 2026-11-14 |

**Exact computations** (integer or rational arithmetic on complete enumerations; not in Lean).

- No period-2 configuration of density > 1/2 with vertical period ≤ 9, in any translation family
  with |a| + |b| ≤ 11, with period vector 2·(3,1), or on any torus with ≤ 50 cells. No cycle of any
  period above 1/2 on tori with ≤ 32 cells.
- The window classes on density-1/2 cycles in all those cases (the *closure tests*, section 3).
- Coupled thin LP of the A2 sector: exactly 39/77 at 3×6; ≤ 50332051/100663296 ≈ 0.500004 at 3×11.
- Coupled thin LP of the A3 sector: exactly 137/272 at 3×7 and 351/697 at 3×8 (rational
  certificates verified on all 541 230 and 2 514 455 words).
- Coupled thin LP restricted to the 64 classes of the 3×9 optimum (all in A3) at 3×11: exactly
  1/2, rational certificate verified on all 2 124 639 words.
- The matching conjecture H1 (section 4, track B) holds in every family with |a| + |b| ≤ 10 and
  in four with 11, but **is false in general**: a 20×20 torus has six stators with five
  adjacent always-dead cells (2026-11-25).

**Negative results worth remembering** (details in section 7).

- No window certificate of value 1/2 exists on any pair window we can solve (up to 36 cells).
- Positive-definiteness (Delsarte-type) constraints add nothing at feasible sizes.
- No forcing, no wires, no junctions at the scales tested: undecidability gadgets are not in
  sight. Density is blind to finite-cost events.
- Uniform capping of strips is false; splitting the rotor for Elkies' degree theorem is false.
- SNARK-style proofs cannot enter Lean without new axioms.

## 3. Period 2 as we understand it now

### Certificates and fakes

A *certificate* on a window is a set of potentials that telescope when summed over a configuration
and leave the bound c. Finding the best one is a linear program. Its dual variable is a
*pseudo-measure*: window statistics that are consistent with a translation-invariant configuration
on every overlap the window can see. A *fake* is a pseudo-measure of density > 1/2; it exists
exactly when the window has no certificate of value 1/2.

**Thin windows** are 3 columns wide and k rows tall. They are exact in the limit k → ∞ (Lean).
**Rotation coupling** adds the requirement that the 3×3 statistics are the same after a 90°
rotation; it is valid because a maximizing measure can be symmetrized, and its soundness is
proved in Lean.

What the fakes are, established by decomposing optimal vertices:

- A fake is made of **real, vertically periodic 3-column strips** of real period-2 oscillators,
  some of them denser than 1/2 inside the strip.
- The strips are joined by **seams**: the right edge of one and the left edge of the next show the
  same k-row statistics although they are different periodic sequences. Every word of a fake
  extends to a valid 9×13 patch. Only the long-range vertical order is wrong.
- A given fake dies one row above the height at which its seams first disagree, and is replaced
  by another with longer periods.

### Allowed sets, and the correction of 2026-11-14

An *allowed set* is a list of 3×3 pair-window classes meant to contain every window of the
density-1/2 configurations. Windows outside it were called *glue*, and the working hypothesis
was: fakes need glue; real configurations pay for glue. The sets so far:

| set | windows | classes | added because |
|---|---|---|---|
| base | 1 191 | 122 | static + complementary windows, density-1/2 orbits on tori ≤ 32 cells, closed under small-family minimizers |
| A1 | 1 601 | 153 | vertical period 8 has density-1/2 oscillators with 31 more classes (witness: an 8×14 torus) |
| A2 | 1 681 | 158 | family (7,4) has a density-1/2 oscillator, 176 cells per period, with 5 more classes |
| **A3** | 1 713 | 161 | **family (10,1) has a density-1/2 oscillator, 144 cells per period, with 3 more classes: 0x015aa, 0x0391c, 0x08af5** |

The last row is new. The (10,1) closure run finished on 2026-11-05 and was not examined. Its three
classes are exactly the ones that carry the fake found on 2026-11-09 at 3×11–3×13, which the old
roadmap called "glue-assisted". So that fake is glue-free too: **A2 was incomplete, and the fake
at heights 11–13 is built from windows of a real density-1/2 oscillator.** The oscillator is
stored in `src/gol_density/data/witnesses.json` and re-checked by the test suite (Life in both
directions, density exactly 1/2, window classes).

This is the third time the same thing has happened (base → A1 → A2 → A3). Each time, classes that
kept their mass in LP optima as the window grew turned out to occur in a real density-1/2
oscillator that was larger than anything searched before.

### The staircase

Coupled thin LP of the glue-free sector (every 3×3 window in the set), by height. Values are
verified bounds unless marked ≥ (lower bounds from class-restricted LPs).

| height k | A2 | A3 |
|---|---|---|
| 6 | 39/77 = 0.506494 (exact) | 39/77 |
| 7 | 0.503667 | **137/272** = 0.503676 (exact) |
| 8 | 0.503185 | **351/697** = 0.503587 (exact) |
| 9 | 0.502332 | 0.502501 |
| 10 | 0.502022 | 0.502022 |
| 11 | **1/2** (≤ 0.500004 exact) | **0.501292** (cluster; lower and upper bound agree to 10⁻⁹) |
| 12 | – | 0.501292 (by monotonicity from 11 and the restricted run) |
| 13 | – | between 0.501002 and 0.501292 |
| 14 | – | 1/2 on the 69 classes of the known fake (68 in A3, plus 0x09d4e; bound 0.500000033, cluster); full A3 sector open |

- **The death height moves up with every enlargement of the allowed set**: 7 for A1 (without
  coupling), 11 for A2, at least 14 for A3.
- Up to 3×11 the optimum of the full A3 sector lies inside the 69 classes of the known fake (support
  65 classes at 3×10, 51 at 3×11): no second fake has appeared. That fake dies at 3×14; the A3
  sector at 3×13 and 3×14 decides whether another one takes over.
- With A3, one extra window of any other class adds nothing at 3×8 (it did relative to A2 up to
  3×10). Two extra windows add 1.3·10⁻⁴ at 3×7, through the five remaining classes of the old
  "dangerous" set (0x0389c, 0x0d56a, 0x09d4e, 0x09d6e, 0x03b1c) and three weaker ones.
- At 3×12 and 3×13, one extra window of any class adds nothing to the 69-class fake.

### What this means

1. **"Glue completeness" was the wrong name for the gap.** The classes that matter at tall
   windows are genuine. The real unknown is the **complete allowed set A∞** (all window classes of
   density-1/2 configurations) and, beyond the classes, the family of dense real strips.
2. **The LP is a detector of genuine classes.** Persistent classes in tall optima are candidates;
   closure tests at larger scales confirm them. That is a usable loop (track A).
3. **A finite thin certificate may not exist.** Each new density-1/2 oscillator found so far
   needed a taller window. If density-1/2 oscillators with new dense strips exist at every scale,
   the staircase never ends, and the proof must be non-local. Families (a,1) with growing a are
   the natural suspects: (10,1) is one.
4. **Even if it ends, the full sector cannot be enumerated there** (about 10¹⁶ words at 3×14).
   A proof by certificate would give a *sector theorem* ("windows in A∞ ⇒ density ≤ 1/2") and
   leave configurations with other windows open. Every local argument tried gives
   density ≤ 1/2 + Λ·(glue frequency) with Λ > 0, never a cost.

So track A can deliver sector theorems and decide whether the staircase ends. A proof of the
period-2 conjecture needs an argument that is not a window certificate. Track B is our candidate (its first form, H1, is false; the radius-2 form H1₂ is open).

## 4. Strategy

Three tracks. A is computation-driven and mostly waits for the cluster. B is the new idea and
needs thinking plus small exact computations. C holds ideas in reserve.

### Track A: the closure loop, and sector theorems

**Loop.**
1. Solve the coupled LP of the current set A_n plus a small budget of other windows at the
   tallest affordable height. Note the classes outside A_n that carry mass.
2. Test those classes, and A_n itself, by exact closure tests at a larger scale (families with
   |a| + |b| = 12, 13; vertical periods 10, 11). A class found on a density-1/2 cycle is genuine:
   enlarge the set, store the witness.
3. Find the death height of the glue-free sector of the enlarged set.

**Decision points** (for a human to confirm or overrule).
- *The closure tests at |a| + |b| = 12 and vertical period 10 find new classes again* → the
  allowed set is still growing at 150–200-cell oscillators. Stop investing in a finite
  certificate for all of period 2; keep track A only as a source of witnesses and of sector
  theorems at fixed sets. Put the effort into track B.
- *They find nothing, and the A3 sector reaches 1/2 at 3×14 or 3×15* → a sector theorem for A3 is
  in reach: exact certificate (the vertex route worked at 2.7·10⁵ variables), then Lean on the
  cluster (the 3×11 check was estimated at 1 000 CPU-hours before the packed tables; the cluster
  makes that affordable).
- *A positive cycle anywhere* (a closure tool exits with code 2) → a counterexample to the
  conjecture, or a bug. Stop everything and verify it by simulation.

**What track A cannot do** is finish the conjecture (point 4 above). Its theorems have the form
"every period-2 configuration whose 3×3 windows all occur in the listed oscillators has density
≤ 1/2".

**Engineering inside track A.**
- Exactness. Vertex + iterative refinement gives exact rationals when the basis is well
  conditioned (39/77 at 3×6; 1/2 on 64 classes at 3×11). It failed on the A2 basis at 3×8 (the
  float LU lost accuracy). To do: a modular (Dixon) solve in place of the float LU, or LP
  iterative refinement with the GPU solver as the oracle.
- Lean at scale. Packed tables (`ThinCoupled/Packed.lean`, prototype `P6`) cut one 3×8 check
  module from 266 s and 19.8 GB to 42 s and 8 GB. The 3×8 data must be regenerated (a mask bug,
  fixed in the generator), then the whole 3×8 check timed.

### Track B: matching conjectures (H1 is false; H1₂ is open)

**H1.** In every period-2 configuration there is an injection from the stators to the always-dead
cells that sends each stator to one of its 8 neighbours.

- H1 implies the period-2 conjecture by a one-line count, and more: for every finite region, the
  excess #S − #D is at most the number of cells just outside it.
- By Hall's theorem and compactness, H1 says: **for every finite set U of stators, at least |U|
  always-dead cells are adjacent to U.** A counterexample is a finite object (a *Hall violator*)
  inside a real configuration.
- Why it is not blocked by the LP results: a window certificate is a matching *given by a local
  rule*. H1 only asks that a matching *exists*. Existence can be coordinated over unbounded
  distances by alternating paths.

**H1 is false (2026-11-25).** A period-2 configuration on the 20×20 torus (density 337/800)
contains six stators, in two columns three rows tall with a column of five dead cells between
them, whose king neighbours are those five dead cells and rotors. U and its neighbourhood do not
wrap, so the periodic configuration of the plane has a finite Hall violator (|U| = 6,
|N_D(U)| = 5); on the torus the largest stator→dead matching misses one stator. Found by the
margin search below and checked independently (Life in both directions, cell types, the count);
stored in `src/gol_density/data/h1_counterexamples.json` and re-checked by `tests/test_hall.py`.
It does not touch the density conjecture (the configuration is far below 1/2) and is consistent
with every earlier exact result (tori ≤ 30 cells, families with |a| + |b| ≤ 10, vertical
periods ≤ 7: the violator needs a larger, less symmetric configuration). The double column has
no violating completion on the 8×8 … 18×18, 12×18 and 14×20 tori, and needs at least 9 dead
neighbours on the 12×12 torus.

**The working conjecture is now H1₂**, as the plan below decided in advance: every stator can be
matched injectively to an always-dead cell within Chebyshev distance 2. H1₂ still implies the
period-2 density conjecture by the same count (boundary of width 2). On the counterexample torus
the radius-2 matching is perfect, and the six stators of U have 19 dead cells within distance 2.
First test: **no radius-2 violator fits in a 4×4 or a 5×5 box** (SAT with Life on 2 cells of
margin, `RADIUS=2 MARGIN=2`; UNSAT is a proof for those boxes, since every real configuration
satisfies the clauses). The 5×5 box is where radius-1 violators first appear. 6×6 and 7×7 next (`search/logs/hall2_violator_box.log`).

**Evidence.**
- All 136 807 period-2 orbits on tori ≤ 30 cells (29 and 30 cells: new), 26 100 still lifes on
  tori ≤ 20 cells, the 19 atlas patterns, and the three witness oscillators (perfect matchings:
  these have #S = #D).
- **Exact:** in every family with |a| + |b| ≤ 10, and in (6,5), (7,4), (8,3), (9,2) with 11, no
  Hall violator exists among all configurations and all stator sets invariant under the family
  vector (`hall.family_hall_test` up to |a| + |b| = 9; then `csrc/hall_fam`, the same longest-path
  computation on the implicit labelled graph with one byte per labelled state, up to 7.6·10⁹
  labelled states and 1.2·10¹⁰ edges; `results/local/hall_families_r9_10.log`,
  `results/local/hall_families_r10_11_c.log`). The largest lead grows slowly: 2 up to
  |a| + |b| = 8, 3 at 9, 4 at 10–11. These statements stay true; the counterexample above shows
  that families of this size are too symmetric to contain a violator.
- **Exact, new:** the same for every configuration of vertical period 3 to 7 and every stator
  set of that vertical period (`vperiod_hall_test`; period 7: 177 847 707 cyclic words, the count
  of the C closure tool, 8.2·10⁷ labelled edges, 7 min).
- **Exact, new: H1 holds for still lifes, by a local rule.** If every live cell has at most 3
  live neighbours (Elkies' hypothesis; every still life), each live cell can split one unit among
  its dead neighbours, as a function of its own 3×3 neighbourhood, in quarters, so that no dead
  cell receives more than one unit. The rule (72 numbers in {0, 1/4, 1/2} up to the square's
  symmetries) is verified in integer arithmetic on all 4 364 936 patches of 5×5 cells
  (`hall.verify_degree3_rule`). By Hall's theorem the live cells inject into adjacent dead cells.
  **In Lean** (`degree3_matching`, `stillLife_matching`, `GolDensity/Matching.lean`, standard
  axioms; the kernel check takes 24 CPU-seconds). This is a 5×5 certificate for Elkies' theorem
  of a new kind (a matching, not a potential), and the template for a decorated certificate in
  period 2.
- Controls: matching to edge neighbours only, or to corner neighbours only, fails in (3,1), (3,2),
  (4,1) and for vertical periods 3 and 4, and the test finds the violators. So H1 has no slack in
  the choice of neighbourhood.
- Simple local rules for a fractional matching (each stator splits its unit among its dead
  neighbours, uniformly or in proportion to 1/(number of stators around the dead cell)) overload
  no dead cell on any of the 7 309 period-2 orbits of tori ≤ 18 cells for the second rule, but
  overload by 12–22% on the three witness oscillators. In the witnesses every stator–dead edge
  lies in some perfect matching and no stator has a forced partner: matchings are plentiful, yet
  not given by these rules.
- The largest lead (stators of U minus their dead neighbours, counted over a prefix of the word)
  is ≤ 2 in every family tested, while the density potentials grow with the family (up to 8).
- The slab excess: for vertical periods p = 4…8 the largest excess #S − #D of any block of
  consecutive columns is exactly p, one cell per row, attained by a single column of stators.
  H1 predicts at most 2p.
- Local violators exist when Life is imposed only near U (a 5×5 box; bands of stator rows capped
  by rotor rows). With Life imposed on a whole torus the caps need as many dead cells as the
  matching requires: tight, not violated.

**Proof strategies proposed in an outside discussion (2026-11-25), checked.** A separate chat
proposed a proof programme for H1: local counting, minimal Hall violators, discharging,
matrix-rank and C₂-representation reformulations, and a "private neighbour" induction. Status of
each piece:

| suggestion | verdict |
|---|---|
| Every stator has d ≥ s + 2 dead neighbours (survival in both phases: s + a ≤ 3, s + b ≤ 3); with p = a + b, q = a − b per cell, the A- and B-rotor neighbours of a stator differ by at most 1 | true and elementary; implied by every window LP; useful as lemmas in a written proof |
| Hall's condition for \|T\| ≤ 3, by hand | true; already superseded by SAT: no violator fits in a 4×4 box (October, archive "H1") |
| A minimal violator has \|N_D(T)\| = \|T\| − 1, every dead neighbour shared by ≥ 2 members, and is connected through shared dead neighbours | standard (Hall, König); the box violators have this shape. The "shared by ≥ 2" condition alone gives no leverage (next row) |
| **"Every finite stator set has a stator with a private dead neighbour"** (would give H1 by induction) | **false in real oscillators**: two adjacent stators of the 8×14 witness share all four of their dead neighbours (Hall still holds, 4 ≥ 2); in all three witnesses every dead neighbour of a stator touches ≥ 2 stators, and peeling a block of 3×3 periods leaves 98% of its stators (`hall.private_neighbour_core`, test). No order-based induction of this kind can work |
| Discharging with weights 1/d(x), or other local weights | already refuted: uniform weights overload a dead cell by 1.33 on small tori, weights 1/(stators around the dead cell) by 1.12–1.22 on the witnesses; and any rule of fixed radius is a window certificate, so it inherits the fakes of track A. A discharging proof needs unbounded information (alternating paths, or potentials like the Hall leads, which stay ≤ 4) |
| Generic-rank (Edmonds matrix) and C₂-representation reformulations | equivalent restatements; no new constraint seen |
| Submodular Hall surplus, uncrossing | the lattice of tight sets: idea 5 |
| Minimal violators by SAT on connected stator clusters, then exclude them using the rotor rules | **this is what refuted H1.** The October box search, continued (idea 12; `search/logs/hall_violator_margin.log`): with Life imposed on k cells of margin around a 5×5 box, violators exist for every k ≤ 6 (Life on a 17×17 region). The k = 5 one is 6 stators in two columns sharing 5 dead cells. With U fixed to that shape and Life on a whole torus, the 20×20 torus has a completion: a genuine counterexample (`search/logs/hall_violator_torus20.log`) |

Net effect: the private-neighbour induction is ruled out, and the minimal-violator programme,
pushed one step further than proposed, refutes H1 itself. Every suggestion above transfers to
H1₂ (radius 2), with weaker local inequalities (a stator has at least s + 2 dead neighbours
within distance 1, and many more within distance 2).

**Plan, falsification first.**
1. *H1₂ under the same tests that H1 passed, and the one it failed* (days, local first).
   - Radius-2 violator search by SAT: boxes, growing margins, then the shapes that survive on
     whole tori (`search/hall_violator_sat.py` needs a radius parameter). This search found the
     H1 counterexample in minutes, so it is the first test for H1₂.
   - The smallest torus and the smallest family containing an H1 violator (the double column
     needs more than 18×18; other shapes may need less); how violators look in general (all
     ≤ 6 stators?). This measures how far H1 is from true: if violators are rare and isolated,
     a weighted or radius-2 statement has room.
   - Families and vertical periods for H1₂ (`hall_fam` with a window of 4r + 1 cells: the
     distance-2 neighbours lie two family periods away).
   - Decision: a radius-2 violator kills H1₂; then R = 3, and so on. If the needed radius grows
     with the scale, matching at bounded radius is dead and track B must change form.
2. *The tight sets* (thinking plus small computations). In a density-1/2 oscillator the matching
   is perfect and the sets with |N_D(U)| = |U| form a lattice (Dulmage–Mendelsohn). Describe it
   for the witnesses and the stripe phases. A proof has to be exact there.
3. *H1 for still lifes: done, in Lean.* The machinery (bitsliced check of a local rule, Hall's
   theorem for infinite families from Mathlib) is reusable for any decorated certificate. For period 2
   the same LP with 3×3 pair-window context cannot succeed on locally valid patches (it would be
   a 5×5 window certificate); on real data, each of the three witnesses alone has a perfect rule
   with 3×3 context, the three together need 5×5 context (least load 1.056 with 3×3).
4. *Proof attempts for period 2.* Candidates, all open:
   - an inductive construction of the matching row by row, with an invariant on the frontier
     found by counterexample-guided search (the invariant is a local constraint on configurations
     decorated with matching arrows; the search is SAT on patches);
   - a structure lemma for minimal Hall violators (connected, bounded by rotor caps) and an
     impossibility lemma for the caps, as the torus computation suggests;
   - family-by-family certificates in Lean: the Hall potentials are tiny (≤ 4), so "H1 holds in
     family (a,b)" may be far cheaper to verify than the density bound was (less interesting now
     that H1 is false in general).

**Risk.** H1 is stronger than the conjecture and could be false while the conjecture is true.
This happened on 2026-11-25 (above), and step 1 found it cheaply. The same risk applies to H1₂. Proving H1 in general is at least as hard as the
conjecture; what it offers is a different kind of statement (an isoperimetric inequality for
finite sets) that is closer to pencil-and-paper combinatorics than a 10¹⁶-word LP.

### Track C: in reserve

- **Potentials computed by automata.** Add to the keys of the thin LP the state of a finite
  automaton that reads the column above the window. It can carry the long-range vertical order
  that seams fake. A pilot with hand-picked features recovered little; the untested version
  learns the automaton from the strips of known fakes (each fake gives a distinguishing feature)
  and iterates. Worth trying only if track A shows the staircase continuing slowly.
- **A counterexample search at scale.** Every closure unit is also a counterexample search
  (families and vertical periods are exact). A separate large-torus search by annealing on the
  GPUs has a low prior and is not planned.
- **All periods.** Periods 5 and 7 are not certifiable on 3×3×p windows. Nothing new is planned
  until period 2 moves.

## 5. What the cluster is asked

Work units are in `hpc/units/`; how to run them and bring results back is in `hpc/README.md`.
First round 2026-11-15 to 11-19 (research log, 2026-11-25): image and CUDA path work; Q1
answered up to 3×12 (3×11 = 0.501292, the known fake); 3×12/3×13 solves and all closure units
failed (time limits; a thread bug in the C tools), all causes fixed. Second round: closures `30`–`33`
again, `01` (multi-GPU benchmark) then `12` (3×13), `20`–`22`, `60`–`61` (H1 in families with
|a| + |b| = 10, 11).

| question | units | what the answer changes |
|---|---|---|
| **Q1.** Where does the glue-free A3 sector reach 1/2? | `10`, `11`, `12`, `13` | the height of a sector theorem for A3; whether 14 is confirmed |
| **Q2.** Which classes outside A3 does the LP use at tall heights? | `20`, `21`, `22` | candidates for A4; whether the full LP equals the A3 LP at 3×7 |
| **Q3.** Is A3 closed at the next scale? | `30`, `31`, `32`, `33` | the main decision of track A (grow again, or stable) |
| Exactness and reproducibility | `40`, `50` | exact LP values; a clean Lean build with the axiom audit |

To add after the first results: H1 at scale (track B, step 1) once the labelled graph is in C;
Lean check arrays for a sector theorem if Q1 and Q3 come back favourable.

## 6. Open ideas, ranked

| # | idea | first step | stop when | state |
|---|---|---|---|---|
| 1 | **H1₂ (radius-2 matching)**, falsification first (track B.1) | radius-2 violator SAT: boxes, margins, tori | a radius-2 violator (then R = 3), or none at the sizes where H1 failed | H1 itself is **false** (20×20 torus, 2026-11-25) after holding in all families with \|a\|+\|b\| ≤ 10 (`hall_fam`, C) |
| 2 | Closure at the next scale (Q3) | cluster units 30–33 | new classes found or not | units written |
| 3 | A3 staircase (Q1) | cluster units 10–13 | sector reaches 1/2 or 3×13 is exhausted | 3×7–3×10 done locally |
| 4 | H1 for still lifes by a local rule (track B.3) | – | – | **done**: `stillLife_matching` in Lean |
| 5 | Tight sets of the matching (track B.2) | Dulmage–Mendelsohn decomposition on the witnesses | a description, or no pattern | not started |
| 6 | Exact vertex at scale (track A) | adaptive iterative refinement (done: A3 3×7 = 137/272, 3×8 = 351/697) | 3×9, then 3×11 | 3×8 (1.75·10⁵ variables) in 7.5 min; 3×9 next |
| 7 | Lean packed tables at 3×8 (track A) | regenerate the 3×8 data, time all modules | under 1 CPU-hour and 10 GB, or not | one module measured |
| 8 | Full coupled LP at 3×7, 3×8 on GPUs (Q2) | unit 22 | support listed | unit written |
| 9 | Automaton potentials learned from fakes (track C) | features that separate the strips of the 3×9 fake | the fake's death height drops, or not | pilot negative (hand-picked features) |
| 10 | H1 certificates in Lean per family | export the labelled potential for (3,1) | a verified family, cost known | not started; low priority now that H1 is false |
| 11 | What the (10,1) and (7,4) oscillators are | pictures, strip decomposition, symmetry | a description that predicts the next one | not started |
| 12 | Hall violators under growing margins (track B.4) | `search/hall_violator_sat.py`, `MARGIN=k`, box 5×5 then 6×6 | an UNSAT margin (a theorem for that box), or violators that survive every margin tried | done for H1: k = 1–6 SAT; the k = 5 shape extends to the 20×20 torus, **a counterexample to H1**. Repeat for radius 2 (idea 1) |

Number 11 is cheap and may matter most for track A: if the density-1/2 oscillators of (a,1) form
a recognizable series, the staircase question becomes a question about that series.

## 7. Ideas tried and closed

Each line: the idea, the outcome, where the details are (sections of the archived roadmap).

- *Bigger windows of any shape.* Excess over 1/2 falls about ×0.93 per cell and never reaches 0
  on enumerable windows. ("Re-evaluation 2026-10-31".)
- *Glue costs density, so charge the glue.* True in every geometry measured (families about 1/56
  per window, lines ≥ 1/28, tori), but any proof with a fixed radius is a window LP again, and
  the "glue" of the fakes kept turning out to be genuine. ("Status of the glue line";
  "Assessment after the closure failure"; this file, section 3.)
- *Split the rotor into two halves of degree ≤ 3 and use Elkies twice.* Four of nine types of
  density-1/2 cycles do not split. ("Period 2: new ideas".)
- *Positive-definite / Delsarte cuts; temporal Delsarte bounds.* Nothing on 3×3 and 4×3; the
  optimum is too degenerate. ("E5" entries in the log.)
- *Extendability pruning.* The fakes use real windows and real words. ("G2"; "Results of A".)
- *Column generation over the full thin LP.* Words outside the restricted set contain unseen
  keys; pricing them needs a potential on the whole key graph. ("Bold directions", finding 10.)
- *Uniform capping of strips, to reduce to vertical periods.* False: 122 of 157 density-1/2
  configurations on tori ≤ 16 cells have no cap within 5 rows in some direction. ("C1".)
- *Undecidability by period-2 gadgets.* No forcing, no wires, no junctions for pins up to 5×5,
  radius ≤ 11, strips ≤ 6; double stripes are rigid and one-dimensional. ("U1–U3".)
- *Coarse outer rows, small automata with hand-picked features.* Recover little. ("Thin windows
  2026-11-01".)
- *Smaller keys.* The horizontal key height is the effective window height. ("Exactness
  (option 2)".)
- *SNARKs, Merkle trees for Lean.* Need axioms. Bitsliced kernel checks do the job instead.
  ("Lean at scale".)
- *The spectral identities of the structural note.* Linear consequences of the 3×3 rule,
  already inside every window LP. ("The structural note".)

## 8. Software

| part | where | state |
|---|---|---|
| Python package `gol_density` | `src/`, `tests/` | pair windows, allowed sets and witnesses as tracked data, coupled thin LP, HiGHS and GPU-capable PDHG solvers, exact certificates, closure-tool wrappers, H1 tests, work units, CLI. 84 tests (76 fast, 30 s). `docs/package.md` |
| C tools | `csrc/` | 14 programs with a Makefile; closure tests for families and vertical periods, H1 in families (`hall_fam`), torus enumeration, a DRUP checker. The long ones checkpoint before a job's deadline and resume (`deadline.h`). Wrapped and tested through the package |
| Lean library | `GolDensity/` | 108 audited theorems; clean build ≈ 84 CPU-hours. Module names upstream of the certificate checks must not change (a rename rebuilds everything). `docs/lean.md` |
| HPC | `hpc/` | container definitions, job generator, 17 units. First round run on the ARC H200 nodes (2026-11-15); fixes for thread counts, manifests and solver deadlines in place. Every unit can run as a chain of short jobs (`MAX_HOURS=4`, `NICE=100`) that resume from checkpoints |
| Legacy scripts | `search/` | the 160 experiment scripts of October–November, kept runnable in place; each is named in the archived roadmap next to the result it produced. New work goes into the package |
| Papers | `paper/` | main article and the "dangerous configurations" note. Both predate A3 and need a correction paragraph (section 3) |

**Known debts.**
- The paper and the Lean statement names say "glue-free" for A2. The theorems are true as stated
  (they are about explicit window lists); the prose around them must stop saying that A2 is the
  set of all density-1/2 windows.
- `ThinCoupled/Proto8` (3×8 Lean data) predates the mask fix and is not tracked; regenerate.
- The Lean generators still live in `search/` (they write into `GolDensity/Certs`); porting them
  is deferred until a new certificate is needed.

## Glossary

- **Pair window**: the 3×3 block around a cell in both generations (18 bits). **Class**: its orbit
  under the square's symmetries and the exchange of the generations, named by its smallest code.
- **Admissible**: not refuted by the window itself (44 919 codes, 3 103 classes).
- **Genuine class**: occurs in a period-2 configuration of density exactly 1/2. **Allowed set**:
  our current list of genuine classes (A3). **Glue**: a window outside the list in use.
- **Sector**: the words of a thin window whose 3×3 sub-windows lie in a given set. *Glue-free
  sector*: the set is an allowed set. *Full sector*: every admissible window.
- **Thin window**: 3 columns × k rows, both generations. **Word**: a filling of it.
  **Key**: a part of a word shared with a neighbouring word (two columns, or k − 1 rows).
- **Coupling**: the rotation constraint on the 3×3 statistics.
- **Fake**: a pseudo-measure of density above 1/2. **Death height**: the least k at which a
  sector has none.
- **Closure test**: an exact computation, for one family or one vertical period, of the window
  classes on density-1/2 cycles. It also proves density ≤ 1/2 for that family or period.
- **Family (a,b)**: the period-2 configurations invariant under the translation (a,b); they are
  words, and their histories are walks in a de Bruijn graph.
- **Core**: the states of that graph that lie on bi-infinite walks.
- **Hall violator**: a finite set of stators with fewer adjacent always-dead cells than members.
- **Verified bound**: a certificate evaluated on every row, value plus largest violation.
