# Roadmap

Written 2026-11-14; section 4 re-evaluated on 2026-11-25 after H1 was refuted, and again on
2026-12-03 after the second cluster round ("Re-evaluation 2026-12-03" below). This replaces the roadmap and log of 2026-10-30 to 2026-11-09, which is kept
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
| **half-boundary inequality**: in every still life, 2·#live(Q) ≤ 2·#dead(Q) + (orthogonal edges leaving Q) for every finite Q; sharp (`stillLife_half_boundary`) | the conjecture HB for still lifes; an isoperimetric form of Elkies' theorem; new 2026-11-26 |
| **HB implies density ≤ 1/2 for period 2** (`period2_density_of_half_boundary`); still lifes satisfy HB (`stillLife_HBp2`) | HB is formally a sufficient target; new 2026-11-28 |
| **a half-unit edge flow with net outflow ≥ 2 / ≥ −2 / ≥ 0 at stators / dead cells / rotors gives HB and density ≤ 1/2** (`HBp2_of_flow`, `period2_density_of_flow`) | the interface for a period-2 proof by constructing a flow; new 2026-11-28 |
| **the still-life flow rule meets the HB node conditions at every cell whose 21-cell plus has no rotor** (`net_bounds_of_locally_still`, `period2_need_le_net_of_rotorFree`) | the difficulty of HB for period 2 is confined to the rotor zone; new 2026-11-28 |

**Exact computations** (integer or rational arithmetic on complete enumerations; not in Lean).

- No period-2 configuration of density > 1/2 with vertical period ≤ 9, in any translation family
  with |a| + |b| ≤ 11, with period vector 2·(3,1), or on any torus with ≤ 50 cells. No cycle of any
  period above 1/2 on tori with ≤ 32 cells.
- The window classes on density-1/2 cycles in all those cases (the *closure tests*, section 3).
- Coupled thin LP of the A2 sector: exactly 39/77 at 3×6; ≤ 50332051/100663296 ≈ 0.500004 at 3×11.
- Coupled thin LP of the A3 sector: exactly 137/272 at 3×7, 351/697 at 3×8 and **1105/2199** at 3×9 (rational
  certificates verified on all 541 230, 2 514 455 and 11 801 724 words).
- Coupled thin LP restricted to the 64 classes of the 3×9 optimum (all in A3) at 3×11: exactly
  1/2, rational certificate verified on all 2 124 639 words.
- The half-boundary inequality for still lifes is also checked in Python
  (`hall.verify_half_boundary_still_rule`, on all 98 434 consistent 21-cell patches); the Lean
  theorem is in the table above.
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
| 9 | 0.502332 | **1105/2199** = 0.502501 (exact) |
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
period-2 conjecture needs an argument that is not a window certificate. Tracks B and S are our
candidates (the first form of B, the matching conjecture H1, is false; section 4 says what
replaces it).

## 4. Strategy

Four tracks. A is computation-driven and mostly waits for the cluster. B (isoperimetric
statements) and S (structure of the density-1/2 configurations) need thinking plus small exact
computations, and run locally while the cluster works. C holds ideas in reserve.

### Status in one page (2026-11-28, updated 2026-12-03)

- **The target is HB**: 2(#S − #D)(Q) ≤ (orthogonal edges leaving Q) for every finite Q, equivalently
  a flow of at most ½ per edge from the stators to the dead cells. Sharp (block, stator lines).
- **Proved in Lean**: HB for still lifes (a local edge-flow rule, kernel check); HB ⇒ period-2
  density ≤ 1/2; a flow ⇒ HB; the still-life rule meets the HB node conditions at every cell whose
  21-cell plus has no rotor. So **period-2 HB is exactly the statement that the still-life rule's
  shortfall, which lies within distance 2 of rotors (distance 1 in all known ground states), can be
  carried away within capacity ½.**
- **Evidence for period-2 HB**: all 136 807 orbits of tori ≤ 30 cells; the 657 density-1/2
  configurations harvested from the family closures (2026-12-03); no violator in boxes ≤ 8×8
  (margin 1); whole tori 6×6, 7×7 and every torus R×C+s (R, C ≥ 3) with 31–48 cells (41–48 on the
  cluster, 2026-12-01; 49–56 running); exact
  for every configuration of vertical period 3–8, and **exact for every finite set inside a strip
  of width ≤ 5** (Life imposed only on the strip, so any configuration; `csrc/hb_strip`,
  `csrc/hb_strip2`), and of width ≤ 4 with Life imposed only on Q (Q-local, `csrc/hb_qstrip`,
  2026-12-02); rectangles 5×10. Equality only along
  stator lines and stator rings; **no finite tight set contains a rotor** (every Q in a 7×7 box,
  2026-12-03; every Q in a strip of width ≤ 4, where such sets have slack ≥ 2; and every finite
  tight set of the 657 harvested ground states). Rotors do occur in wrapping tight bands (two
  stator lines with rotor rows between), which are infinite.
- **Orientation form** (2026-11-28): HB ⇔ E(Q) ≤ #S + 2#R + 3#D for all finite Q ⇔ (Hakimi) the
  grid edges can be oriented with in-degree ≤ 1 at stators, 2 at rotors, 3 at dead cells (Lean:
  orientation ⇒ density, `period2_density_of_orientation`). At density 1/2 rotors obey the ice rule.
  **Q-local HB** (the rule only at the cells of Q) holds in all boxes ≤ 7×7 (8×8–10×10: unit `74`)
  and, exactly, in every strip of width ≤ 4 at every length, where sets containing a rotor
  have slack ≥ 2 (`csrc/hb_qstrip.c`, 2026-12-02).
  Closed: phase-wise HB (each generation still-life-like) is false.
- **Second layer**: with the still-life rule as layer 1, the shortfall in any set of up to 4×4 cells
  has room within distance 2 in every real configuration (patch SAT, capacity-free); real tori show
  no radius-2 failure up to 14×14. **With capacities** (exact repair by paths of length ≤ K, each
  edge value in {−1, 0, 1}; `search/hb_repair.py`): K ≤ 2 on all 437 ground states up to 800
  cells and on all 4 655 orbits of tori ≤ 20 cells, but **K = 3 on charge-dense real 10×10 tori**
  found by SAT (`hb_repair_stress.py`), and still at most 3 on 12×12 and 14×14 (K = 3 fraction 15%,
  3%, 8%; never 4); whether K is bounded is the open point. Large sets are the density question itself (no free lunch).
- **Height-function reading** (2026-11-29, `paper/height_functions_period2/`): the orientation is a
  charged six-vertex model. Proved there: the flux polygon theorem (realizable fluxes on a ground
  state = lattice points of a polygon cut out by "no wrapping curve carries more flux than its
  length"), frozen directions ⇒ tight annulus or finite tight set, and the monotone path form of HB
  (edge-disjoint right/down paths from dead cells to stators). The gluing/boundary-potential route
  and the orientation route are the same problem (slack = inward flux + unused capacity).
  Computed (E1–E4): no flux polygon has a hole; the 74 frozen ground states are exactly the cap
  classes 2×5 and 2×7, the 65 all-rotor ones (square ice) exactly those filling the flux box; every
  known ground state has residual entropy ≥ log 2/14 per cell (rigorous, flippable plaquettes);
  cylinder entropy of the configurations themselves shows no linear growth of log λ_w for w ≤ 7,
  but **the density-1/2 configurations have positive entropy** (2026-12-01, q:rough(a)): two 4×7
  still-life patches tile freely, so η ≥ log 2/28 (`search/entropy_tiles.py`). **Oscillators with
  rotors carry entropy log 2/28 too** (2026-12-03, `search/entropy_rotor_slots.py`): in a 14×8 block
  of family (7,4) four slots per block can each be aSb or S.S independently, with rotors on 3/7–1/2
  of the cells. Smaller constructions all fail: no freely tiling pair has a rotor in each tile up to area 42, nor
  do the weaker sublattice (≤ 42) and band (≤ 27) constructions (`search/entropy_tiles_rotor.py`),
  nor isolated local flips (`search/entropy_flip.py`, ≤ 47). Along one direction
  rotors are free: at vertical period 5 the critical graph has a component with a rotor in every
  column, growth 1.1225, and components of growth 1.3195 with rotors on every cycle
  (`search/p2_critical_rotors.py`); none of these pairs of words tiles in 2D, and bands of them do
  not stack across ≤ 3 free rows (`search/entropy_rotor_walls.py`). In the eight translation
  families with stored critical graphs ((5,2), the five with |a| + |b| = 11, (7,5), (11,1)) every
  component of growth > 1 is rotor-free except two mirror components of (7,4) (growth 1.0251,
  a rotor on every cycle) (`search/closure_ground_states.py`, 2026-12-03); their pairs of cycles
  tile freely in 2D, which led to the slot construction above.
  **v2 of the note** (merged 2026-11-29): saturated orientations = perfect matchings of a planar
  bipartite gadget graph (free-fermion; verified independently), so Kasteleyn/KOS apply to ground
  states; HB = prescribed curvature (first-variation clauses = our existing PRUNE=1), G-norm form.
  Results: m(P) computed for 13 classes (checks 2G/π, log 2/10, log 2/14); G-norm of every non-frozen
  ground state ≤ 7/8; **HB holds for all bands of all density-1/2 configurations of vertical period
  4–7, sharply** (potential spread = 2w); counts per flux log-concave. The encoding covers only exact
  balance (parity obstruction), so it is a structure tool for ground states, not a route to HB in general.
- **Barrier**: no local rule (window certificate) can prove period-2 HB; the flow must be chosen
  non-locally. **Closed**: H1 (false), local rules for period 2, fitted layer-1 rules (worse than
  the proved one), per-component balance of the rotor zone, rotor-avoiding flows.
- **Open directions**: see "Re-evaluation 2026-12-03" below. Closed: charge clusters at radius 2
  are bounded (they percolate in every ground state, `search/charge_clusters.py`).

### Re-evaluation 2026-12-03 (after the second cluster round)

**What came in since 2026-11-28.**
- *Track A.* Closure at the next scale is clean: families (7,5) and (11,1) and vertical period 10
  have density ≤ 1/2 and no window class outside A3. A3g1 at 3×10 converged to 0.502100. That is
  above the A3 value 0.502022, and the excess goes through class 0x09d4e (frequency 6.5·10⁻⁴).
  0x09d4e is the one class of the 69-class fake that lies outside A3, and no closure test has
  found it on a density-1/2 cycle. Full A3 at 3×12 and 3×13 is still converging (units `11`, `12`).
- *Track B, falsification.* HB has survived every test at the sizes we can reach. Boxes ≤ 8×8;
  tori of 31–48 cells; vertical periods 3–8 exactly; strips of width ≤ 5 exactly (and ≤ 4
  Q-local). PD holds for n ≤ 10 (M_P2(10) = 20). Further box sizes buy little: each step costs
  about 10× and box results do not compose.
- *Track B/S, structure.* The equality cases are now well mapped. Finite tight sets are rotor-free:
  stator lines and rings, proved for every Q in 7×7 boxes and in strips of width ≤ 4, and seen in
  every ground state checked. The only tight sets that contain rotors are wrapping bands: two
  stator lines with rotor rows between them. Any Q containing a rotor has slack ≥ 2 wherever
  this was computed.
- *Rotors are not rigid (found later the same day).* Rotor-carrying components of the critical
  graphs have 1D freedom only at vertical period 5 and in family (7,4). Every (7,4) pair of cycles
  tiles freely in 2D, and the 14×8 block behind them has four independent slots (aSb or S.S). So
  density-1/2 oscillators with rotors on 3/7–1/2 of their cells have entropy ≥ log 2/28, as much as
  the still-life tiles give. The smaller searches (tiles ≤ 42, flips ≤ 47 with rotors in both
  fillings) were too small or too strict to see it.

**What this changes.**
1. *Track A's decision point is half met, but the other half has no method yet.* The A3 sector at
   3×14 has about 3·10¹⁰ words. It cannot be enumerated as an LP, and the Bellman–Ford extension
   of the 69-class certificate fails because that certificate has no vertical potentials on unseen
   keys. A sector theorem for A3 needs a new tool first: a streaming check that extends a
   certificate over all words of a sector (alternating Bellman–Ford on the horizontal and the
   vertical keys, in C, on the cluster). Build it only if unit `12` shows that the 69-class fake is
   still the A3 optimum at 3×13. Until then track A waits on `11`, `12` and `20`.
2. *0x09d4e is the A4 candidate, and the exact closure loop is at its limit.* 0x09d4e enters
   with one extra window at 3×10 and is part of the fake that survives to 3×13. The loop says to
   test it at a larger scale, but there is none left. The coprime families with |a| + |b| = 12
   are exactly (11,1) and (7,5), both done. |a| + |b| = 13 costs about 16× (11,1), whose pass 1
   needed 600 GB. Vertical period 11 costs about 15× period 10. Q3 stops at "A3 is closed at every
   scale we can enumerate". A larger test of 0x09d4e would need a different search, such as
   SAT for a periodic density-1/2 configuration that contains it. The global density count
   defeated torus SAT before, but a fixed window may help.
3. *Track B moves from falsification to proof.* A proof has to handle what the structure shows.
   - Away from rotors, the still-life rule works (Lean).
   - Near rotors there is slack: Q containing a rotor has slack ≥ 2.
   - The only tight objects are one-dimensional (lines, bands) or rotor-free rings.
   A localization lemma would turn the exact strip theorems (width ≤ 5) into HB. It must
   therefore control long tight bands, and the strip results transverse to a band are the right
   ingredient. The cheap tests of where the slack lives were answered the same day:
   - Finite tight sets can touch the rotor zone. A 4×4 stator ring (excess 12, boundary 24) with
     a rotor diagonally next to a corner fits in a 5×5 box with Life on 3 cells of margin
     (`NEARROT=1` in `hb_violator_sat.py`). Only rotor cells themselves carry slack.
   - Slack does not grow with rotor content. A finite piece of length ℓ cut from a wrapping tight
     band with rotors has slack 4 (two ends) and about ℓ rotors. A rotor lemma can only be
     "slack ≥ 2", not "slack ≥ c · #rotors".
4. *Write-up.* The finite theorems (strips, vertical periods, boxes, tori, Q-local, tight sets
   and rotors, PD ≤ 10) and the structure results belong in `paper/half_boundary` and the
   companion note now; they are stable.

**Next ideas, ranked (2026-12-03).**

| # | idea | cost | what it decides |
|---|---|---|---|
| 1 | ~~Tight sets near rotors~~ | done | they can touch the rotor zone (diagonal neighbour of a ring, margin 3) |
| 2 | ~~Least slack against rotor count~~ | done | bounded: truncated tight bands keep slack 4 with any number of rotors |
| 3 | Write the finite theorems and the structure results into the HB paper and the note | writing | the deliverable |
| 4 | 0x09d4e at larger scale: SAT for a periodic density-1/2 configuration containing it (tori 100–200 cells, window fixed at the centre) | local SAT | A4, or evidence that 0x09d4e is a fake class |
| 5 | Streaming certificate extension at 3×14 | engineering, cluster | the A3 sector theorem, if `12` points that way |
| 6 | ~~(7,4) rotor words in 2D~~ | done | **yes**: all 26 pairs tile freely; independent slots give entropy log 2/28 with rotors |
| 7 | Cluster SAT already queued: `74` (Q-local 8×8–10×10), `72` (tori 49–56), `75` (tight sets with a rotor, 8×8) | cluster | more finite theorems; `74` is the most informative |

### Re-evaluation after the fall of H1 (2026-11-25)

**What the counterexample teaches.**

1. **Tests on symmetric configurations are weak evidence for statements about finite sets.** H1
   held in every family with |a| + |b| ≤ 11 (up to 2·10¹⁰ labelled states), every vertical period
   ≤ 7 and every torus with ≤ 30 cells, and failed on a 20×20 torus. A Hall violator is a small,
   asymmetric object, and a family forces it to repeat along the family vector. From now on, a
   statement about finite sets is tested first by local SAT (boxes with growing margins, then
   tori). Families and vertical periods stay the tool for statements about densities and window
   classes. The (10,1) H1 run was stopped and the H1 units `60`, `61` are withdrawn.
2. **Matching at a fixed radius is not the natural scale-free statement.** The double stripes
   (B = complement of A) contain no stators and no dead cells, so dead cells are not dense
   (SAT: boxes without a dead cell exist at every size). Suppose stators line a long interface with
   such a rotor-only region and the interface carries positive excess per unit of length. Then
   every H1_R is false, while the density conjecture can still hold. The weakest isoperimetric
   statement that still implies the conjecture is BD below, and it is immune to this. (First
   check, S5: along vertically periodic interfaces this does not happen; the double stripes just
   continue.)
3. **The window barrier stands. The way around it is existence, not local rules.** A discharging
   rule, a local matching rule or any other rule of fixed radius is a window certificate and
   inherits the fakes. "A matching exists" and "a flow exists" escape this; so do bounded
   potentials that are not continuous (B.3). Fakes do not refute BD: a fake lives in 3-column
   strips whose boundary is as long as their area, and its excess per row (≈ 0.008 at 3×11) is far
   below a boundary term.

**The ladder of statements.** Each one implies the next, and the last is the conjecture:

    H1 (false)  ⇒  H1₂  ⇒  H1_R  ⇒  BD  ⇒  density ≤ 1/2 for period 2
                                    HB  ⇒  BD,        PD ⇒ density ≤ 1/2.

- **BD (bounded discrepancy):** there is a constant C such that #S(Q) − #D(Q) ≤ C·|∂Q| for every
  finite region Q of every period-2 configuration (∂Q: the cells adjacent to Q). By max-flow
  min-cut (and compactness for the plane), **BD is equivalent to a transport statement:** one unit
  can be sent from every stator along king edges to the dead cells, with at most C units on any
  edge and at most one unit absorbed by any dead cell. Matching at radius R is transport at
  distance ≤ R, so H1_R ⇒ BD; BD allows transport over any distance, through rotor regions.
- **HB (half boundary), the sharp form of BD (2026-11-26):** for every finite Q,

      #S(Q) − #D(Q)  ≤  ½ · (number of orthogonal edges between Q and its complement).

  Equivalently (max-flow min-cut, integrality): **every stator is the start of two edge-disjoint
  lattice paths ending at dead cells, with at most two paths ending at each dead cell.** The
  constant ½ cannot be lowered: a block of four stators, a column of stators, concentric rings,
  and two of the nine small density-1/2 tori are exactly tight. Evidence:
  - every period-2 orbit on tori with ≤ 30 cells (all 136 807, the set on which H1 was first
    tested) and every still life on tori with ≤ 20 cells (26 100) satisfies HB; 38 196 and 12 719
    of them need exactly ½ (`search/torus/hb_tori.py`, `search/logs/hb_tori_*.log`);
  - all 12 known kinds of density-1/2 configuration, and the H1 counterexample (which needs only
    7/16) (`search/half_flow.py`);
  - **exactly, every configuration of vertical period 3–8** (`search/hb_vperiod.py`, `csrc/hb_vper`, `csrc/hb_vper2`: a
    labelled longest-path computation over column sequences; equivalent to HB by averaging flows);
    no HB violator on the whole 6×6 and 7×7 tori, nor on any torus R×C+s (R, C ≥ 3) with 31–48
    cells (`cube_solve.py hbtorus`; 41–48: cluster unit `71`, `results/hb-tori-41-48`);
  - **exactly, every finite set inside a vertical strip of width 1, 2 or 3**, in every configuration
    (`csrc/hb_strip`: rows as the walk, Life imposed on the strip and one more column each side;
    width 3: 5.5·10⁹ windows, 5.2·10⁸ on bi-infinite walks, 11 passes);
  - boxes: M(n) ≤ 2n = ½ · 4n (below); strips of width w ≤ 5: excess ≤ 1 per row = ½ · 2;
  - no HB violator fits in an m×m box for m ≤ 8 (m ≤ 7 with Life on 1 or on 2 cells of margin,
    m = 8 with 1; `search/hb_violator_sat.py` with minimality pruning, 8×8 by
    `search/cube_solve.py` in 2.9 h on 7 workers), nor in 3×20, 4×12, 5×10 rectangles. H1 already failed at 5×5 with a margin
    of 1.

  **HB is proved for still lifes, in Lean** (`stillLife_half_boundary`, section 2): a local flow
  rule with |flow| ≤ ½ on the 3×4 block around each edge, checked by the kernel on every
  consistent 21-cell patch. For period 2, a
  path system chosen by a local rule would be a window certificate of value 1/2, which the fakes
  forbid on every window we can solve, so the paths must reach over unbounded distances. HB for
  period 2 is the statement track B now tries to prove.
- **PD (patch dominance):** M_P2(n) = M_SL(n), where M(n) is the largest excess #S − #D of an n×n
  box over all patches with Life imposed on the box and a margin (SAT, `search/excess_sat.py`),
  for period-2 patches and for still lifes. Every box of a real configuration is such a patch.
  PD together with a linear bound on M_SL (measured below; for genuine still lifes the Lean
  matching theorem gives at most the 4n + 4 cells around the box) bounds #S − #D on every n×n box
  by O(n), hence density ≤ 1/2 + O(1/n) for every n: the conjecture.
  Measured (2026-11-25/26): **M_SL(n) = 1, 4, 3, 8, 7, 12, 11, 16, 15, 20, 21, 24 for
  n = 1 … 12 (2n for even n; ≤ 2n always), attained by concentric square rings (Elkies' example);
  M_P2(n) is the same for n ≤ 8, with a margin of 1 and with a margin of 2, and for n = 9 and
  n = 10 with a margin of 1** (M_P2(9) = 15: "excess ≥ 16?" is UNSAT, 123 cubes, 13.3 h on 5
  workers; M_P2(10) = 20: "excess ≥ 21?" is UNSAT, 34 cubes and 353 splits, eight cluster jobs,
  `results/excess-10`, 2026-12-03). At these sizes period 2 adds nothing to the excess a box can
  carry.

**What changes in the plan.**

- Track B is now about HB (the sharp form of BD) and PD; H1₂ stays as the strongest open rung
  and is tested only by local SAT. Family and vertical-period tests of matching conjectures are dropped.
- A new track S collects structural conjectures about density-1/2 configurations. They are cheap
  to test and give lemmas that a proof of BD or PD would use.
- Track A is unchanged. A local complement for its question Q3 (is A3 complete?), SAT on tori of
  100–200 cells (`search/torus_sat.py`), failed its controls: the global density count makes
  SAT too slow. Q3 stays with the closure units.


### Track A: the closure loop, and sector theorems

**Loop.**
1. Solve the coupled LP of the current set A_n plus a small budget of other windows at the
   tallest affordable height. Note the classes outside A_n that carry mass.
2. Test those classes, and A_n itself, by exact closure tests at a larger scale (families with
   |a| + |b| = 12, 13; vertical periods 10, 11). A class found on a density-1/2 cycle is genuine:
   enlarge the set, store the witness.
3. Find the death height of the glue-free sector of the enlarged set.

**Decision points** (for a human to confirm or overrule).
- **Status 2026-12-03:** family (7,5), family (11,1) and vertical period 10 found **no new
  classes** (density ≤ 1/2 in all three; `results/closure-fam-7-5`, `results/closure-fam-11-1`,
  `results/closure-vper-10`). (11,1): core 6.5·10⁸ states, 152 codes on density-1/2 cycles, all
  in A3. The closure half of the second branch below holds. The other half (A3 reaches 1/2 at
  3×14 or 3×15) is known only for the 69 classes of the 3×10 optimum (1/2 at 3×14); full A3 at
  3×13 is still running.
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

### Track B: isoperimetric statements (H1 is false; H1₂, BD and PD are open)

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

**H1₂ is the strongest open rung**, as the plan decided in advance: every stator can be
matched injectively to an always-dead cell within Chebyshev distance 2. H1₂ still implies the
period-2 density conjecture by the same count (boundary of width 2). On the counterexample torus
the radius-2 matching is perfect, and the six stators of U have 19 dead cells within distance 2.
First test: **no radius-2 violator fits in a 4×4, 5×5, 6×6 or 7×7 box** (SAT with Life on 2
cells of margin, `RADIUS=2 MARGIN=2`; UNSAT is a proof for those boxes, since every real
configuration satisfies the clauses; 6×6 took 48 min, 7×7 10.6 h;
`search/logs/hall2_violator_box.log`). The 5×5 box is where radius-1 violators first appear, so
H1₂ survives the test that H1 failed by two box sizes.

**Evidence for H1, kept for the record.** The family and vertical-period results remain true, but
the re-evaluation above explains why they were weak evidence. The slab excess and the still-life
theorem are evidence for BD and PD.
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
- The slab excess: for vertical periods p = 4…8 the largest excess #S − #D of any block of
  consecutive columns is exactly p, one cell per row, attained by a single column of stators.
  H1 predicts at most 2p; this is BD on slabs with C = 1/2.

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

**Plan (re-evaluated 2026-11-25; HB added 2026-11-26).**

0. *HB, falsification first, then proof* (running).
   - HB violators by SAT: boxes 6×6, 7×7 at margins 1 and 2, then growing margins and the
     surviving shapes on whole tori, the route that refuted H1. All tori with 23–26 cells.
   - **HB for still lifes: done, in Lean** (`GolDensity/HalfBoundary.lean`,
     `stillLife_half_boundary`, standard axioms). The LP over all rules with 3×4 edge context on
     every 21-cell patch consistent with a still life (`search/hb_still_rule.py`, 10 s) has optimum
     exactly ½; the rule uses only −½, 0, ½. The kernel checks it with the centre 3×3 fixed (512
     cases) and the 12 outer cells bitsliced (numbers of 2^12 bits); the module builds in about a
     minute. The rest is a telescoping sum over Q.
   - **HB for period 2.** The path system cannot be local. Candidate argument: augmenting paths
     along rotor clumps (S1: rotors clump by phase), with the still-life rule away from rotors.
     First measurement: in the witnesses, how far the min-cost path systems reach.
1. *H1₂ by local SAT only*. Boxes with a margin of 2: no radius-2 violator in 4×4 … 7×7 (7×7:
   10.6 h; 8×8 is out of reach this way) (`search/logs/hall2_violator_box.log`). Then growing margins and
   tori, as for H1. A radius-2 violator moves the matching rung to R = 3 but leaves BD intact.
2. *The excess profile M(n)* (running; PD and BD). Period 2 against still lifes, margins 1 and 2,
   as far as SAT reaches (period 2, margin 1: n = 7 in 11 min, n = 8 in 4 min; n = 9 running). Each query
   "M(n) ≥ t?" is an independent SAT job, so larger n can go to the cluster as a batch of
   single-core jobs, one per t (they fit 4-hour jobs only if each solve does). Decision:
   M_P2(n) > M_SL(n) at some n refutes PD; look at the patch, which shows how period 2 beats
   still lifes at a boundary. M_P2(n) − 2n growing without bound refutes BD for boxes, which
   would be the first sign of a counterexample.
3. *What a violator costs.* M(n) with a radius-1 violator in the box: 5 against 7 at n = 5, and
   4 against 12 at n = 6 (4.2 h; n = 7 stopped). If a violator always costs excess, then H1 holds wherever the excess
   is maximal (track S, S2).
4. *Interfaces with the double stripes* (first answer: no obstruction along periodic interfaces).
   With vertical period 4–8, a band of forced double stripes leaves excess ≤ 0 in the next 1–4
   columns, and the stripes continue in every optimum (S5). Remaining: interfaces without
   periodicity (finite blocks can have stators or dead cells next to them locally).
5. *Proof attempts for BD* (thinking):
   - **B.1 Strips of bounded width.** λ(w) = lim_L max(#S − #D)/L over w×L strips, with Life imposed
     on the strip, is a max-plus spectral radius over the row states of the strip: an exact
     finite computation for each w (the vertical-period machinery, with free side columns). BD for
     strips is "λ(w) bounded"; the conjecture is "λ(w)/w → 0". First values, by SAT with rows of
     period P ≤ 8 (`interface_sat.py` with `CONTROL=1 BAND=1 MARGIN=0`): λ(1) = λ(3) = λ(4) =
     λ(5) = 1, λ(2) = 2/3, and ≤ 1 for w = 6 with P ≤ 6, exactly HB's ½ per boundary edge. If λ(w) is constant from some w
     on, that is a theorem for all strips and the shape of an induction on width.
   - **B.2 Flows with local consistency.** Decorate a configuration with a current φ on king
     edges (|φ| ≤ C, divergence 1 at stators, at most −1 at dead cells, 0 at rotors). This is
     a local constraint on a decorated configuration, but the current can carry excess over any
     distance, so it is not a window certificate. By compactness BD holds iff every patch has a
     decoration, a statement about a decorated subshift of finite type that SAT can test on
     patches and that may be provable by a finite set of local repair moves (the Lean pattern of
     `stillLife_matching`, with currents in place of arrows).
   - **B.3 Bounded potentials that are not continuous.** If g is bounded and measurable and
     1_S − 1_D ≤ Σ_i (g∘σ_i − g) pointwise, then every invariant measure has μ(S) ≤ μ(D). The window
     LPs search continuous g only, and the fakes show that no continuous g reaches 1/2 on
     enumerable windows. A bounded but discontinuous g is not blocked by them. The family Hall
     leads (≤ 4, defined by suprema over paths) are the one-dimensional example; in the plane the
     candidates are suprema of excess minus boundary over finite regions in a half-plane, which
     are bounded when BD holds. The lemma itself is short and belongs in Lean.

**Risk.** BD is stronger than the conjecture (it bounds fluctuations, not only densities) and could
fail while the conjecture holds, if excess can accumulate like n^(1+ε) on n×n boxes without reaching
a positive density. Step 2 measures exactly this. PD is sharper still and may fail by a boundary
constant; then BD is the fallback. H1 showed that cheap local SAT finds such failures early,
so steps 1–4 come before any proof attempt.

### How the searches serve a proof, and where to focus (2026-11-27)

**What the searches do.** No finite search proves the period-2 conjecture, and box searches do not
compose (a 7×7 result says nothing about large Q). Their roles: (1) *choose the statement*: cheap
falsification of candidate lemmas (H1 fell; H1₂, HB, PD survive; each UNSAT is a theorem for that
box size); (2) *locate the tight cases* (block, column, rings, the 38 196 orbits that need exactly
½), which fixed the constant and the form of the certificate (half-unit edge flows); (3) *produce
certificates* (LP → local rule → Lean, as for still lifes); (4) *map the obstruction*: no window
certificate of value 1/2 on pair windows up to 36 cells, and no edge-flow rule smaller than 3×4
fits even the real period-2 data. So a proof for period 2 needs a certificate of a new type.

**Main bet: local rule plus sparse defect transport.** (a) A local flow rule φ₀ with |φ₀| ≤ ½ found
by LP on period-2 patches, as for still lifes; by the barrier it leaves a signed *defect charge*
ρ (stator demand that φ₀ does not deliver, minus dead capacity it leaves unused). (b) HB follows if
positive charge can always be cancelled by negative charge through the capacity φ₀ leaves free;
within a bounded radius R this is a Hall-type existence statement, not a window certificate, so the
barrier does not forbid it. Both halves exist in Lean already (`HalfBoundary.lean`: bitsliced check
of a local flow; `Matching.lean`: Hall's theorem at bounded radius). The structural findings point
to sparse, signed defects: every rotor of every known density-1/2 configuration dies of
overcrowding and rotors clump by phase (S1); isolation deaths cost ≈ 1/3 in the thin LP; period-2
boxes carry no more excess than still-life boxes (PD). Test: fit φ₀ on period-2 patches, then
measure on all tori ≤ 30 cells and the witnesses the least R at which ρ⁺ can be cancelled.
**First result (2026-11-27, `search/defect_transport.py`):** a rule with context 1×4 (pair
blocks, 252 entries, fitted on tori ≤ 22 cells; too small to memorize) leaves defects of up to ½
half-unit per cell, yet on all 440 density-1/2 configurations (tori ≤ 30 cells and the 12 kinds,
the two large witnesses included) the least-cost repair splits into paths of length ≤ 3. A 3×2
rule (1 358 entries, nearly memorizing its fit set) needs repair paths up to 6 on unseen
configurations. Stress tests with the same 1×4 rule: the H1 counterexample, random 24×24
configurations (density 0.16–0.42) and two resampling walks of 1 500 moves each near density ½
(0.495–0.497, on 32×32 and 28×28 tori, `search/defect_resample.py`) all repair with paths ≤ 3.
**But adversarial search finds real configurations that need more** (2026-11-28,
`search/layer2_sat.py` with `TORUS=N`): on every torus from 14×14 to 24×24 there are period-2
configurations whose positive charge (from a 2×2 set) has too little absorbing room within
distance 3, even ignoring edge capacities; a 14×14 example (density 0.449) needs repair paths up to
5. On locally consistent patches (which include every real configuration) **no violation at
radius 4** for charged sets in boxes up to 4×4 (margin 7). The question is now whether a fixed
radius suffices for all charged sets. *Correction (2026-11-28): the large-set regime is not
easier, it is the conjecture.* An earlier version argued that large sets need only a bounded
radius because their charge is at most twice their boundary; that bound used HB itself, which is
circular. Without it, the total charge of a region X is 2(#S − #D)(X) minus the rule's outflow
across ∂X, so over large regions the average charge is twice the stator excess density: the
second layer at large sets is the density question again. What the two-layer view gives is a
reformulation of HB as an isoperimetric inequality for a sparse, integer, locally defined charge
field (Σ_X L⁺ ≤ room within distance R of X, with capacities), and small-set tests of its local
structure; it does not reduce the problem to a local one. The patch test is sound for real
configurations (patches include them), so "no violation for X up to m×m at radius R" is a theorem
for that m. Observed: in every known configuration that carries charge, every 7×7 window holds
room (`search/room_density.py`).
Caveats: path lengths come from one least-cost repair (a bound on its paths), not a minimized
radius; all tests are on real configurations, which is what the second layer needs, but a proof
needs the second layer for every configuration.

**Accelerating the searches.** Algorithmic: transfer matrices over strips for HB (every Q inside a
w-wide strip, any length: exact infinite families, extending λ(w)); further valid restrictions of
the HB box search (a minimal violator is orthogonally connected; WLOG it touches all four sides
of its box); cluster job arrays for cube-and-conquer (independent cubes fit the 4-hour chains);
Kissat and automatic symmetry breaking. Theoretical: a *localization lemma* ("if an HB violator
exists, one of bounded diameter exists") would turn the box searches into a proof; naive cuts
lose twice the crossing edges, and the strip bound (no deficit per unit length along straight
boundaries) is the ingredient that could control long boundaries.

**The rotor zone (2026-11-28).** A 21-cell plus without rotors satisfies exactly the still-life
consistency conditions, so the proved still-life flow rule, applied to a period-2 configuration,
already meets the HB node conditions at every cell whose plus has no rotor (Lean,
`period2_need_le_net_of_rotorFree`). The charge it leaves lies within distance 2 of a rotor (on all
440 known density-1/2 configurations, within distance 1: 3 612 half-units on rotor cells, 106 746
on their neighbours; `search/rotor_zone.py`). So HB for period 2 is the statement that this
rotor-zone charge can always be carried away within capacity ½: a principled layer 1, proved
correct away from rotors, in place of the fitted 1×4 rule. Second-layer tests with it
(`RULE=still` in `layer2_sat.py`): R = 1 fails, but **R = 2 has no violation** on real tori
12×12 and 14×14 and, on patches (sound for every real configuration), for charged sets in 2×2 and
3×3 boxes; R = 3 has none on tori up to 16×16. The fitted 1×4 rule needed radius ≥ 4.

**Where every local route ends, and the non-local ones (2026-11-28).** A local flow rule, a local
transformation of period-2 configurations into still lifes, or a local charging rule would each be
a window certificate of value 1/2, which the fakes forbid; and HB implies the density bound, so any
proof of HB contains the large-scale content of the conjecture (this is also why the "large sets"
regime of the defect transport is not easier, see the correction above). Three non-local routes:
(i) *Gluing slack.* With the HB slack s(Q) = ½∂Q − (#S − #D)(Q) ≥ 0, gluing two regions along k
shared edges gives s(Q₁ ∪ Q₂) = s(Q₁) + s(Q₂) − k, so HB is the statement that adjacent regions
always carry enough slack along their shared boundary. Two tight regions can never share a
boundary (tight regions have stator rings on their boundary in the known examples, and adjacent
stator lines are impossible), which is the qualitative form; a multi-scale proof needs the
quantitative form: a lower bound for the slack by local boundary terms that adds up correctly under
gluing (a test "s(Q₁) + s(Q₂) < k" is, by the identity, an HB violation for Q₁ ∪ Q₂, so the box
searches already cover it; the content is in finding the boundary terms). (ii) *Defect transport*
(above): a reformulation of HB for a sparse, integer, local charge field. (iii) *Exact families*
as partial theorems: vertical periods (HB exact for p ≤ 5), strips (transfer matrix, C), tori.

**Focus, in order** (superseded by the ranking in "Re-evaluation 2026-12-03"; items 1–3 are done). 1. Defect-charge LP and transport radius. 2. HB tight sets: the equality
regions (min cuts) of the orbits that need exactly ½ (replaces idea 10). 3. HB on strips by
transfer matrix. 4. The localization lemma. Deprioritized: box sizes beyond falsification (H1₂
8×8, HB 9×9), M(n) beyond 9, family and vertical-period tests of finite-set statements.

### Track S: structure of the density-1/2 configurations

The measures of density 1/2 (the "ground states") are where a proof must be exact. Every
conjecture here is tested on the known kinds: the nine density-1/2 cycles on tori with ≤ 32
cells, the three witnesses (`src/gol_density/data/witnesses.json`) and the allowed sets.

| | conjecture | evidence (2026-11-25) | use |
|---|---|---|---|
| S1 | **Rotors die of overcrowding**: in a density-1/2 configuration every rotor cell has ≥ 4 live neighbours in the generation where it is alive, so it never dies of isolation. Quantitative form: density ≤ 1/2 − c·(frequency of isolation deaths) | all 12 known kinds (every rotor cell, 4–6 live neighbours); no window of base, A1, A2, A3 has a rotor dying of isolation at its centre, while 72 of the 3 103 admissible classes do | an A-rotor then has more A-rotor than B-rotor neighbours (s + a ≥ 4 > 3 = s + b), so rotors clump by phase. The quantitative form is one LP (coupled thin LP with the objective shifted by λ·(isolation windows)); if it holds, the sector that matters shrinks by 72 classes |
| S2 | **Violators cost excess**: a Hall violator forces a deficit nearby, so H1 holds wherever the excess is maximal (in every density-1/2 configuration) | the 20×20 counterexample has density 0.42; M(5) = 7, but 5 with a violator; all density-1/2 tori ≤ 30 cells and the witnesses have perfect matchings | the matching form of track B survives on the ground states, which is where a proof is tight |
| S3 | **Patch dominance** (PD above) | M_P2 = M_SL up to n = 10 (margin 1; n ≤ 8 also margin 2) | reduces period 2 to Elkies on boxes |
| S4 | **Ground states are stripe backgrounds with defects**: the witnesses look like a background of alternating stator and dead lines carrying 2×2 rotor blocks and stator bars in a periodic arrangement | pictures of the three witnesses | if it holds, A∞ is generated by a finite list of defects and the staircase question becomes a question about how defects can be spaced (idea 11) |
| S6 | **HB is strict on finite regions of ground states**: in a density-1/2 configuration, 2(#S − #D)(Q) < (edges leaving Q) for every finite nonempty Q; equality only along infinite lines of stators (a stator row between a dead row and a row `.a.b.a.b`) | all 440 density-1/2 configurations of tori ≤ 30 cells and the 12 kinds (`search/hb_tight_sets.py`): the tight sets are the closed sets of the residual graph of a perfect flow; 366 have none but ∅ and the torus, 74 have minimal tight sets that are full stator lines wrapping around the torus (20 or 28 cells) and no others | slack on every finite region is what a localization lemma needs; the only tight objects are one-dimensional (the strip case λ(1) = 1) |
| S5 | **Rotor-only regions do not feed stators**: an interface between a double-stripe region and anything else carries excess ≤ 0 per unit of length | with vertical period 4, 5, 6 or 8, a band of 4 columns of double stripes leaves excess ≤ 0 in the next 1–4 columns; in every optimum the stripes simply continue (`search/interface_sat.py`). Without periodicity, a stator or dead cell can sit 1–2 cells from the side of a finite double-stripe block when Life is imposed 3 cells around it (`search/dstripe_block_sat.py`); whether that extends is open | the obstruction to H1_R in the re-evaluation (point 2) does not occur along periodic interfaces |
| S7 | ~~Rotors are rigid in two dimensions~~ **refuted 2026-12-03** | independent aSb / S.S slots in a 14×8 block of family (7,4) give entropy log 2/28 with rotors on 3/7–1/2 of the cells (`search/entropy_rotor_slots.py`); the earlier negative searches (tile pairs ≤ 42, flips ≤ 47 with rotors in both fillings, period-5 bands) were below this size or excluded it | ground states with rotors form a genuinely 2D family; the defect picture of q:rough is not forced |
| S8 | **Finite tight sets are rotor-free**: every finite Q that contains a rotor has HB slack ≥ 2 | every Q in a 7×7 box (margin 1; GAP=0, no pruning: a theorem), in strips of width ≤ 4 (Q-local, exact), and every finite tight set of the 657 harvested ground states; rotors occur only in wrapping tight bands between two stator lines (2026-12-03) | the equality cases of HB are still-life-like, where the Lean rule is exact; slack is available wherever the rule falls short |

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
again, `01` (multi-GPU benchmark) then `12` (3×13), `20`–`22`. Unit `41` (exact A3 at 3×9) is
withdrawn because the local run finished (1105/2199), and the H1 units `60`, `61` are withdrawn
because H1 is false.

| question | units | what the answer changes |
|---|---|---|
| **Q1.** Where does the glue-free A3 sector reach 1/2? | `10`, `11`, `12`, `13` | the height of a sector theorem for A3; whether 14 is confirmed |
| **Q2.** Which classes outside A3 does the LP use at tall heights? | `20`, `21`, `22` | candidates for A4; whether the full LP equals the A3 LP at 3×7 |
| **Q3.** Is A3 closed at the next scale? | `30`, `31`, `32`, `33` | **answered 2026-12-03: yes** ((7,5), (11,1), vertical period 10, and the control); next: families with \|a\| + \|b\| = 12, cycles saved (re-evaluation, idea 4) |
| Exactness and reproducibility | `40`, `50` | exact LP values; a clean Lean build with the axiom audit |

To add after the first results: the excess profile M(n) for n ≥ 9 as a batch of single-core
SAT jobs (track B, step 2); Lean check arrays for a sector theorem if Q1 and Q3 come back
favourable.

## 6. Open ideas, ranked

| # | idea | first step | stop when | state |
|---|---|---|---|---|
| 0 | **HB: the half-boundary conjecture** (track B, step 0) | violator SAT in boxes and tori | an HB violator (then BD with a larger constant) | **proved for still lifes, in Lean** (`stillLife_half_boundary`); for period 2 holds on all 136 807 orbits of tori ≤ 30 cells, all 12 density-1/2 kinds and 657 harvested ground states, boxes ≤ 8×8, tori ≤ 48 cells, exactly in strips of width ≤ 5 and vertical periods ≤ 8. Falsification is saturated at feasible sizes (re-evaluation 2026-12-03) |
| 1 | **Excess profile M(n): PD and BD** (track B, step 2) | `search/excess_sat.py`, period 2 against still lifes, margins 1–2 | M_P2 > M_SL at some n (PD false), or growth beyond linear (BD in doubt), or SAT out of reach | M_SL known to n = 12 (≤ 2n); M_P2 equal to n = 10 (margin 1; cluster, 2026-12-03) and n = 8 (margin 2). n = 11 would cost about 10× n = 10: not planned |
| 2 | Closure at the next scale (Q3) | cluster units 30–33; locally, SAT on tori of 100–200 cells (`search/torus_sat.py`) | new classes found or not | **(7,5), (11,1), vertical period 10: no new classes (2026-12-03)**; next scale \|a\| + \|b\| = 12. Torus SAT **failed its controls** (no answer in 15 min for the known 8×14 witness, nor in 10 min for density > 1/2 on 7×7, which the exhaustive search settles): a global count is too weak for SAT in this form; set aside |
| 3 | A3 staircase (Q1) | cluster units 10–13 | sector reaches 1/2 or 3×13 is exhausted | 3×7–3×11 done; 3×12, 3×13 converging; 3×14 needs a streaming certificate tool (re-evaluation 2026-12-03) |
| 4 | **S1: rotors die of overcrowding** (track S) | quantitative form: coupled thin LP at 3×6–3×8 with the objective shifted by λ·(isolation-death windows) | the value stays at the unshifted one for some λ > 0 (a theorem for that window), or not | true on all 12 known kinds and in every allowed set; **price ≈ 1/3 at 3×4 and at 3×5** (the full-sector values 21/41 and 0.507538 stay for λ ≤ 0.332 and λ ≤ 0.336) |
| 5 | H1₂ by local SAT (track B, step 1) | radius-2 violators: boxes, margins, tori | a radius-2 violator (then R = 3), or none at the sizes where H1 failed | none in 4×4 … 7×7 (7×7: 10.6 h) |
| 6 | Exact vertex at scale (track A) | adaptive iterative refinement (done: A3 3×7 = 137/272, 3×8 = 351/697, 3×9 = 1105/2199) | 3×11 | 3×9 locally in 4.5 h (7.4·10⁵ variables; refinement to 6 164 bits); 3×11 needs the cluster |
| 7 | Strips of bounded width: λ(w) (track B, B.1) | max-plus spectral radius over the row states of a w-wide strip with free sides, w = 1, 2, 3 | λ(w) constant from some w on, or growing | **settled for w ≤ 5 (2026-12-01)**: λ(w) ≤ 1 for w ≤ 5 is HB in strips with Life only on the strip (`csrc/hb_strip`, Q = the w×L rectangle), and SAT gives λ = 1 for w = 1, 3, 4, 5. Exactly, λ(1) = 1 (Karp) and **λ(2) = 2/3** (no cycle of mean > 2/3, and 2/3 is attained; `search/strip_lambda.py`, `logs/strip_lambda.log`). w = 6 needs hb_strip at W = 8 |
| 8 | What a violator costs; interfaces with double stripes (track B, steps 3–4; S2, S5) | `VIOL=1` in `excess_sat.py`; SAT on strips with a forced double-stripe band | a pattern, or a positive interface | violator costs 2 at n = 5 and 8 at n = 6; periodic interfaces carry excess ≤ 0 (P = 4–8) |
| 9 | What the (10,1) and (7,4) oscillators are (S4) | pictures, strip decomposition, symmetry | a description that predicts the next one | pictures made: stripe background with 2×2 rotor blocks and stator bars |
| 10 | Tight sets of the matching (Dulmage–Mendelsohn on the witnesses) | decomposition | a description, or no pattern | not started; lower now that matching is one rung of several |
| 11 | Lemma B.3 in Lean (bounded measurable sub-actions bound every invariant measure) | statement over the configuration space | proved | **done 2026-12-01** (`GolDensity/SubactionBound.lean`: `integral_le_zero_of_subaction`, `measure_le_of_subaction`; abstract, for any finite family of measure-preserving maps; standard axioms) |
| 12 | Lean packed tables at 3×8; full coupled LP at 3×7, 3×8 (Q2); automaton potentials (track C) | as before | as before | unchanged |
| 13 | **Max-entropy orientation as the canonical non-local choice** (note: logistic potentials, prop:logistic(b)) | compute the multipliers t on boxes of ground states and of tori ≤ 30 cells; measure how t at a cell responds to changes at distance r | t quasi-local (exponential decay) away from tight sets, or long-range response near them | **answered at density 1/2 (2026-12-01, note rem:maxentresponse, `search/hb_maxent.py`)**: the Hessian of the dual is the Laplacian with conductances θ(1−θ), so δλ = L⁺ δcap. All 10 unfrozen classes have σ_eff > 0 (eigenvalues 0.106–0.25), and the dipole response decays like r⁻², not exponentially. The 4 frozen classes have no interior maximizer. Quasi-locality can come only from slack. **Boxes (2026-12-02, `search/hb_maxent_box.py`)**: for the unfrozen classes the slack stays in a boundary layer of fixed width (depth ≤ 8–39), the interior multipliers are the torus ones plus a constant (to ≤ 10⁻³ at n = 96), and an interior dipole moves them like r⁻¹ (re-solved, no screening); for the frozen classes the slack spreads through the box and max λ ~ log n. Closed |
| 14 | Determinantal criterion for defects in a rotor background (note: q:coulomb) | Kasteleyn matrix of the all-rotor graph; insert one stator/dead pair; find the sign correction along the string; compare det ratio with existence | a local sign rule with det ≠ 0 ⇔ orientation exists, or a proof that none is local | not started; long shot (Fisher–Stephenson monomer issue) |
| 15 | Spectral curves of ground states: genus, ovals (note: E7 rest, q:spectral) | P(z, w) with Kasteleyn signs for the 14 classes; singular points; genus | invariants tabulated | m(P) done (signs not needed); low relevance to HB |
| 16 | Bands at w = 8 (note: E9) | w = 8 needs the 32-bit column-pair graph (cluster) | spread > 2w (an HB violator) or ≤ 2w | **closed 2026-12-01**: w = 4–7, spread exactly 2w. For w = 8, 9, 10, spread ≤ 2w follows from the closure Bellman–Ford potentials (floored at 0, half weight, max potential = w at vertical periods 7–10; vertical period 10 from cluster unit `32`). HB for all sets at w ≤ 8 was already exact (`hb_vper`) |
| 17 | Lean: local part of the dimer encoding (gadget table) | finite check by `decide` | proved | **done 2026-12-01** (`GolDensity/HeightFunctionsGadget.lean`: `gadget_table`, `gadget_pos_iff`, `gadget_two_iff`, colouring, free fermion; standard axioms). Kasteleyn and KOS are out of reach |

Fallback recorded (note: prop:weakHB): any sub-area discrepancy bound (e.g. a logarithmic HB) already
implies the period-2 density conjecture. No action unless an HB violator appears.

Done or closed on 2026-11-25: H1 for still lifes (Lean); H1 in families (stopped: H1 is false); the
margin search for H1 (it produced the counterexample); H1 certificates per family in Lean (no
longer useful); Elkies applied to each phase separately, now settled (S1: in every known
density-1/2 configuration every rotor cell dies of overcrowding, which is exactly where the
per-phase argument fails).

Ideas 0, 1, 4 and 5 run locally while the cluster works on ideas 2, 3 and 6.

## 7. Ideas tried and closed

Each line: the idea, the outcome, where the details are (sections of the archived roadmap).

- *Bigger windows of any shape.* Excess over 1/2 falls about ×0.93 per cell and never reaches 0
  on enumerable windows. ("Re-evaluation 2026-10-31".)
- *Glue costs density, so charge the glue.* True in every geometry measured (families about 1/56
  per window, lines ≥ 1/28, tori), but any proof with a fixed radius is a window LP again, and
  the "glue" of the fakes kept turning out to be genuine. ("Status of the glue line";
  "Assessment after the closure failure"; this file, section 3.)
- *Split the rotor into two halves of degree ≤ 3 and use Elkies twice.* Four of nine types of
  density-1/2 cycles do not split. ("Period 2: new ideas".) The reason, found 2026-11-25: in
  every known density-1/2 configuration every rotor cell dies of overcrowding (S1).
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
| Lean library | `GolDensity/` | 116 audited theorems; clean build ≈ 84 CPU-hours. Module names upstream of the certificate checks must not change (a rename rebuilds everything). `docs/lean.md` |
| HPC | `hpc/` | container definitions, job generator, 17 units. First round run on the ARC H200 nodes (2026-11-15); fixes for thread counts, manifests and solver deadlines in place. Every unit can run as a chain of short jobs (`MAX_HOURS=4`, `NICE=100`) that resume from checkpoints |
| Legacy scripts | `search/` | the 160 experiment scripts of October–November, kept runnable in place; each is named in the archived roadmap next to the result it produced. New work goes into the package, except the small SAT experiments of track B and S (`hall_violator_sat.py`, `excess_sat.py`, `torus_sat.py`) |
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
