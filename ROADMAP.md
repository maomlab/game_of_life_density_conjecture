# Roadmap

Written 2026-12-03. It replaces the roadmap of 2026-11-14 to 2026-12-03, which is kept unchanged in
[`docs/archive/`](docs/archive/ROADMAP_2026-11-14_to_2026-12-03.md) (the one before it is
[there too](docs/archive/ROADMAP_2026-10-30_to_2026-11-09.md)). Dated entries go to
[`docs/RESEARCH_LOG.md`](docs/RESEARCH_LOG.md). This file states the current strategy and is
rewritten when the strategy changes.

The strategy follows the guidance note [`paper/period2_open_strips/`](paper/period2_open_strips/)
(*open strips and finite-state certificates*, written against commit `f1955a4`). Its theorem,
proposition and conjecture labels are cited below as **[OS thm:exact]** and so on.

**How to read it.** Section 1 is the problem. Section 2 is what is established. Section 3 is the
diagnosis: why the previous lines stalled. Section 4 states the aims (five programmes), section 5
the plan with stopping rules and the status of each task. Section 6 is the cluster, section 7 the
lines that are stopped, section 8 the software. A glossary is at the end.

## 1. The problem

**Conjecture (Elkies 1998).** Every oscillator of Conway's Game of Life has average density at
most 1/2.

- Still lifes: Elkies. Period 3: proved here, in Lean. All periods: ≤ 0.5089 (Lean).
- **Period 2 is the open core.** Write the generations as (A, B) with F(A) = B, F(B) = A; a cell is
  a stator S (live in both), dead D (dead in both) or a rotor. Then

      density − 1/2 = (#S − #D) / (2 · #cells),

  so the period-2 conjecture says that **stators are asymptotically no more frequent than dead
  cells.** Period 2 is proved ≤ 0.50825 (Lean).

## 2. What is established

Everything marked Lean is checked with the standard axioms only (`docs/lean.md`, `README.md`).

**Lean.**

| statement | scope |
|---|---|
| density ≤ 1/2 | still lifes; period 3; translations of length ≤ √17; several period-2 families; oscillators reappearing translated after ≤ 2 generations (except pure period 2) |
| density ≤ 0.5089 / ≤ 0.50825 | every oscillator / every period-2 oscillator |
| single phase of period 2 ≤ 8/15 (sharp); a phase of density 22/29 exists | Elkies' second and third questions |
| thin windows 3×k are exact as k → ∞; coupled thin certificates are sound | the window-certificate machinery |
| **HB for still lifes** (`stillLife_half_boundary`): 2(#S − #D)(Q) ≤ \|∂Q\| for every finite Q, sharp | an isoperimetric Elkies theorem |
| HB ⇒ period-2 density ≤ 1/2; a half-unit flow or an orientation (in-degree ≤ 1, 2, 3 at S, R, D) ⇒ HB | the interface for a proof by flows |
| the still-life flow rule meets the HB node conditions wherever the 21-cell plus has no rotor | the difficulty is confined to the rotor zone |
| tight sets form a lattice; on tight sets the flow is forced | equality cases |
| a bounded measurable sub-action bounds every invariant measure (`measure_le_of_subaction`) | abstract |
| the local gadget table of the dimer encoding at density 1/2 | height functions |
| strip bound (L1) and generic soundness of regular strip certificates (L2), with rejecting skeleton states; period 2 ⇒ every window valid (2026-12-04) | the formal interface for strip certificates (`StripBound`, `StripRegular`, `StripValid`) |
| **sector theorem for the 69 classes** (`S69_sector_density_half`, 2026-12-05): every configuration whose pair windows lie in the 69 classes of the 3×10 optimum has density ≤ 1/2; sharp (`S69_sector_sharp`: the 8×14 torus witness, density 1/2, lies in the sector) | first all-width regular strip certificate of density exactly 1/2, exact depth-4 extension skeleton checked in the kernel (`StripS69Sector`) |
| **sector theorem for 111 classes** (`SUAd4_sector_density_half`, 2026-12-07): the 69 plus 42 more A3 classes (union A), exact η = 0 at depth 4 (`search/strip_group_cert.py`), same pipeline (`StripSUAd4Sector`); contains the 69-class theorem | 111 of the 162 A3 classes; of the other 51, 50 have η = 0 at depth 4 one at a time (exact screen or floating LP), 0x0db6d has η = 5.0·10⁻⁴ (a depth-4 fake of short period-5/8 bands); union B2 (123 classes) certified exactly (2026-12-07) |
| **sector theorem for 123 classes** (`SUBd4_sector_density_half`, 2026-12-07): union B2 = union A + 12 more A3 classes; exact η = 0 at depth 4 via the L1 fallback of `strip_group_cert.py` (354 of 80 661 φ moved); `StripSUBd4Sector`, 2.2 CPU-h | 123 of 162 A3 classes; next unions (D: +11, F: +10) running; 0x0c663 blows up the skeleton with ten others; 0x0db6d needs depth ≥ 5 |
| **sector theorem for 128 classes** (`SUDd4_sector_density_half`, 2026-12-08): union D2 = B2 + 5 more A3 classes; exact η = 0 at depth 4 by rounding at the analytic center (`strip_center_cert.py`; the L1 rounding stalled at 9·10⁻⁴); `StripSUDd4Sector`, 2.0 CPU-h, peak 22.4 GB | 128 of 162 A3 classes; union F (121, other branch) certified; D (134) and E1 (133) running; 0x0c663 still excluded |
| **sector theorem for 134 classes** (`SUEd4_sector_density_half`, 2026-12-08): union D = B2 + 11 A3 classes, exact η = 0 at the center in round 0; `StripSUEd4Sector`, 58 blocks, peak 24.2 GB | 134 of 162 A3 classes; H (D + 10, 144) and E1 (133) running; 6 classes blow up the skeleton; 0db6d is a depth-4 fake; 0c663 excluded |

**Exact computations** (complete enumerations; not in Lean).

- Density ≤ 1/2, and the window classes on density-1/2 cycles, for vertical periods ≤ 10, every
  translation family with |a| + |b| ≤ 12, and tori ≤ 50 cells. The allowed set (classes seen on
  density-1/2 configurations) grew base → A1 → A2 → **A3** (161 classes) and is closed at every scale
  enumerated. Class `0x09d4e` is the one candidate for an A4.
- Coupled thin LP, A3 sector: 137/272, 351/697, 1105/2199 at 3×7–3×9 (exact), 0.502022 and 0.501292
  at 3×10–3×11, and 0.501292 again at 3×12 (unit `11`: flat); 1/2 at 3×14 on the 69 classes of the
  known fake. 3×13 is converging (unit `12`).
- **HB for period 2** holds on all 136 807 orbits of tori ≤ 30 cells, every torus with 31–48 cells,
  every box ≤ 8×8, 657 harvested density-1/2 ground states, exactly for vertical periods 3–8, and
  exactly for every finite set in a strip of width ≤ 5 with the rule on the strip only (width ≤ 4
  in the stronger Q-local form, which also holds in boxes ≤ 7×7). Patch dominance M_P2(n) = M_SL(n)
  for n ≤ 10.
- **Open strips** ([OS def:strip]), exact by Bellman–Ford with a confirming cycle
  (`csrc/open_strip_sparse.c`, 2026-12-04): λ(1) = 1, λ(2) = 2/3, λ(w) = 1 for w = 3–6 on all
  windows; λ(w) = 1 for w = 3–12 on A3; on the 69 classes λ = 1 at odd w ≤ 11 and 2/5, 3/5, 12/19,
  3/5, 1/2 at w = 2–10 even. The exact potential is a queue of row excesses, max(0, P + χ − 1).

**Structure of the equality cases and ground states.**

- Finite tight sets are rotor-free (stator lines and rings): every Q containing a rotor has slack ≥ 2
  in 7×7 boxes (a theorem, no pruning) and in strips of width ≤ 4. Rotors occur in tight sets only
  inside infinite bands. Tight rotor-free rings can sit diagonally next to a rotor; slack does not
  grow with the number of rotors.
- The density-1/2 configurations have entropy ≥ log 2/28 per cell, both among still lifes (two free
  4×7 patches) and among oscillators with rotors on 3/7–1/2 of their cells (independent aSb / S.S
  slots in a 14×8 block of family (7,4)). HB orientations have residual entropy ≥ log 2/14. The
  maximum-entropy orientation responds like r⁻¹ (unscreened Coulomb phase).
- Repair of the still-life rule's shortfall needs paths of length ≤ 2 on all ground states and ≤ 3
  on adversarial tori; whether this is bounded is open, and large regions are the density question.
  With rotors as free sources (enough for rotor-free Q) length ≤ 1 suffices on all orbits ≤ 20 cells.
- The Coulomb-gauge field ∇Δ⁻¹q stays bounded on random X/Y tilings and rotor-slot ground states
  (the tile differences have no dipole or quadrupole); it exceeds capacity 1 already on periodic
  ones (2026-12-04, P.1).

**Negative results** (details in the archived roadmaps).

- **The window barrier**: no window certificate of value 1/2 on any window we can solve. Fakes are
  genuine vertically periodic strips joined at seams the window cannot see. Every rule that reads a
  bounded neighbourhood (flows, matchings, transfers) is a window certificate and inherits it.
- H1 (matching) is false; phase-wise HB is false; fitted local layer-1 rules are worse than the
  proved one; no forcing, wires or junctions; rotors are not rigid (S7 refuted).
- Torus SAT with a global density count failed its controls.

## 3. Diagnosis

1. **No free lunch.** Every statement that implies the conjecture (HB, Q-local HB, patch dominance,
   bounded repair) carries its large-scale content, so falsification at larger sizes cannot by
   itself produce a proof. HB falsification is saturated: each box step costs ~10×, and box results
   do not compose.
2. **Non-locality is forced, and so is non-linearity.** The barrier rules out bounded-window rules.
   [OS heur:coulomb] expected linear non-local constructions (the Coulomb-gauge field ∇Δ⁻¹q) to be
   unbounded on random ground states; on our ensembles they stay bounded but exceed capacity 1
   already on periodic ground states, so linear constructions fail anyway (P.1).
3. **The non-locality is needed only near rotors.** For a rotor-free Q, HB reduces exactly to an
   inequality on a boundary layer of width 2 [OS prop:absorb, cor:rflocal], which has no density
   content. All density content of HB lies in sets that contain rotors.
4. **The exact closure loop is at its scale limit** (|a| + |b| = 13 costs ~16× the 600 GB of (11,1)),
   and the A3 sector at 3×14 (~3·10¹⁰ words) cannot be enumerated. Periodic sub-classes (cylinders,
   families) need not converge to the true maximum anyway [OS rem:variants(iii)].

So the next step must change the *kind* of argument, not the size of the search.

## 4. Aims

The logical map ([OS fig:map]): a finite-state strip certificate ⇒ sup_w λ(w) < ∞ ⇒ λ(w) = o(w) ⇔
the period-2 conjecture. HB in all open strips ⇒ λ(w) ≤ 1. Local absorption without rotors ∧ HB for
rotor sets ⇔ HB ⇒ the conjecture.

### Programme I (main line): open strips and finite-state certificates

An open strip of width w is the column set {1..w} with the period-2 rule imposed there, and the two
side columns 0 and w+1 free. λ(w) is the largest average row excess (#S − #D per row).

- **Proved in [OS]** (to be checked by us, task 0.0): density ≤ 1/2 + λ(w)/(2w) for every w
  [thm:stripbound]; λ is subadditive; **open strips are exact**: sup density − 1/2 = lim λ(w)/(2w)
  [thm:exact]; so the conjecture ⇔ λ(w) = o(w) [cor:equiv].
- **Regular certificates** [def:regular]: a potential P on row pairs computed by a deterministic
  finite automaton (the *skeleton*) reading the row from the strip edge, with P(u') ≥ P(u) + e − C on
  every transition. For a fixed skeleton, whether such a P exists for **all widths at once** is one
  finite LP on a product graph [prop:LP], and success proves the conjecture [prop:sound].
- **Memory is necessary** [prop:local]: skeletons that remember only the last m columns are window
  certificates, so they hit the barrier. A working skeleton must carry long-range information:
  the type and phase of the last rotor cluster, the dense-strip type (critical-graph component and
  phase), open/closed stator lines, small counters.
- **Method**: counterexample-guided refinement (CEGAR) [prop:cegar]. When the LP fails its dual is a
  *skeleton fake*; decode it, find a row property that genuine chains preserve and the fake breaks,
  add it as an automaton factor, repeat.
- **First target**: the A3 sector [conj:sector]. Success gives the A3 sector theorem for all widths
  without the 3×14 enumeration, and tests the method where the answer is believed known.
- **Conjectures**: λ(w) ≤ 1 for all w, with equality for odd w [conj:strip]; sup λ < ∞ [conj:bstrip];
  a finite-state certificate exists [conj:FS].

Our additions:
- **A slack variant gives rigorous bounds on the way.** With a per-cell slack η in the bulk
  inequality, every skeleton certifies density ≤ 1/2 + η/2 in the plane (the strip bound with
  λ(w) ≤ ηw + C). So each refinement step yields a theorem-grade number, comparable to the thin
  staircase, and η = 0 is the goal.
- **Size.** The product graph's edges are window codes times skeleton-state pairs: 1 713 windows for
  the A3 sector, 44 919 admissible codes for the full problem. Both are small LPs for skeletons
  of tens of states.
- **Coupling is sound for strips too** (2026-12-03). A maximizing invariant measure can be averaged
  over the 16 symmetries; terms g(w) − g(Tw) then vanish in expectation, and the strip bound only
  needs expectations. With coupling, m-local skeletons reproduce the coupled thin values exactly.
  Coupled certificates bound densities but not individual sets Q (no size bounds from them).
- **Extension skeletons** (2026-12-04). Rows of a plane configuration extend by any number of rows,
  so a certificate may drop transitions whose row pairs do not extend by d rows. "Extends by d rows"
  is regular but not local; its minimized automaton is a skeleton whose rejecting state prunes and
  whose states carry memory. On the 69 classes depth 4 reaches the LP optimum η = 0 (verified
  1/2 + 4.7·10⁻⁸): the known-answer test passes with band height 11 < 14. At depth 1 the gain is
  memory alone; at depth 2 pruning is essential. It does not transfer cheaply to the full window set
  (112 526 states at depth 1; relaxed and sector-feature variants give no gain). Lean: rejecting
  states are allowed in (L2); the rows-extend lemma is proved in simulation form.
- **Large strip LPs**: HiGHS without crossover (9× faster), PDLP when it stalls, and GPU PDHG
  (`pdhg.SparseOperator`) beyond 10⁷ edges.

### Programme II: the structure of HB

- **Local absorption without rotors** [OS conj:RF]: a rule of bounded radius that pays the shortfall
  δ⁺ of the still-life rule in the boundary layer L₂(Q) of a rotor-free Q from surplus and unused
  boundary capacity. It has no density content, so the barrier does not apply; find it by LP on
  patches with Q-membership bits (as the still-life rule was found), check in integers, then Lean.
  The tight cases (a 4×4 stator ring with a rotor at a corner) must be exact.
- **Rotor core** [OS conj:S8 = our S8]: every finite Q containing a rotor has slack ≥ 2.
- **Exchange lemma** [OS lem:exchange, cor:exchange]: a minimal maximizer Q* has every stator with
  ≥ 2, rotor ≥ 3, dead cell 4 neighbours in Q*; outside cells with ≥ 2 are not stators, ≥ 3 are dead;
  no interior R with 2(#D − #S)(R) ≥ |∂R|. Sound pruning clauses for any remaining violator search.
- ~~Violators must be large~~ [OS prop:size] is vacuous for Life: a stator line of length n has
  q = 2n and |∂Q| = 2n + 2, so q(Q) ≤ ε|Q| + β|∂Q| forces 1 − β ≤ ε/2, and the bound
  16(1−β)²/ε² is then at most 4 cells (checked by LP, 2026-12-03).

### Programme III: ground states, entropy and finiteness

- Maximizing measures are supported on ground configurations [OS prop:maxground].
- **Is A∞ finite?** [OS conj:Ainf]; strong form A∞ = A3. This decides between the regular case
  (finitely many dense-strip types, finite memory plausible) and the complex case (new types at
  every scale; Programme I fails and infinitary routes are needed) [OS §3.3].
- **0x09d4e** [OS q:09d4e]: does it occur in a density-1/2 configuration? Test by SAT on periodic
  tori of 100–200 cells with the window fixed.
- Discrepancy ratio max_Q |q(Q)|/|∂Q| on large random ground states: HB says ≤ 1, the known ones give
  ≤ 7/8; growth with scale would be the first quantitative warning [OS q:maxent].

### Programme IV: transfer principles (diagnostics and certificate classes)

The dictionaries of [OS tab:dictionary]: orientations, height functions and dimers (done); gauge
theory (HB is Gauss's law with a bounded field, a Bogomolny bound whose calibrated sets are the
tight sets; the axial gauge explains why strips are the right setting); ergodic optimization
(bounded measurable or vector sub-actions); tropical tensor networks (regular potentials are
tropical matrix-product states; truncated corner-transfer iterations can propose skeletons). These
guide feature choice; none is a proof route by itself. Correction to note: HB is not a form of
hyperuniformity in 2D [OS rem:hyperuniform]; companion note fixed (2026-12-04).

### Programme V: search less, search better

A computation is worth running only if it produces or checks a certificate in a class that implies
the conjecture, settles a decision below, or supplies features for Programme I. Reductions to use:
strip subadditivity, the one-LP property, the exchange lemma, D₄ × Z₂ symmetry, trimming and
bisimulation of transfer graphs [OS tab:reductions].

## 5. Plan

Status: ☐ not started, ◐ in progress, ☑ done, ✗ closed.

**Phase 0: infrastructure and cheap decisions**

| # | task | cost | decides / stop when | status |
|---|---|---|---|---|
| 0.0 | Check the proofs of [OS] (strip bound, exactness, one-LP, local skeletons, exchange, size, maxground) | reading | we rely on them | ☑ all correct; **prop:size is vacuous** for Life (stator lines force 1 − β ≤ ε/2, so its bound is ≤ 4 cells) |
| 0.1 | Open-strip solver: λ(w) and longest-path potentials for w ≤ 8, with core trimming and reflection | days, cluster for w ≥ 6 | [conj:strip] for those w; training data for features | ◐ exact (`csrc/open_strip_sparse.c`): λ = 1 for full w = 3–6, A3 w = 3–12, 69 classes at odd w ≤ 11 |
| 0.2 | Product-graph LP builder [prop:LP] with the slack η; reproduce the barrier with m-local skeletons | days | agrees with window LPs where they overlap | ☑ `gol_density.strips`: m-local = thin window of height m + 1 rotated (16/31, 88/171 uncoupled; 21/41, 0.507538 coupled). Symmetry coupling is sound for strips (via measures) |
| 0.3 | Lean: (L1) strip bound, (L2) generic soundness, in new files | days | formal interface ready before any certificate | ◐ (L1) done: `GolDensity/StripBound.lean`; **(L2) done** (2026-12-04): `GolDensity/StripRegular.lean` (`StripRegular.word_bound`, `period2_density_of_regular_cert`; uncoupled, with rejecting states for extension skeletons) and `GolDensity/StripValid.lean` (period 2 ⇒ every window valid; `period2_density_of_regular_cert_p2`) and `GolDensity/StripExtend.lean` (rows extend, abstract simulation form). Open: coupling. (L3) at scale done (`StripS69Sector`, 2026-12-05). (L3) pilot done: `StripCheck` (checker + soundness), `StripPilot` (exported certificate kernel-checked, `pilot_density`) |
| 0.4 | SAT for 0x09d4e on tori of 100–200 cells, window fixed. Our encoding: density 1/2 as a *local* constraint (a saturated orientation, in-degree exactly 1/2/3 at S/R/D, forces #S = #D on a torus) instead of the global count that failed | local SAT | A4 found, or stop at 200 cells | ✗ controls fail: the (7,4) witness with its window fixed is not found in 30 min on its 176-cell torus (`search/torus_sat_orient.py`); no cheap route |
| 0.5 | Local absorption [conj:RF]: LP for α on patches with Q bits; integer check | days | a rule (then Lean), or infeasible at radius 4 (record the failing patch) | ◐ rotors as free sources: repair K ≤ 1 on all orbits ≤ 20 cells; a 3×4 correction fits all orbits ≤ 30 cells but leaves 6.9·10⁷ of 3.1·10⁸ locally consistent pluses violated; next: refinement loop or a larger consistency region (cluster) |
| 0.6 | Re-solve the window LP behind 0.50825 with the potentials' oscillation constrained (β) | hours | a violator size bound; stop box searches if β ≤ 1/2 | ✗ impossible: a stator line has q = 2n, \|∂Q\| = 2n + 2, so ε ≥ 2(1 − β); the LP confirms η = 1 − β (`strips.solve_bulk`) |

**Phase 1: the refinement loop**

| # | task | cost | decides / stop when | status |
|---|---|---|---|---|
| 1.1 | CEGAR on the A3 sector with features (rotor clusters, dense-strip type and phase, stator lines, counters) | weeks | η = 0 (sector theorem for all widths), or ~10 refinements without progress | ◐ factor automata (L = 8, coupled) stall at 1/77 = 0.506494 on A3 and on the 69 classes alike. **Extension skeletons** (drop row pairs that do not extend by d rows; sound, nonlocal): A3 with the extension automaton as the only skeleton 0.516129 → 0.506712 (d = 1), plus refinement 0.5057531 → 0.5053932 → 0.5051921 → 0.5047980 → 0.5040798 → **0.5038139** (verified); 69 classes 1/59 → 2/145 → 0.505471 → 0.501898 (d = 0–3, coupled) → **exact η = 0 at d = 4** (uncoupled; exact rational certificate, independently checked). Units 80–85 for the cluster; unit 81 (plain refinement, 69 classes) continues past the local plateau: 0.5046428 at iteration 7 |
| 1.2 | Myhill–Nerode growth of the exact strip potentials for w ≤ 8 | days | saturation (go on) or linear growth (warning) | ☑ uninformative: the middle count grows (A3 ×2, 69 classes ×1.3 per width) even on the 69 classes, which provably have a 13-local certificate (thin 3×14 = 1/2); the canonical potential is a queue max(0, P + χ − 1); reset certificates tested, no gain |
| 1.3 | CEGAR on the full problem, seeded with the sector skeleton | weeks | η = 0 (then 2.1), or refinements tied to new dense strips (then 2.3) | ☐ |

**Phase 2: depending on the outcome**

| # | task | decides |
|---|---|---|
| 2.1 | Exact rational certificate; Lean (L3) kernel check | `oscillator_density` for p = 2 |
| 2.2 | HB in strips with Q bits by the same method | HB (the isoperimetric theorem) |
| 2.3 | If refinements keep growing: feed each new dense strip to Programme III; assess hierarchical certificates and multiscale flows [OS §7.5] | re-plan |

**In parallel, cheap diagnostics**

| # | task | status |
|---|---|---|
| P.1 | Coulomb-gauge field on random X/Y tilings and rotor-slot ground states [OS heur:coulomb] | ☑ X/Y tilings: max\|φ_C\| bounded (1.182 for n = 168–672), against the heuristic's √log n: the tile difference has zero dipole and quadrupole, so the Rademacher sum is bounded; rotor-slot states bounded too (1.064). Linear flows fail by capacity instead (periodic tilings already 1.172 > 1) (`search/coulomb_field.py`) |
| P.2 | Discrepancy ratio on large random ground states | ☑ no growth: random slot configurations ρ = 4/5 at every size to 56×56; random X/Y tilings only L/(L+1) from cut stator lines (`search/discrepancy_ratio.py`) |
| P.3 | Stable finite theorems into `paper/half_boundary`; hyperuniformity correction in the companion note | ◐ correction done (§8 "Screening is not hyperuniformity"); rotor-source repair (K ≤ 1, rotor-free sets) added to the HB paper |

**Decision tree** [OS §9]. 1.1 succeeds → 1.3 with confidence. 1.1 fails while the thin sector LP
reaches 1/2 at height 14 → local information suffices but finite memory does not compress it; try
bimachines and max-plus automata with intertwiners [OS rem:expressive]. 1.3 succeeds → 2.1 proves
the conjecture. 1.3 stalls with each skeleton fake decoding to a new genuine dense strip → evidence
for the complex case; record it and move to the infinitary routes.

**Compute plan** ([CR] = `paper/period2_compute_roadmap`, 2026-12-05: "search warm, verify cold").
The certificate is a function of the letter potentials φ alone: its best slack is the maximum cycle
mean Λ(φ) of the product graph [CR prop:elim]. So verification is a cycle-mean computation,
refinements warm-start by lifting [CR lem:lift], fakes are the columns of a column generation
[CR prop:cg], and an exact η = 0 certificate needs rounding onto the tight affine subspace A_T, not
onto a grid [CR prop:round]. Learned features are discriminators of fakes and can never break
soundness; learned pruning is sound when a finite witness simulation checks it [CR §8].

| # | task | decides / stop when | status |
|---|---|---|---|
| G.0 | free the GPUs: stop unit `12`, cancel `85` | GPUs for strip work | ☑ (2026-12-05) |
| G.1 | warm starts: lifted (φ, ψ, h) and dual into GPU PDHG at each refinement; GPU for LPs above 10⁵ edges | a refinement step on the A3 depth-1 base in ≤ 10% of its 1–1.5 h | ◐ GPU PDHG route exists (`pdhg.SparseOperator`, `method="pdhg"`); warm start not yet |
| G.2 | exact verifier in C: integer Howard + Bellman–Ford confirmation | depth-4 69-class certificate verified in < 1 min; agrees with `verify_exact` | ☑ `csrc/cycle_mean.c`, `strips.exact_slack` (SPFA confirmation; 2·10⁵ edges in 0.4 s); 69 classes depth 4: 1/2 + 2.7·10⁻⁹ |
| G.3 | exact η = 0 on the 69 classes at depth 4 by rounding onto A_T̂; then (L3) | first all-width regular certificate of density exactly 1/2 on a sector; tests [CR conj:genuine] | ☑ **exact η = 0 certificate found** (2026-12-05): tight-subspace rounding with cycle addition (|T̂| = 51 077, denominator 2²⁴); validated first at depths 1, 2 (exact 1/68, 1/77). Independent Python check passes (Bellman–Ford at η = 0, all `Edges` conditions). ☑ **(L3) done**: `StripRegular.S69_sector_density_half` kernel-checked, standard axioms (33 modules, ≈ 2.4 CPU-h, ≤ 24 GB per block) |
| G.4 | compact C/CUDA product builder, matrix-free operators | products of 10⁹ edges on one GPU | ☑ C extension automaton, C product builder (A3 depth 3: 1.68·10⁸ edges in 100 s), matrix-free PDHG (`pdhg.StripOperator`) |
| M.1 | A3 extension-depth sweep d = 2–5 on GPU, warm-started ([CR conj:depth]: η = 0 at some d ≤ 5) | η = 0 (then G.3 on A3), geometric decrease (continue), or plateau (combine with L.1, L.4) | ◐ d = 1: 0.014940 uncoupled; d = 2 ≈ 0.012; unit `87` (d = 2, 3) running |
| M.2 | max-plus skeletons with a fixed intertwiner on the 69 classes | any gain over a deterministic skeleton of the same size, else drop | ✗ no gain (2–3 modes, copy and delay intertwiners, trivial / 2-local / depth-1 extension bases, coupled and not): dropped |
| M.3 | tight set at the depth-4 optimum ([CR conj:genuine]) | decides it | ◐ period-5 part confirmed: all 56 period-5 tight bands are row triples of genuine period-5 density-1/2 configurations (`csrc/cyclic_strip.c`); period 10: 70 of 110 bands genuine at period 10; the other 40 are not genuine at period 10 or 20, yet stay tight on the whole optimal face (slack LP, 2026-12-06) and are not genuine at period 30 either (cost exactly 2 per 10 columns: dislocated stripes), so the conjecture is very likely false at depth 4; depth 5 (2026-12-07): **all 40 become slack** in one η = 0 certificate (cycle-slack max-sum: 14; max–min on the other 26: t = 0.4); depth-5 tight set from an interior point (`search/m3_tight.py`): clean split (41 680 edges < 10⁻¹³, the rest > 10⁻⁵), period 10 separates exactly (70 genuine tight, 40 fakes slack), all 463 small-component bands (periods 1–40) and 838 sampled mid-component bands are genuine; edge coverage (the conjecture is about edges): **91.7 % of T lies on genuine bands** (`m3_tight_cover`/`_target`/`_pairs`), incl. period-72 splices of a pattern and its mirror; the rest are ~3 500 edges in 128 small 'detours' whose short cycles are unreachable at their period: genuine at larger periods, or a new kind of zero-cost junction fake |
| L.1 | minimal separating pruning automata + witness check; full set at depth 1 first | [CR q:compress]; stop if none ≤ 5000 states beats 1/11 | ◐ step 1: unit `88` (exact depth-1 upward automaton on the full set, 2.87·10⁸ edges); up × down does not fit |
| L.2 | column generation with Howard pricing and pool scoring in the refinement loop | per-step gain ≥ factor refinement at equal size (69 classes) | ☐ |
| L.3–L.6 | annealed pressure minimization; LLM program search for features; neural discriminators (go/no-go); tropical tensor fits | see [CR tab:plan] | ☐ |

Stop list additions [CR]: thin-window staircase units beyond those running; refinement loops that
re-solve from scratch; Python-built products above 10⁷ edges; neural SAT guidance; further HB box
and torus units.

## 6. What the cluster is asked

Units are in `hpc/units/`; status in `hpc/README.md`.

| unit | question | keep? |
|---|---|---|
| `11`, `12` | full A3 sector at 3×12 (support), 3×13 | `11` done: 3×12 = 0.5012920 (verified), the 3×11 value, so the A3 thin staircase is flat from 3×11 to 3×12; `12` (3×13) still converging (KKT 10⁻³) |
| `20` | one extra window outside A3 at 3×10–3×11 (0x09d4e) | keep: feeds 0.4 |
| `22` | every class the unrestricted LP uses at 3×7 | keep (nearly converged) |
| `70`, `74`, `75` | HB / Q-local HB / tight sets with a rotor in 8×8–10×10 boxes | let the running jobs finish; do not resubmit beyond that (section 7) |
| `72` | HB on tori with 49–56 cells | let it finish; nothing beyond 56 |

New cluster work will be the open-strip solver for w = 6–8 (0.1) and large product-graph LPs (1.x).

## 7. Stopped lines

Resume only if a decision in section 5 calls for it.

- HB violator searches in boxes beyond 8×8, Q-local boxes beyond the running unit, tori beyond 56
  cells, patch dominance beyond n = 10, matching rungs in boxes.
- Closure tests for |a| + |b| ≥ 13 and vertical periods ≥ 11.
- The 3×14 streaming certificate tool for the A3 sector, unless [conj:sector] fails.
- A separate Peierls / Pirogov–Sinai programme [OS §6.3]; spectral curves of ground states (low
  priority for the proof).

Closed earlier (archived roadmaps): bigger windows of any shape; charging the glue; rotor splitting
for Elkies; Delsarte cuts; extendability pruning; column generation over the full thin LP; uniform
capping; undecidability gadgets; small automata with hand-picked features *on thin windows* (no
strip edge, so not the regular certificates of Programme I); SNARKs; H1; phase-wise HB; fitted
layer-1 rules; rotor rigidity.

## 8. Software

| part | where | state |
|---|---|---|
| Python package `gol_density` | `src/`, `tests/` | pair windows, allowed sets, witnesses, coupled thin LP, HiGHS and PDHG solvers, exact certificates, closure wrappers, work units with partial saves, CLI; `docs/package.md` |
| C tools | `csrc/` | closure tests (families, vertical periods), torus enumeration, HB in strips (`hb_strip`, `hb_strip2`, `hb_qstrip`), DRUP checker; checkpoint and resume |
| Lean library | `GolDensity/` | ~120 audited theorems; clean build ≈ 84 CPU-hours; do not rename modules upstream of the certificate checks; new work in new files |
| HPC | `hpc/` | containers, job generator, units run as chains of short jobs that resume |
| Experiment scripts | `search/` | SAT and structure experiments (`hb_violator_sat.py`, `excess_sat.py`, `closure_ground_states.py`, `entropy_*.py`, `strip_lambda.py`, …) |
| Papers | `paper/` | main article; `half_boundary` (HB); `height_functions_period2` (companion note); `period2_open_strips` (this roadmap's guidance) |

## Glossary

- **Pair window**: the 3×3 block around a cell in both generations. **Class**: its orbit under the
  square's symmetries and exchange of generations. **Allowed set** (A3): classes seen on
  density-1/2 configurations. **Sector**: configurations whose windows lie in a given set.
- **Thin window**: 3 columns × k rows. **Fake**: a dual solution (pseudo-measure) of density
  above 1/2.
- **HB**: 2(#S − #D)(Q) ≤ |∂Q|. **Slack** s(Q) = ½|∂Q| − (#S − #D)(Q); **tight**: s = 0.
  **Q-local HB**: the rule imposed only on Q.
- **Open strip of width w**: rule on columns 1..w, side columns free. **λ(w)**: maximum mean row
  excess. **G_w**: the transfer graph on row pairs.
- **Skeleton**: a DFA reading a row pair column by column from the strip edge. **Regular
  certificate**: a potential computed by weights on skeleton states. **Product graph Π**: the
  window automaton × two copies of the skeleton. **Skeleton fake**: a dual solution of the
  product-graph LP.
- **Closure test**: exact enumeration of density-1/2 cycles of one family or vertical period.
  **Family (a,b)**: configurations invariant under the translation (a,b).
