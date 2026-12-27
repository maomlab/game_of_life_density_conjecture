# Roadmap

Written 2026-12-09. It replaces the roadmap of 2026-12-03 to 2026-12-09, which is kept unchanged in
[`docs/archive/`](docs/archive/ROADMAP_2026-12-03_to_2026-12-09.md); older ones are there too. Dated
entries go to [`docs/RESEARCH_LOG.md`](docs/RESEARCH_LOG.md). This file states the current strategy
and is rewritten when the strategy changes.

Eight guidance notes are cited by label:

- **[OS]** [`paper/period2_03_open_strips/`](paper/period2_03_open_strips/): open strips and
  finite-state certificates (the method).
- **[CR]** [`paper/period2_04_compute_roadmap/`](paper/period2_04_compute_roadmap/): compute roadmap
  of 2026-12-05 ("search warm, verify cold").
- **[SR]** [`paper/period2_05_sectors_roadmap/`](paper/period2_05_sectors_roadmap/): *from sectors to
  the plane* (2026-12-08, against commit `8395b4a`). It audits [CR], explains the method from the
  beginning, and proposes the task IDs H.\*, S.\*, T.\*, F.\* used in section 5. Section 4 says which
  of its recommendations we adopt, change or defer, and why.
- **[ST]** [`paper/period2_06_structure_roadmap/`](paper/period2_06_structure_roadmap/): structure in
  strip-certificate LPs (2026-12-09, against `d0d72d7`); evaluated in section 4b.
- **[BS]** [`paper/period2_07_beyond_sector_roadmap/`](paper/period2_07_beyond_sector_roadmap/): *beyond
  the sector* (2026-12-12, against `efee692`): the sieve, two-tier certificates with a frozen sector
  tier, symmetrization, and a Peierls programme. Evaluated in section 4c; its tasks are B.\* in section 5.
- **[WS]** [`paper/period2_08_wstar_roadmap/`](paper/period2_08_wstar_roadmap/): *cutting, gluing,
  and building big* (2026-12-13, against `a6ccd3b`): the gauge strategy assessed, the size of W*, a
  memory-lean pipeline for one certificate on W*. Evaluated in section 4d; its tasks are W.\*, E.\*,
  C.\* in section 5.
- **[CA]** [`paper/period2_09_cascade_roadmap/`](paper/period2_09_cascade_roadmap/): *information, not
  pruning* (2026-12-16, against `b2fc225`): the cascade strategy assessed, the efficiency frontier, the
  vertical gluing theorem, and diagnostics before factors. (The note calls itself nothing; its own `\CR`
  macro means the compute roadmap.) Evaluated in section 4e; its tasks are D.\*, I.\*, Y.\*, V.\* in
  section 5.
- **[SG]** [`paper/period2_10_sea_gas_roadmap/`](paper/period2_10_sea_gas_roadmap/): *the sea and the
  gas* (2026-12-21, against `3d067c2`): check the background where it is used, measure excess per burst,
  add certificates instead of multiplying automata. Evaluated in section 4f; its tasks are Q.\*, N.\*,
  U.\*, O.\* (and V.\*, continued) in item 14 of section 5.

**How to read it.** Section 1 is the problem. Section 2 is what is established. Section 3 is where
the main line stands and what it costs (3.0 is current; the rest of it is the sector and gluing
background of 2026-12-13). Section 4 evaluates [SR], 4b [ST], 4c [BS], 4d [WS], 4e [CA] and 4f [SG]. Section 5 is
the plan, with stopping rules and status; **item 14 is the current one**. Section 6 is the cluster, section 7 the stopped lines, section 8 the
software. A glossary is at the end.

## 1. The problem

**Conjecture (Elkies 1998).** Every oscillator of Conway's Game of Life has average density at
most 1/2.

- Still lifes: Elkies. Period 3: proved here, in Lean. All periods: **≤ 0.504732072 (Lean, 2026-12-27; certificate modules not in git; 0.5089 with everything in git)**; **≤ 0.502770960 exact and independently checked, not in Lean yet** (2026-12-27, section 3.0a).
- **Period 2 is the open core.** Write the generations as (A, B) with F(A) = B, F(B) = A; a cell is
  a stator S (live in both), dead D (dead in both) or a rotor. Then

      density − 1/2 = (#S − #D) / (2 · #cells),

  so the period-2 conjecture says that **stators are asymptotically no more frequent than dead
  cells.** Period 2 is proved ≤ 0.501071453 (Lean, `period2_density_Bnd5`, 2026-12-25; before: 0.504346788, 0.506330520, 0.50825).
  Certified outside Lean: ≤ 0.500595868 (`260`'s round 24, 2026-12-25, exact, checked independently, already in the form Lean needs).
  **≤ ½: exact certificate at η = 0 for all windows** (2026-12-26, `gl-allM` round 9, 557 951 896 edge orbits in integers; `results/strip-all-letters-r9-exact/`). **Certified by the independent checker** (146 338 114 vertices, 2 287 643 691 steps). Not in Lean yet, so not a theorem here: the export is done (5 057 modules, `results/strip-lean-export-Half/`); **the kernel check, units `287` and `288`, is ready to submit** (48 cores, about 7 h).
  **≤ 0.500119992** (η ≤ 16105/2²⁶; `gl-all5` round 10, 2026-12-26, all 692 204 195 edge orbits in integers, **checked independently** over 193 433 401 vertices and 2 848 570 703 steps; not in Lean; `results/strip-all-letters-r10-bound/`).

**The route** ([OS], [SR fig:map]). A regular strip certificate with slack η = 0 on *all* admissible
pair windows (44 919 codes in 3 103 classes) proves the period-2 conjecture. A certificate on a
subset of window classes proves a **sector theorem**: configurations whose pair windows all lie in
those classes have density ≤ 1/2. The natural milestone is the **A3 sector** (162 classes): the
classes seen on density-1/2 configurations at every scale enumerated, so it contains every known
ground state. The A3 theorem does not imply the conjecture. Its certificate is the core of the
full-set attempt (F.\*, section 5).

## 2. What is established

Everything marked Lean is checked with the standard axioms only (`docs/lean.md`, `README.md`).

**Lean, general.**

| statement | scope |
|---|---|
| density ≤ 1/2 | still lifes; period 3; translations of length ≤ √17; several period-2 families; oscillators reappearing translated after ≤ 2 generations (except pure period 2) |
| density ≤ 0.5089 / ≤ 0.50825 | every oscillator / every period-2 oscillator |
| **density ≤ 1/2 + 158782/2²⁵ ≈ 0.504732072** (`StripRegular.oscillator_density_Osc2`, phase-averaged; 2026-12-27) | every oscillator of every period: the same with the tie between x and F(x) on 3 × 4 blocks (`GolDensity/StripTimedWide.lean`), unit `290`, kernel-checked in the session, axioms propext, Classical.choice, Quot.sound (`results/lean-all-Osc2/`) |
| **density ≤ 1/2 + 215233/2²⁵ ≈ 0.506414443** (`StripRegular.oscillator_density_Osc1`, phase-averaged; 2026-12-26) | every oscillator of every period: strips of (x, F(x)) with a coupling in time (section 3.0a), unit `289`, kernel-checked in the session, axioms propext, Classical.choice, Quot.sound (`results/lean-all-Osc1/`) |
| **density ≤ 1/2 + 2247/2²¹ ≈ 0.501071453** (`StripRegular.period2_density_Bnd5`, phase-averaged, every period-2 configuration; 2026-12-25) | every period-2 configuration: G⁺'s cascade with states split by the dual (unit `260`, round 13) × split D_6, 275 862 states, on all 3 103 classes (units `268`, `269`, `271`; kernel-checked on the cluster in 58 min, axioms propext, Classical.choice, Quot.sound) |
| density ≤ 1/2 + 72927/2²⁴ ≈ 0.504346788 (`StripRegular.period2_density_Bnd3`; 2026-12-24) | every period-2 configuration: the 69's coupled cascade × split D_6 × memory 6:3:j on all 3 103 classes at depth 3 (units `196`, `200`, `205`; kernel-checked on the cluster, axioms propext, Classical.choice, Quot.sound) |
| **density ≤ 1/2 + 212417/2²⁵ ≈ 0.506330520** (`StripRegular.period2_density_Bnd2`, phase-averaged, every period-2 configuration; 2026-12-19) | every period-2 configuration: the 69's coupled cascade × split D_5 × stripe memory on all 3 103 classes at depth 2 (units `184`, `185b`, `190`; kernel-checked on the cluster and locally) |
| single phase of period 2 ≤ 8/15 (sharp); a phase of density 22/29 exists | Elkies' second and third questions |
| thin windows 3×k are exact as k → ∞; coupled thin certificates are sound | the window-certificate machinery |
| **HB for still lifes** (`stillLife_half_boundary`): 2(#S − #D)(Q) ≤ \|∂Q\| for every finite Q, sharp | an isoperimetric Elkies theorem |
| HB ⇒ period-2 density ≤ 1/2; a half-unit flow or an orientation ⇒ HB; tight sets form a lattice | the interface for a proof by flows |
| strip bound (L1) and generic soundness of regular strip certificates (L2), with rejecting skeleton states; period 2 ⇒ every window valid | the formal interface for strip certificates (`StripBound`, `StripRegular`, `StripValid`) |

**Lean, sector theorems.** Each is an exact η = 0 certificate on the product of the depth-4 up and
down extension automata of the window set (K = number of skeleton states), exported block by block
and kernel-checked. Each contains the smaller ones.

| theorem | classes | K | how the exact certificate was found | Lean cost |
|---|---|---|---|---|
| `S69_sector_density_half` (sharp: `S69_sector_sharp`) | 69 (3×10 optimum) | 35 473 | tight-subspace rounding | 33 blocks, 2.4 CPU-h |
| `SUAd4_sector_density_half` | 111 (union A) | 35 725 | carried-over φ, exact | — |
| `SUBd4_sector_density_half` | 123 (B2) | 38 001 | L1 LP near the carried-over φ | 30 blocks, 2.2 CPU-h |
| `SUDd4_sector_density_half` | 128 (D2) | 42 611 | rounding at the analytic centre | 33 blocks, 2.0 CPU-h |
| `SUEd4_sector_density_half` | 134 (D) | 61 210 | centre, round 0 | 58 blocks, 14.9 h wall |
| `SUHd4_sector_density_half` | 144 (H) | 100 927 | centre, round 0 | 102 blocks, ~1.3 days wall (laptop); axiom audit 5.9 GB |

**Lean, the outside bound** (2026-12-13, B.2/B.10). `period2_density_Out0_of_no_classes`
(`GolDensity/StripY165Classes.lean`): **every period-2 configuration with no pair window in the 165
classes has phase-averaged density ≤ 21/43 = ½ − 1/86.** It is the first coupled certificate in Lean.
The certificate is depth 0 on the 2 938 outside classes, with rotation and flip coupling and
η = −1/43; it has 5 828 vertices, and its checks took 25 min. The coupling theory is
`GolDensity/StripCoupled.lean` (averaging over the eight signed permutations) and
`StripCoupledCert.lean` (`TabCert2C`). `StripSplit` uses 64 kernel evaluations of `admList` (40 min)
to show that every admissible window lies in the 165 or in Out0's lists. Together with the 165-class
sector theorem (units `104`–`107`) it brackets every period-2 configuration whose windows lie
entirely inside or entirely outside the sector.

**Lean, the 165-class sector** (2026-12-15, units `104`–`107`). `StripRegular.A3x3d4_sector_density_half`:
**density ≤ ½ for every period-2 configuration whose pair windows lie in the 165 classes** (A3 + 019ad,
02699, 08fa3). Certificate: depth 4 × AC{5555, aaaa}, K = 3 761 520 (unit `103`); 4 216 blocks
kernel-checked on the cluster (peak 21 GB a block), top modules and axiom audit by unit `107`
(propext, Classical.choice, Quot.sound). Too large for the local root import.

**Lean, the X sector** (2026-12-26, units `279`, `280`). `StripRegular.X47s_sector_density_half`: **density ≤ ½ for every period-2 configuration whose pair windows lie in the 182 classes X** = G⁺ + the 47 outside classes that carried half of the outside dual mass in `222` (`X47sreps`).
The first closed sector found by splitting states, and with 47 classes outside the 165. (propext, Classical.choice, Quot.sound; peak 10.7 GB a block, not in the root import.)

**Lean, the 212 classes** (2026-12-26, units `283`–`285`). `StripRegular.U212_sector_density_half`: **density ≤ ½ for every period-2 configuration whose pair windows lie in X or in the 165-class sector, mixed or not** (212 classes; it contains both sector theorems above). All 359 block files, the top modules and the
sector form built, standard axioms (propext, Classical.choice, Quot.sound); statement and logs in `results/lean-all-U212`, not in the root import.

**Lean, more outside bounds** (2026-12-14/15, coupled depth-0 certificates, standard axioms, in the
root import): `period2_density_NoG_of_no_classes` — **no window in G (the 134 ground-state classes) ⇒
density ≤ 21/43**; `period2_density_Not69_of_no_classes` — **no window in the 69 ⇒ density ≤ ½**.

**Exact, computer-assisted, Lean pending.** Each has a rational certificate confirmed by an
independent integer Bellman–Ford check.

| statement | certificate | Lean |
|---|---|---|
| **the ground states of the 165 sector are exactly G**: density ≤ ½ − f/2000 in the 165 sector, f the frequency of the 31 charged classes; each of the 134 classes of G has an explicit density-½ oscillator | bonus certificate, K = 3.76 M (unit `112`); checks: eps3 exact and `implicit_bf` (unit `154`, 34.7 GB) | F.1″ |
| **the 69's coupled cascade at depth 4**: η = 0 on the 69's own windows (a skeleton that stays sound when it reads any window) | unit `161` (56 M cycle rows, exact in the first round); `implicit_bf` CERTIFIED (151 sweeps, 2026-12-15) | the cascade is sound by `sound_total`; export not run |
| **one-defect theorem**: for each of the 2 938 classes c outside the 165, density ≤ ½ for every configuration with windows in the 165 ∪ {c} | the depth-3 cycle filter, core reduction [BS] and the 165 certificate | B.8 |
| **every period-2 configuration has phase-averaged density ≤ ½ + 2247/2²¹ = 0.501071453** (2026-12-25) | states split where the dual breaks flip invariance, × split D_6, on all 3 103 classes at depth 1 (unit `268`: 80 086 739 edge orbits in integers, CERTIFIED by the independent checker) | **kernel-checked in Lean** (unit `269`: export, 33 shards, 912 block files; unit `271`: every module built, 58 min with 48 jobs on local disk, standard axioms) |
| every period-2 configuration has phase-averaged density ≤ ½ + 72927/2²⁴ = 0.504346788 (2026-12-24) | the 69's coupled cascade × split D_6 × memory 6:3:j on all 3 103 classes at depth 3 (unit `196`: exact maximum cycle mean, potential check on 1.5·10⁸ cycle edges; `implicit_bf` CERTIFIED in unit `200`) | **kernel-checked in Lean** (unit `200`: export, 15 shards, 394 block files; unit `205`: every module built, 3.9 h with 24 jobs, standard axioms) |
| **the X sector** (2026-12-25): density ≤ ½ for every period-2 configuration with all pair windows in X = G⁺ + 47 outside classes (182 classes; none of the 47 is in the 165, and 30 of the 165 are not in X) | exact η = 0, table of 825 517 states from the split loop with letters (`hpc/tools/mixl.sh`, round 38); CERTIFIED by the independent checker (23 021 654 step edges); `results/strip-X47-letters-exact` | **kernel-checked in Lean** (2026-12-26: export unit `279`, 16 shards, 309 block files; unit `280`, every module built, about 3.5 h with 4 jobs, standard axioms): `StripRegular.X47s_sector_density_half`. The chosen forbidden words needed no new theorem: `SimCert` and `ProdCert`, chained over one, two and three rows |
| **X ∪ the 165** (2026-12-26): density ≤ ½ for every period-2 configuration with all pair windows in these 212 classes; contains both closed sectors and the configurations that mix them | exact η = 0 with X's own table, no new state; CERTIFIED by the independent checker (31 987 900 step edges, 92 sweeps); `results/strip-X47-union-165-exact` | **kernel-checked in Lean** (2026-12-26: export unit `283`, 359 block files; unit `284`, every module built, in a session with 3 to 4 jobs; sector form unit `285`; standard axioms): `StripRegular.U212_sector_density_half` |
| **379 classes** (2026-12-26): density ≤ ½ for every period-2 configuration with all pair windows in G⁺ + 216 outside classes ∪ the 165; contains the 212 classes above | exact η = 0, table of 1 193 761 states from the letters loop started at X's table (round 8; lean sweep and `hpc/tools/exact_fast.sh`, every one of 80 459 813 edge orbits in integers); CERTIFIED by the independent checker (36 542 083 vertices, 274 571 444 step edges, 98 sweeps); `results/strip-X216-union-165-exact` | not exported: about 8 times the size of `284`. A smaller closed table comes first (item 14 (f)) |
| κ₆₉(0x09d4e) = ½ | bonus certificate at depth 5, plus a genuine 10 × 10 oscillator | — |

**Exact computations** (complete enumerations; not in Lean).

- Density ≤ 1/2, and the window classes on density-1/2 cycles, for vertical periods ≤ 10, every
  translation family with |a| + |b| ≤ 12, and tori ≤ 50 cells. The allowed set grew base → A1 → A2
  → **A3** and is closed at every scale enumerated. Class `0x09d4e` is the one candidate for an A4.
- Coupled thin LP, A3 sector: 137/272, 351/697, 1105/2199 at 3×7–3×9 (exact), 0.502022 and 0.501292
  at 3×10–3×11, 0.501292 again at 3×12 (flat).
- **HB for period 2** holds on all tori ≤ 56 cells (unit `72`, 2026-12-10: all 144 lattices with
  49–56 cells UNSAT), every box ≤ 8×8, 657 harvested ground states, exactly for vertical
  periods 3–8, and in strips of width ≤ 5. Patch dominance M_P2(n) = M_SL(n) for n ≤ 10.
- **Open strips**: λ(w) = 1 for w = 3–6 on all windows and w = 3–12 on A3; on the 69 classes λ = 1 at
  odd w ≤ 11. Every η = 0 sector certificate also proves bounded strip excess on its sector
  [SR cor:bounded].

**Structure of the equality cases and ground states.** Finite tight sets are rotor-free; the
density-1/2 configurations have entropy ≥ log 2/28 per cell; the Coulomb-gauge field is bounded on
random ground states but linear flows fail by capacity; repair paths of length ≤ 3 suffice on all
tested tori (details in the archived roadmaps).

**Negative results.** The window barrier (no bounded-window certificate reaches 1/2); H1 false;
phase-wise HB false; torus SAT with a global count failed its controls; max-plus skeletons with
intertwiners give no gain (M.2).

## 3. Where the main line stands

### 3.0 The cascade on all windows (2026-12-24)

One LP per skeleton: the least η such that χ − η has a coupled certificate on all 3 103 classes. η = 0 is the
conjecture. The skeleton is the 69's cascade of depth d (total, so sound on every window), times sound
pruning D_w (row-pair words with no admissible row above or below), times memory of the last restart.

| windows read | depth 1 | depth 2 | depth 3 | depth 4 |
|---|---|---|---|---|
| the 69 (own value; depth 3: no pruning / D_6) | 2/145 = 0.0137931 | 0.0109409 | 0.0032973 / 0.0032255 | **0** (exact, unit `161`) |
| the sea of G's 68 core classes inside G's product (D_5, D_5, D_6; depth 4 D_6) | 2/145 | 0.0109290 | **0.0024721** | **0** (exact, unit `212`) |
| the sea of the 69 inside the all-window product (D_6) | – | – | **0.0032835** | **0** (exact, unit `213`) |
| G (134 classes), best | 0.0138237 | 0.0109289 | **0.0037372** (D_6 × 6:3:run1) | ≈ 0.0004–0.0007 (D_6 × 6:1:none, not converged) |
| all 3 103, best | 0.0166251 (X207 product) | 0.0114569 (D_6) | **0.0078399** (D_7 × 6:3:j) | no value; no η = 0 point in units `163`, `180` |

With **G⁺'s cascade** as the skeleton (135 classes = G + `0x09d4e`) and the **domino coupling** (section 4f, 2026-12-24):

| windows read | depth 1 (D_5) | depth 2 (D_6) | depth 3 (D_6) | depth 4 (D_6) |
|---|---|---|---|---|
| the 69 | 0.0133779 | 0.0087703 | 0.0024491 | – |
| G⁺ | 0.0133779 | 0.0088067 | 0.0026330 | **0** (floating, 10⁻⁹; window coupling suffices; unit `221`) |
| the sea of G⁺ inside the all-window product | – | – | – | **0** (floating, 5·10⁻¹⁰; window coupling; unit `225`) |
| all 3 103 | **0.0133780** | 0.0095037–0.0095179 | – | – |
| all 3 103, window coupling, D_6 at every depth | 0.0133762 | 0.01018 | 0.00833–0.00838 | 2.2·10⁹ rows (folded), unit `233` not submitted |
| all 3 103, window coupling, cascade of **X** = G⁺ + 47 outside classes | – | **0.00923–0.0093** | unit `238` | ≈ 6·10⁹ rows |

At depth 1 the all-window problem is the core's problem. With G⁺'s cascade that ends there: the excess over G⁺ is 0.0007–0.0009 at
depth 2 and **0.005 at depth 3**, because every outside window restarts all runs. **A cascade that also covers the outside classes used
most removes it at depth 2** (last row). Whether it does at depth 3 is the open question of the day (unit `238`). At depth 4 G⁺ costs nothing, even inside the all-window product, so there again only strips that
read outside windows again and again are left. **Neither depth-4 zero is certified yet.** What an outside window can pay for
(unit `226`, depth 1): at η = 0.0133782, χ + μ·[window outside G⁺] still has a certificate for μ = 0.0226, at η = 0.02 for μ = 0.0461.

Three facts shape the plan (they were found with the 69's cascade, the upper table).
1. **The background is not free, and it depends on what surrounds it.** A strip that reads only core windows can
   carry two run states whose pasts do not fit together, because an outside burst separated them earlier
   ([SG def:sea]). The price at depth 3 is 0.0033 inside the all-window product, against 0.0032255 for the 69
   read alone. No memory can lower it. **At depth 4 it is exactly 0, also inside the all-window product** (unit `213`: an exact
   certificate for all 835 core windows). So the 69 with D_6 stay the core, and what is left at depth 4 comes only from strips that
   read outside windows again and again.
2. **What is left at depth 3 on all windows is mostly bursts**: 0.0078 against a sea of 0.0033 or less.
   Pruning is nearly saturated (D_6 → D_7: 0.0098 → 0.0086, at 2× the size); memory takes 0.0007–0.0009 more.
3. **η measures dilution as well as progress.** The better measure is the excess per outside window
   ([SG thm:slope]): about +0.05 in the LP, at best −0.05 on the genuine tori searched so far.

### 3.0a All periods: pairs (x, F(x)) with a coupling in time (2026-12-26)

**Idea.** The strip inequality never uses F(F(x)) = x; only the exchange of the two generations did. Drop both, keep the windows of all pairs (x, F(x)) (94 592 instead of 44 919), and add ψ(3 × 3 block of x) − ψ(block of F(x)):
over the generations of an oscillator of *any* period it sums to 0. **η = 0 there is the full conjecture `oscillator_density`**, not only period 2.

| piece | state |
|---|---|
| soundness in Lean | ☑ `GolDensity/StripTimed.lean`: `TabCert2C.density_timed`, every period, standard axioms, no closure or symmetry hypothesis |
| LP, large solver, growth loop | ☑ `ALL_PERIODS=1`; `hpc/tools/timeloop.sh`, `timeloop2.sh` |
| exact stage, independent checker | ☑ (field `psi`; the checker has its own window list; damaged certificates are refused) |
| bounds | ☑ ψ on 3 × 3 blocks: η ≤ 0.011826596, density ≤ 0.505913298 (`results/strip-all-periods-r5-bound/`); **on 3 × 4 blocks: η ≤ 0.008756569, density ≤ 0.504378284** (`results/strip-all-periods-w4-r9-bound/`), solved to convergence ≤ 0.504248291 (`results/strip-all-periods-Osc3/`); **on 3 × 5 blocks: η ≤ 0.005541921, density ≤ 0.502770960** (`results/strip-all-periods-Osc5/`, 2026-12-27) |
| Lean export | ☑ written (`strip_lean_export3.py`, total tables, no orbit folding); ◐ first kernel checks |
| wider coupling in time, ψ on 3 × w blocks (`TIME_WIDTH=w`) | ☑ GPU solver (free if the states know w − 1 letters), exact stage, independent checker, soundness in Lean (`GolDensity/StripTimedWide.lean`: `TabCert2W.density_timedW`, standard axioms) and Lean exporter |
| is ψ on 3 × 3 blocks enough? | open. No obstruction on tori up to 4 × 6 (complete) and by search at 12 × 12: mixtures with stationary block frequencies stay at density ½. If one above ½ exists, ψ needs larger blocks and no memory helps |

**What drives the value.** The same thing as for period 2: memory where the dual asks for it. Giving *every* state a fourth letter first costs 27 times the rows (36.5 M rows at 0.0142–0.0148, then only 0.0103–0.0105 at 281 M). Splitting only where the dual breaks the flip (`timeloop2.sh`, `LSCHED=0:0`, `GROW=0.25`) reads 0.01745 at 1.72 M rows, 0.01505 at 2.18 M, 0.0137–0.0138 at 2.75 M, 0.0125 at 5.5 M.
Not the cause: missing pruning (the complete pruning for these pairs is an automaton of 4 972 states, `strip_time_ext.py`, and gains little), or the period-2 part (a period-2 table with 0.0040 reads 0.010–0.012 here).

**The coupling in time is the bottleneck** (2026-12-26, evening). In the dual of round 13 (η 0.0112) x and F(x) agree on 3 × 3 blocks, as asked, and differ by 6 % on 3 × 4 and by 13 % on 3 × 5 blocks. With ψ on 3 × 4 blocks (no new rows) the same table falls from 0.0120 to 0.0107, as much as five times the rows gave before.
The loop with it (`allT`): 0.01028 at 10.9 M rows, 0.00998 at 13.8 M, 0.00971 at 17.4 M, 0.0094 at 21.9 M: exponent about 0.12 (0.08 before; period 2 at the same stage 0.24, later 0.4–0.5). Its dual breaks the flip by only 0.001 (Σ D²/P), but time by 0.07 on 3 × 5 and 0.19 on 3 × 6 blocks. A fourth letter for all states with ψ on 3 × 5 blocks: 0.0089–0.0091 at 51 M rows, against 0.0096 with 3 × 4 blocks on that table; no better per row than the splits.

**Does it reach 0? Nothing shows it, and more rows alone will not do it** (2026-12-26, 20:00). Converged values with 3 × 4 blocks: 0.01027 at 10.9 M rows, 0.00946 at 21.9 M, 0.00904 at about 35 M, 0.00848 at 69.8 M. The period-2 table 12 with all windows and 3 × 5 blocks (620 M rows) reads 0.0066–0.0073 after 30 000 iterations.
That is rows^−0.1 over the last factor of nine. Period 2 fell like rows^−0.33 at the same values (0.0088 at 1.67 M, 0.0075 at 2.66 M) and faster later. The earlier estimate of 7–8·10⁹ rows assumed period 2's law and is **withdrawn**: at rows^−0.1 no machine gets there. An H200 run on this formulation is not worth its hours; the gate (exponent at least 0.4 near 0.005) is not met.
The defect sits in time, on blocks wider than the coupled ones, spread evenly over the contexts. So either x and F(x) must be tied together over whole rows without paying for memory (as the swap does for period 2), or ψ of bounded width has a gap that no memory closes. The torus search has not found such a gap.
A third generation is **untested** where it could matter: windows (x, F(x), F(F(x))) give 0.0323 without memory (`search/strip_three_generations.py`), the same as pairs, but that is 1/31, the value of period 2 itself, which every version contains. (Corrected 2026-12-26, 22:00; this line said that it does not help.)

**The tie must widen with the windows and the table** (2026-12-27). The paragraph above holds for a tie of *fixed* width. Splitting the value into the part period 2 has on the same table and the rest (places where F(F(x)) ≠ x) shows which is short: memory lowers the first, a wider tie the second. All values in this table are floating point unless marked.

| windows | tie | value |
|---|---|---|
| 9 066 (90 % of the dual's mass) | 3 × 5 | **0, exact, independent checker CERTIFIED** at 20.1 M rows (`results/strip-time-sector-near90-exact/`); with merging already at 11.0 M |
| 13 881 (99 %) | 3 × 5 | 0.0045 at 35.6 M rows, 0.0041 at 49.2 M, 0.0035 at 70.9 M, 0.0029–0.0030 at 103 M; 60 % of it outside period 2 |
| 13 881, one table of 110.8 M rows | 3 × 5 against 3 × 6 | 0.0029–0.0031 against **0.0012–0.0019** |
| 13 881, loop `m99w6` | 3 × 6 | 0.0010–0.0014 at 146 M rows, 0.0008–0.0010 at 180 M, 0.0005–0.0007 at 225 M, 0.0002–0.0005 at 281 M, 0.0001–0.0003 at 346 M, −0.000004 to 0.00012 at 426 M, **0 at 529 M: exact, and certified by the independent checker** (round 7, `results/strip-time-sector-m99-exact`). These windows hold 9 179 of the 44 919 of period 2 and 4 702 others |
| all 94 592 | 3 × 4 | 0.0085 at 69.8 M rows |
| all 94 592 | 3 × 5 | 0.0070 at 174 M rows, 0.0065 at 210 M, 0.0061 at 253 M, 0.0058 at 321 M, 0.0056 at 407 M: stalls |
| all 94 592 | 3 × 6 | first table: 1.36 M states, five letters each, **2.66·10⁹ rows** (not solved: too large for the session's card) |

A tie on 3 × w blocks costs no rows itself, but every state must know w − 1 letters, about 2.5 to 3 times the rows a letter. On the same table all periods need about 8 times the rows of period 2, which closed at 558 M: the table that brings the 13 881 windows to 0.0002–0.0005 at 281 M rows has 4.85·10⁹ rows on all windows. The table that brings them to 0 (round 7), merged with the tie's letters kept, has 4.65·10⁹. Expect 5·10⁹ or more for value 0 there, if it is reached at all. **Nothing shows yet that it is**: the certified sector says nothing about the other windows.

**Where it can run.** 17 bytes a row on the GPU (5 with `ROWGEN`, plus 17 for each nearly tight row), about 18 bytes a row of main memory (57 in the merge step before 2026-12-27). The first table with 3 × 6 blocks needs 51 GB: a card with 80 GB or more. Great Lakes has RTX PRO 6000 cards with 96 GB (`gpu-rtx6000`, 5·10⁹ rows; long queue), the other cluster H200s with 141 GB. `hpc/submit.py --gpu-partition --gpu-gres --torch` choose them.

**A tie that is wide only where it pays** (measured 2026-12-27, not built). On one table of the 13 881 windows, 80 % of what 3 × 6 blocks gain over 3 × 5 comes from extending 716 of the 2 176 contexts of four columns. On all windows, contexts chosen by gain per row give 22 % of the gain at 0.53·10⁹ rows, 53 % at 1.0·10⁹, 81 % at 1.7·10⁹, all of it at 2.66·10⁹. That is an estimate from one dual, and a saving of about 1.5 at best. **Bounds in place of the tie for states that know fewer columns** were built and tried (`TIME_BOUNDS=1`): no gain, the dual moves to the states that do not enforce it.

**Standing of this route** (2026-12-27). It gives good bounds (0.502770960 exact, a Lean check of it is feasible) but is not on the way to 0 for all windows: 36 % more windows cost three times the rows, and all windows are five times as many again. More memory with a tie on 3 × w blocks is therefore not the plan for the full conjecture any more; it needs a tie between x and F(x) stronger than blocks of bounded width, as the exchange x ↔ F(x) is for period 2, or fewer windows.

**A stronger link between a pattern and its next generation: the third generation** (2026-12-27, first tests, floating point, no memory). Two ideas were tried on small LPs (`search/strip_soft_swap.py`, `search/strip_three_generations.py`):
- *Soft exchange.* If F(F(x)) = x on a block, the pair there one generation later is the exchanged one. So for every pair word u on a block: freq(u) ≤ freq(swap u) + freq(u and F(F(x)) ≠ x somewhere on the block). True for every oscillator, costs no rows, but **does not help**: where a gap is left (0.0040 on 3 × 4 windows), 7 % of the cells have F(F(x)) ≠ x, which leaves the inequality slack; the value moves by 1 % at most, within the solver's tolerance.
- *Three generations.* Windows (x, F(x), F(F(x))), law invariant under shifts, (x, F(x)) and (F(x), F(F(x))) equal in law on the block. On four window sets where period 2 closes on 3 × 3 windows but two generations leave 0.0071, 0.0088, 0.0064, 0.0039, **three generations give 0 on the same 12 000 to 20 000 windows, without wider blocks**.
- *All windows of such a set* (set 2, 94 440 windows, 18.9 M triples): about 0 (−0.0010 to 0.0018, solver not fully converged) where two generations leave 0.0088.
- *How much of the third generation neighbours must share.* One bit ("F(F(x)) = x on the shared block"): nearly nothing (0.0084 of 0.0088). Where F(F(x)) differs from x, if at one cell at most: 0 on 12 000 windows, but 0.0018, 0.0032, 0.00005 on 24 000. At two cells at most: 0 on 24 000 (all three sets tried). In window types on 12 007 windows: pairs 12 007; with at most one defect 27 070, with two 67 323; all triples 354 404; for comparison pairs on 3 × 4 blocks 53 275.

What this does not show: with two generations, 3 × 4 windows also give 0 on the sets of 12 000 to 24 000 windows, and on one of 65 000, and nothing is known yet about strips with memory. So the third generation is a strong link; whether it is cheaper than more width is open.

**Next step for it.** Letters (x, F(x), defect), the defect F(F(x)) xor x kept exactly up to two cells, and states that forget their past at a larger defect. Test: a sector where the strips of two generations stall while period 2 closes; first on 3 × 4 and 3 × 5 windows with `strip_three_generations.py`, then in the strip programme. It needs a tie of (x, F(x)) with (F(x), F(F(x))) on words where the defect is known, so both the solver and the soundness theorem in Lean would need an extension.

**Next.** (a) Unit `292`: the loop on all windows with 3 × 6 blocks. It makes its own start: the table of the last five letters (1.02·10⁹ rows), then a table that refines it (1.99·10⁹), then splits where the dual asks for it. (b) How the rows for value 0 grow with the window set: 13 881 windows need about 0.5·10⁹ (closed, exact); 18 899 windows read 0.0033–0.0036 at 164 M rows and 0.0011–0.0013 at 455 M after four targeted rounds (loop `m995t`): three times the rows of the smaller set at the same value, so 1.5–2·10⁹ for 0; 31 154 windows read 0.0041–0.0047 at 360 M. The memory has to be chosen on the windows it is for: the table that closes the 13 881 leaves 0.002–0.003 on the 18 899. (c) Lean: unit `290` done (≤ 0.504732072); `291` (≤ 0.504248291) is superseded by the bound 0.502770960: its Lean form `Osc5` is written, units `293`, `294a`–`294h`, `294` check it. The soundness theorem for the tie on wider blocks is there (`StripTimedWide.lean`); for a certificate on all windows the size is the open question.

### 3.1 The sector and the plane (2026-12-13)

**The sector is done; the plane is the problem.**

- **The sector.** A3 (162 classes) and the 165 (A3 + 019ad, 02699, 08fa3) have exact η = 0 certificates
  at depth 4 × AC{5555, aaaa} (units `96`, `103`). Each was a three-phase first-order solve on one H200
  in about 2.5 h, over 1.05·10⁹ cycle edges. The Lean export of the 165 is units `104`–`107`. How A3
  was closed (class groups, skeleton growth, the 0db6d word automaton) is in the research log,
  2026-12-09 to 12-11.
- **One defect at a time is harmless.** Next to the 165, no outside class reads a cycle edge at
  depth 3, which with core reduction gives the one-defect theorem (section 4c). Defects cooperate in
  families: 26 minimal families keep cycle edges at depth 3, and 9 of the first 10 still do at depth 4
  (unit `109`).
- **The classes outside the 165 are of three kinds** (section 4c): sieved classes, walls next to the
  sector (the families), and outside phases.
  - **Outside phases are certified below ½**: every configuration with no window in the 165 has
    density ≤ ½ − 1/86. This is an exact coupled certificate at depth 0 (B.2); the densest such phase
    found has density 9/20 (8 × 10 torus).
  - **The walls are the open part**: their costs κ (B.6: units `111`, `113`–`120`), and a gluing
    argument that combines the sector certificate, the outside certificate and the wall costs into a
    bound for every configuration.
- **Size is the constraint, not mathematics.**
  - The 165 at depth 4 is 1.5·10⁹ product edges. The full window set already has 2.9·10⁸ at depth 1,
    up direction only.
  - A joint certificate on the full set at the sector's depth is out of reach. So are the tiered
    skeletons that keep a deep tier on the sector only: F.2 is 33× and B.5 133× the plain product.
  - So the plan certifies the sector, the outside and the walls separately, then glues them.
  - **But a cut costs 1–3 per row it crosses** (B.11, 2026-12-13). The skeleton needs a median 10
    letters to forget a restart at depth 4, and some periodic rows never do; there the cost grows
    with the run. Walls pay only 0.05–0.1 per unit length. So walls, junctions and the sector between
    nearby walls go into joint certificates on 165 ∪ U (U the cooperating outside classes). Cuts are
    made only inside thick outside phases, under a gauge condition still to test. The size of the
    depth-4 joint core of 165 ∪ (the `109` survivors) is now the deciding number.
  - **The block lemma (2026-12-13) removes gluing outright.** Restart every row pair's run at the
    columns of a fixed grid of spacing M, all rows at once. Then each strip in a block is a plain-product
    path, at cost C′ per strip per block (n²C′/M in an n × n box). A row pair whose run dies inside a
    block is dropped from that block's vertical chain, at cost O(M). Deaths need windows outside the
    final core, and iterated core counting bounds those by B per strip, so there are O(n) deaths. So
    density ≤ ½ + η + C′/M + O(M/n) → ½ + η. **The plane needs only the plain certificate with η = 0
    on the final iterated core** (with coupling). Restart-on-death runs are used only in the counting
    rounds, which are combinatorial and rigorous through the simulation lemma. No restart-tolerant
    LP is needed, so the depth-4 restart fake (B.13) does not matter. What remains is size: the final
    core of W (unit `110` is round 1, `121` the iteration). The analytic half is in Lean
    (`GolDensity/StripDefects.lean`).
  - **The final LP does not split.** On the 160-class proxy at depth 4, 98.6 % of the cycle edges
    form one block coupled through shared φ entries, phases included (`search/strip_phi_blocks.py`,
    `search/logs/strip_phi_blocks.log`). The 165 at depth 4 × AC{5555, aaaa} was K 3.8·10⁶ with
    1.07·10⁹ cycle edges: 2.4 h on one H200, with the build near 900 GB of host memory. The proxy's
    joint skeleton is 5× the 69's, so unit `122` may need a sharded product build. Its LP is
    small: eps3's tight set was 10⁵ rows of 5·10⁸.
  - **The 160-class proxy is certified (2026-12-13).** It is the iterated depth-4 core of the 69,
    the 468 neighbours of the 165 and the 29 SAT phase classes. Its exact certificate has η = 0 at
    depth 4: K 184 360, round 0, checked by an independent Bellman–Ford pass over all step edges
    (`results/local/S69p468ph_core160_d4_exact.npz`). With B.13, **every period-2 configuration
    whose windows lie in those 559 classes has density ≤ ½**. That set mixes the sector, its walls and
    four outside phases (computer-assisted; Lean would need 19 rank rounds and a 1.6·10⁶-vertex
    numbered certificate).
  - **W* is large (2026-12-13).** Every class of a doubly periodic period-2 configuration survives
    every core round. Torus SAT finds 1 827 of them so far (163 of the 165, 1 664 outside;
    `search/genuine_classes.py`, tori through 9 × 11 with shears), so W* ⊇ 1 827 classes, not the
    160–402 of the proxies. Skeletons
    grow 3–4× per depth on a tight core (the 160 proxy) but 25–30× on a looser one (the 402).
    So unit `122` is in reach only if W* is as tight as the 160 core. Unit `121` measures that and
    stops cleanly (`max_up`). Gluing does not come cheap either: potentials must use the skeleton
    state (letter-only φ: η = 3/49 at depth 4 on the 69), so certificates with different skeletons
    switch at about M·Δπ per block. On genuine rows, though, runs from different cut columns
    synchronize, so moving cuts cost O(1).
  - **Thin phase slabs are walls too.** A slab of outside phase of thickness t between sector regions
    pays μ·t per unit length, t/43 today and at most t/10 (the 9/20 phase), against 2(C + rη_W) ≈ 2–6
    for its two boundary bands. So slabs thinner than about 100–200 rows (20–60 even with μ = 1/10)
    must be read through as well. Since phases share classes with the sector's neighbours (2 of the 9
    classes of the 9/20 phase are among the 468; `search/logs/sector_avoiding_sat.log`), U then
    contains phase classes, and the joint set approaches core₄(W). By the block lemma that joint
    certificate on the final core is also all the plane needs; B.12 would only matter if that core is
    too large to certify.
- **Coupling** (rot, flip; B.3) costs nothing in soundness: averaging over D4 gives the finite form.
  It closes vertical fakes one depth early (0caed and 03512 at depth 4), and it is what makes the
  outside certificate negative. New certificates should be coupled; its Lean form is B.10.

**Costs.**
- Laptop (64 GB): a centre LP on `SCC_ONLY` rows with about 10⁵ skeleton states takes 1–12 h, and exact
  rounding 1–2 h.
- Lean: about 15 min and 20–25 GB per block, so a union of 10⁵ states takes 15–25 h of wall time.
- The 165 needed the cluster: one H200 for the solve, then units `104`–`107` for Lean (345 data shards,
  4 215 block files).

## 4. Evaluation of the [SR] guidance

**Its diagnosis is right.** Compute is the bottleneck, the work moved from depth to breadth, and
the A3 programme is finite with decidable outcomes at each step ([SR §6.3]). Its theory is sound
and useful. Lemma onT (optimal fakes and genuine ground states both live on the tight set T),
the stability inequality (a Peierls-type bound from every exact certificate), and the completeness
theorem (bounds converge; exact attainment is the finite-state conjecture). The "contact locus"
reading explains why rounding at the analytic centre works: the centre certificate is a separating
sub-action, its tight edges are exactly T.

**What we adopt, change or defer.**

| [SR] item | verdict | why |
|---|---|---|
| H.1 cluster for skeletons, centre LPs, Lean | **adopt, now** | the laptop's 64 GB without swap forces one Lean block and two LPs at a time. Caveats: we cannot submit ourselves (the user submits generated scripts); the centre LP cannot resume, so it needs one long job, not a chain of 4 h jobs; Lean on the cluster runs in the `lean` image, which unit `50` has not yet exercised. New kinds `lean-blocks` and `strip-union` (section 6) |
| Lean only for milestones | **adopt** | H (144) finishes locally (40/102 blocks on 2026-12-09); after that, the next kernel check is the A3 certificate, or an intermediate union only if A3 is more than a few weeks away |
| S.1 cutting planes around the carried-over φ | **adopt, after measuring locality** | the evidence cited (F: 0 of 46 001 φ moved; B2: 354 of 80 661) comes from the easy unions. On D, H and E1 the carry-over failed and we never measured how far it is from feasible. First measure the positive-cycle region of the carried-over φ on D2 and D (known answers). Then use a floating Kelley loop with batch cycle extraction, and round exactly on the active cycles with the existing `strip_g3_exact` (exact SoPlex is not installed). Stop if the cycle set exceeds 10⁵ without converging |
| S.2 seeded T̂ | **fold into S.1** | the rounding loop adds only the binding cycle per round (1–2 h each at K ≈ 10⁵), so a raw seed needs too many rounds. A seed is useful as the initial working set of S.1 |
| S.3 minimize the product skeleton | **measure now** | one day; decides whether compression is worth the LP test (running on D, H, H + 08e47, 2026-12-09) |
| S.4 pruning/memory split M × A | **defer until S.3 and S.5 report** | two weeks of work. It is the right tool if the blowup groups (08e47, 0c663 + C2) stay out of reach after S.1 and S.3 |
| S.5 0db6d at depth 5 | **adopt, top mathematical priority** | it is the only fake in A3 and the only place a mathematical obstruction could appear. Floating LP for the 69 classes + 0db6d at depth 5 running (2026-12-09) |
| S.6 final A3 certificate | after S.1, S.3, S.5 | on the cluster |
| T.1–T.4 (M.3) | **lower priority; cheap steps only** | M.3 does not affect the sector theorems. Do ρ_T (cheap), the T̂-restricted genuineness transfer [SR cor:Tsearch] when the C tool next needs work, and the stopping rule [SR §5.6]: depth-6 cycle-slack LP for a detour, or record it as open |
| F.1 defect spectrum κ_A(c) | **adopt as the next line, pilot first** | the right map for the full problem (a Peierls condition, [SR conj:peierls]). Pilot κ relative to the 69-class core for `0x09d4e` and the classes used by the unrestricted 3×7 LP (unit `22`) before a cluster job array over all 2 941 non-A3 classes |
| F.2 two-tier (reset) skeleton | after F.1 | — |
| F.3, L.3–L.6 (program search, neural discriminators, tropical fits, pressure smoothing) | defer | the exact pipeline does what they were meant to help with, at this scale |

**Corrections to [SR].** Union H (144) is certified and E1 is still running, so 18 classes remain,
not 28 (section 3). The A3 depth-sweep units (`87`: depth 3 timed out at a floating η of 0.0057)
and the `strip-cegar` units are superseded by class addition (section 6).

**[SR q:spectrum] and [SR conj:peierls], answered in part (2026-12-12).**
- `0x09d4e` is not a zero-cost class. κ₆₉ = ½ exactly at depth 5: an exact certificate gives the lower
  bound, and a checked 10 × 10 oscillator gives the upper bound. It has no tight edge against the 165 at
  depth 4 × AC.
- The conjecture names the wrong zero set. A3 is not the ground-state set:
  - 28 of its classes never occur at density ½. These are the 27 static or complementary fillers of
    `base` and `0x09d4e`.
  - The ground-state classes of the sector are G = 134 of the 165, each with an explicit oscillator.
- The right statement charges every window outside G: χ + κ₀·1[window ∉ G]. **Inside the sector it
  holds with κ₀ = 1/1000** (unit `112`, 2026-12-13: exact η = 0 at depth 4 × AC{5555, aaaa}, round 0).
  Every configuration with windows in the 165 has density ≤ ½ − f/2000, f the frequency of the 31
  classes outside G. So G = 134 is the sector's ground-state set, rigorously (computer-assisted;
  independent check: unit `153`).

**Will it converge?** [SR §6] answers in three layers, and we accept them. **Within A3** the work is
finite: each group of classes ends in a carry-over, a new exact certificate, or a decoded fake to
test for genuineness. **In general** the bounds provably converge, but a proof needs η = 0 exactly
(the finite-state conjecture). **Beyond A3** class-by-class growth does not scale to 3 103 classes;
the two-tier certificate with a defect spectrum is the proposed organizing idea. The signals of
non-convergence are in [SR tab:signals]. The important one is **fakes that keep growing**, as opposed
to skeleton sizes that keep growing. So far only skeleton sizes grow.

## 4b. Evaluation of the structure note [ST] (2026-12-11)

[ST] = `paper/period2_06_structure_roadmap/period2_structure_roadmap.tex` (written against `d0d72d7`).
Its frame is right: after `SCC_ONLY` and `SYM` the binding constraint is the size of the final A3 LP.
LP time grows like rows^α with α ≈ 2 (D2 data), so every further exact reduction pays about its
square. Its geometry also explains the closed lines. η* is the height of the mean-cycle polytope Q on
the vertical axis (thm:height). Merging skeleton states projects Q, which is how S.3 manufactured a
fake (prop:liftproj). Refinement lifts Q.

| [ST] item | verdict | why / first step |
|---|---|---|
| X.2 bisimulation of the product graph (window-equivalent vertices, then forward/backward lumping); series reduction | **measure first** | the only reduction that touches the product graph itself and cannot create a fake: φ keeps every entry, only copies of h and duplicate rows go. Measured on D2 by `search/strip_bisim.py` (forward, backward, alternated; degree-one counts). Adopt if it removes ≥ 20 % of rows |
| X.5 stop the IPM when T is identified | **measure first** | one environment variable (`HIGHS_OPTS`). The exact solve and exact check guard correctness, so a looser stop can only cost a round. D2 baseline with the IPM log, then 10⁻⁶ and 10⁻⁵ |
| X.4 working-set centre LP (thm:workingset) | ✗ **tested 2026-12-10**: conj:inherit holds (99.2 % on H → I), but the generation converges slowly (§5, X.4) | the only item that attacks the 10⁶–10⁷-state LP directly. The test of conj:inherit (T(D2) against T(D), T(D) against T(H)) is cheap, because all three tight sets are known exactly |
| X.1 colour refinement (equitable partitions) | **measure after X.2** | strictly more general than `SYM`, and the centre survives it (thm:colour). The partition of a product graph built from a deterministic automaton is close to its bisimulation, so X.2 measures most of the effect first |
| X.3 gauge fixing on an arborescence | **cheap; try on D2** | the lineality of dimension K−1 is held only by the box ±10³. It may help IPM conditioning; it cannot change T. With `SYM` the residual gauge is the G-equivariant f |
| X.7 fake-guided partial minimization | **defer** | X.2 gets the safe part of minimization; X.7 only if X.2 is small |
| X.6 matrix-free IPM (Laplacian block preconditioner) | **defer** | only if S.6 still exceeds 48 h after X.1–X.5 |
| R.1 necklace test of 0db6d's fake | **rescope** | the decoded fake is *diffuse*: its 200 heaviest cycles carry 1.4 % of the dual mass (periods 5 and 8 lead only that list). Word statistics of a circulation depend on the cycle decomposition, so measure the fake's support |U|/K first. A localized refinement pays only if U is small |
| R.2 localized word refinement S ⋉_U A_w | **after R.1′** | the right construction if U is small (prop:localized); S.5 at depth 5 keeps running meanwhile |
| K.1 ratio-cycle triage for F.1 | **adopt when F.1 runs** | a lower bound on κ from the carried-over φ by one parametric cycle-mean computation; settles most classes without an LP |
| L.a level lemma; L.b orbit representatives; L.c margin-safe compression | **adopt for S.6 Lean** | L.a also proves `SCC_ONLY` sound inside Lean; L.b matches `SYM`. Start once the S.6 LP route is fixed |
| q:twosided two-sided potentials | low priority | the horizontal analogue of S.7, and S.7 failed |

## 4c. Evaluation of the beyond-sector note [BS] (2026-12-12)

[BS] = `paper/period2_07_beyond_sector_roadmap/period2_beyond_sector_roadmap.tex` (written against
`efee692`). Its diagnosis matches F.0 and F.2: what remains is a defect problem. Joint class addition
with a joint extension skeleton stops scaling because the skeleton's memory couples every class to every
other. We checked its proofs. Its task IDs collide with ours (T.\*, R.\*), so they are renamed B.\* in
section 5, with its ID in brackets.

**New and correct.**
- **The sieve and core reduction** [BS lem:rowsparse, prop:iterate, thm:corereduction].
  - A class read by no cycle edge of a sound product graph occurs at most M times in every row, and by
    rotation in every column. M is the number of edges off the cycles.
  - Iterating gives the core core_d(Y), with at most B off-core cells in every row and column.
  - If a set Z ⊇ core_d(Y) has an exact certificate, the sector theorem holds for Y. The proof runs
    the strip inequality on vertical strips of width w and skips the boundedly many rows near off-core
    cells. The loss is O(w³B) per strip, which vanishes as n → ∞ and then w → ∞.
  - This is the rigorous form of our "frequency 0" filters (`strip_cycle_filter.py`,
    `strip_family_filter.py`): it turns them into density statements.
- **Consequence, the one-defect theorem.** For every class c outside the 165, every period-2
  configuration with all windows in the 165 ∪ {c} has density at most ½.
  - It follows from the depth-3 filter (no outside class on a cycle with the 165) and the exact 165
    certificate.
  - Every family that unit `109` drops at depth 4 is settled the same way; so far, 08b77 + 0ab15.
  - It is computer-assisted (Python cycle computations plus the exact certificate). Lean is B.8.
- **The excursion decomposition** [BS thm:excursion] is correct. With φ and h frozen on the sector
  part of a two-tier product, a full certificate exists if and only if the LP in the remaining
  variables is feasible.
- **The Peierls condition with zero set G** [BS conj:peierls, conj:alphabet] is our refinement of
  2026-12-12 (section 4). Inside the sector it holds (unit `112`, κ₀ = 1/1000).

**Corrections.**
- **Symmetrization is our coupling.**
  - Since 2026-12-03 we have had `strips.solve(couple=...)` with rotation, flip and swap tables,
    argued sound in the archived roadmap.
  - At shallow depth it gained little: on the 69 at depth 1, 1/68 → 2/145 (6 %); on A3 at depth 1,
    0.01494 → 0.01342 (10 %).
  - It was never run at depths 3–4, because the arrays pipeline (`solve_arrays`, `strip_group_cert`) is
    uncoupled.
  - [BS]'s dual reading is new: a coupled fake must have D4-invariant window statistics. The
    "vertical" fakes of 0caed and 03512 (horizontal bands that fail vertically) may not.
  - **Result (B.3, 2026-12-12)**: coupling closes the vertical fakes of 0caed and 03512 at depth 4 (η
    2.26·10⁻⁴ and 2.97·10⁻⁴ → 0; both needed depth 5 uncoupled), but not the sector's own fakes at depth 3 (the 69 at (3, 3):
    1/179 → 0.0038). It moves the full set's depth-0 floor from 1/11 to 1/31 and makes the
    outside-only set negative (+1/13 → −0.0237).
  - **Why coupling acts on vertical walls.** In a coupled certificate the excess of a window can be
    moved, through g_T, to the rotated frame. A vertical wall, which a horizontal strip crosses once per
    row at the price of the open-strip end terms (λ ≈ 1 per row, [BS §6.3]), is a horizontal wall in the
    rotated frame, where it is read along its length by cycles. This is the mechanism that closed 0caed
    and 03512. It is also the remedy for the cost of vertical walls in any frozen or excursion form:
    such certificates should be coupled.
  - Gains on the 69 grow with depth: 6 % (1), 16 % (2), 32 % (3, 3), 54 % ((4, 3): 0.0036023 →
    0.0016599). None reaches 0 before (4, 4), where the plain LP is already exact.
  - So [BS conj:symdepth] was a cheap test (B.3). Past gains made a full depth step unlikely, though:
    at (3, 3) the plain η is 1/179.
- **Defects are not always thin.** [BS conj:thin] is false as stated.
  - By brute force over small tori (2026-12-12), 80 period-2 configurations on the 4 × 4 torus, 96 on
    4 × 6 and 90 on 5 × 6 have no window in the 165 (densest: 0.267).
  - One 4 × 4 oscillator uses six classes (0x44, 0x609, 0x621, 0x144e, 0x2446, 0x3894). None of them is
    among the 468 depth-0 candidates.
  - So core_d(W) \ Y⋆ contains whole periodic phases, and its defect-only product has cycles at every
    depth.
  - The classes outside the 165 are of three kinds:
    - (a) sieved: off the core;
    - (b) walls next to the sector: the cooperating families. These are thin, by the η = −1 result for
      the 239.
    - (c) outside phases: whole periodic phases with no window in the 165. They are not far below ½
      (SAT finds density 4/9 on the 6 × 6 torus and 9/20 on 8 × 10), but they are strictly below it: **every
      configuration with no window in the 165 has density at most ½ − 1/86** (exact coupled
      certificate at depth 0, B.2).
  - Kind (c) is charged at depth 0 with coupling, at 1/43 per cell in χ; kind (b) needs the defect costs.
- **The full-set core is the object a proof must certify.** This corrects F.0's "wrong object".
  - By core reduction, a certificate for any Z ⊇ core_d(W) proves the conjecture.
  - core_d(W) contains every class of every horizontally periodic configuration, of any density, so it
    is large. Unit `110` measures it at depth 1.
  - The 633-class analysis (F.0) found the walls (b) but not the outside phases (c): the 4 × 4 phase
    above uses none of the 468.
  - This answers [BS q:core]: classes that are off the cycles alone do come back with partners outside
    that list.
- **The k-defect hierarchy is rigorous only through a joint core.** The 2-defect theorem needs every
  pair. The families came from shortest cycles of the 633-class core, which is not exhaustive. A joint
  core of the full set (unit `110` at depth 1) covers every k at once.
- **The two-tier skeleton with reset.** F.2 measured the reset form with a pruning tier that runs
  everywhere, and it was 33× the plain product. [BS]'s pruning tier is *localized*:
  - It is idle in sector mode, so the sector part is P₀ itself and only excursions add vertices. That
    form is untested (B.5).
  - Its cost is structural. A reset forgets the sector state, so every crossing of a vertical wall pays
    the open-strip end terms, up to λ ≈ 1 per row [BS §6.3].
  - Walls cheaper than that cannot be certified with a frozen tier. The fallback is to unfreeze h₀ near
    the attachments.
  - **Measured (B.5): it fails on size before any LP.** On the 69 + 09d4e at depth 5 it is 133× the
    plain product (2.05·10⁸ edges), 4× F.2. Idle in sector mode, the pruning tier lets any letter follow
    any sector state.

**Also recorded.**
- HB on vertical strips predicts λ(w) ≤ 1, which is the measured open-strip value. This is a consistency
  check.
- The general theory of 2-D shifts of finite type (entropies computable only from above, ground-state
  sets nearly arbitrary) means progress rests on the structure measured here: a finite ground-state
  alphabet, thin walls, and positive defect costs.

## 4d. Evaluation of the W* note [WS] (2026-12-13)

[WS] = `paper/period2_08_wstar_roadmap/period2_wstar_roadmap.tex` (27 pp., written against `a6ccd3b`).
Its question: is the gauge strategy (cut the sector certificate at row-dependent columns and glue it to
the outside bound) the way forward, and how can one large certificate on W* be built under the memory
cap? We checked its proofs. Its task IDs (W.\*, E.\*, C.\*) do not collide with ours and are kept.

**Its answer, which we adopt.** The main line is **one plain certificate on the final core W*** (B.13,
the reduction already in Lean). The obstacle is size, not mathematics. Gluing is the **fallback**:
- Even with free cuts, an outside slab pays for its two interfaces only at thickness
  T₀* = 4rη_W/μ ≈ 28 [WS prop:threshold].
- So a glued proof still needs a joint certificate on every class that can come within about 30 rows
  of the sector.
- The triple product it needs is about 100× the plain product.

**New and correct.**
- **The cut price** [prop:cutcost]: our triple condition with half-slacks bounds the overlap mismatch
  of a row-dependent cut by a constant. What is left is the offset region, where a row pair is read by
  two different certificates (B.12).
- **Phase lemma** [lem:phase]. On a row of period p, runs from columns that agree mod p enter the
  same skeleton cycle, and their mismatch stays bounded even when that cycle has m > 1 phases. Drift
  needs phase splitting: runs from different residues settle into different cycles with different φ
  averages.
  - This corrects our delay idea (section 5, B.11): cuts need alignment mod p, not mod m·p.
  - Phase-aligned cuts cost O(p) each in periodic regions, with no gauge LP [cor:periodic].
  - On non-periodic rows the question is synchronization [conj:sync].
- **Grid gluing** [prop:grid]. Cuts on the block lemma's common grid make the triple condition
  automatic within one certificate. A switch between certificates needs only a *synchronized*
  interface condition, which is weaker than the pair condition. So horizontal interfaces are free, and
  vertical ones are what need row-dependent cuts.
- **Core sandwich** [prop:sandwich]: Gen ⊆ W*_∞ ⊆ Occ. The right inclusion is compactness through the
  extension skeleton. Deeper core rounds cost only SCCs, so depths 5–6 are affordable for rounds even
  where the certificate is not. Then certify W*₆ at depth 4.
- **Block-triangular structure** [prop:blocktri]. The product's SCCs lie in blocks of (skeleton-SCC,
  skeleton-SCC) pairs, and the LP couples blocks only through letter potentials. This explains why the
  final LP does not split. Everything except the LP solve (SCC, Bellman–Ford, exact check, pricing) can
  run block by block, out of core.
- **Memory model** [tab:memory]. eps3 uses 1.9·10⁵ B per state (unit 112). An implicit product, with
  transition tables, h, an index and SCC labels but no edge list, needs about 2.5·10³ B per state. That
  moves the 900 GB cap from K ≈ 4.7·10⁶ to K ≈ 3.6·10⁸.
- **Pricing without phase 1**: oracle row generation with Howard max-mean-cycle pricing on the implicit
  graph [proc:rowgen], and Dantzig–Wolfe cycle generation [prop:dw]. These are standard and fit eps3's
  phases 2–3 and exact rounding.

**Changed or sharpened.**
- **[conj:commoncause] is half automatic.** On a co-cyclic triple cycle the φ-mismatch sums to zero, so
  its gauge rows are implied by s ≥ 0 and never bind. Gauge dual mass can only sit on phase-split
  cycles. Our decode (2026-12-13) adds the substance:
  - 94 % of the gauge fake's dual mass is on plain strip rows, on the same classes as the restart fake
    (01bbd, 07278, 0dbe9, 03532, …).
  - The 6 % on gauge rows lies on short periodic rows of still live cells (letter 5, or a under the
    generation swap).

  The informative test is therefore the restart dual only (C.2), and the restart route is already
  closed.
- **E.1 and E.2 first, on data we have.** A streaming integer Bellman–Ford over an implicit product
  doubles as the independent check of units `103`/`112`. Unit `153` runs that check by numpy at 400 GB,
  and the implicit form should need about 20 GB. So the memory model is tested on a real certificate
  before anything is built on it.
- **W.3 and W.4 run locally now.** They are the cheapest tests that could change K(W*) by an order of
  magnitude:
  - W.3: coupled depth 3 plus words, from 25–30× growth per depth;
  - W.4: lift a depth-3 certificate and correct it sparsely, so the LP unknowns become small.
- **Unit 151 is a partial W.1.** It computes the iterated core of the 655 classes; unit 121 waits on 110.

**Deferred.** W.6 (proximity spectrum) and C.4 (interface LP) only if W.1 lands in the last branch. E.5
(cycle generation) only if the row-generated set outgrows a device. E.6 (Lean at scale) when K(W*) is
known. A verified external checker in the `cake_lpr` style is noted; `native_decide` is not acceptable.

## 4e. Evaluation of the cascade note [CA] (2026-12-16)

[CA] = `paper/period2_09_cascade_roadmap/period2_cascade_roadmap.tex` (24 pp., against `b2fc225`). Its
question: is "grow the core, or the depth, until the all-window cascade closes" a route, and if not, what
is? We checked its proofs. Its task IDs (D.\*, I.\*, Y.\*, V.\*) do not collide with ours and are kept.

**Its answer, which we adopt.** The cascade (total, sound everywhere, exact on its own windows at depth 4)
stays the backbone, with the coupled all-window LP on top. Growing the core or the depth is **not** a
route: every move so far buys ≤ 0.0012 of η per doubling of K, decaying, against the 0.002–0.0045 the
budget needs from depth 4, and class addition tends to joint extension on all windows, i.e. W* again.
Next: **decode the floor's fake, then add exactly the information that separates it**, screening each
candidate before building it.

**Correct, and new to us.**
- **Two monotonicities** [prop:base, prop:refine]: a larger base never lowers η; a product factor never
  raises it (a secondary cascade can only help; replacing the core is not a refinement).
- **Vertical gluing** [thm:glue]: a fake whose top and bottom row-pair processes are equal is the
  marginal of a translation-invariant period-2 measure (the Markov chain on row pairs with kernel
  "bottom given top"). Hence every positive fake is separated by some finite word statistic unless the
  conjecture fails [cor:sep]. [thm:exact] (word memory L_n gives η ↓ η_true) is our [SR thm:complete]
  with this construction made explicit.
- **Lift screening** [prop:screen] (a candidate factor that leaves the fake's lifted support balanced
  cannot help) and **forbidden-factor pruning** D_w [def:forbid, prop:forbid]: every row pair of a
  period-2 configuration has admissible rows above and below, so rejecting row-pair words with a
  width-w factor that has none is sound on all windows. This is the cheap part of the joint extension
  E_1(all) that a total cascade gives up.
- **Budget criterion** [prop:budget]: an efficiency per doubling, to turn units into decisions.
- **Pre-registered thresholds for unit `175`** (proxy G + X207, depth 1, against 0.0206798 and own 2/145):
  ≤ 0.0172 proceed to all windows at depth 2; ≤ 0.0190 screen the residual fake; above, close
  class-based cascades (single or secondary).

**Changed or sharpened by our first diagnostics** (2026-12-16, `search/strip_fake_diag.py` on the saved
depth-1 all-window dual of the 69's cascade, η = 0.020685; greedy cycles carry 99.9 % of its mass).
- **D.2 extension: the fake's cheap balancers are row pairs that cannot occur.** (Corrected 2026-12-16: a
  first version swapped the arguments of the downward test.) 23.8 % of the mass is on cycles whose top row
  pair has no admissible row above (16.7 %) or whose bottom pair has none below (17.9 %); 29.2 % with two
  rows. All of it is on mixed cycles (69 % of the mass); every pure-69 cycle extends. The non-extendable
  cycles contribute **−0.0061** to the mean (they are sparse balancers), the extendable ones +0.0268: pruning
  removes the cheap partners that let dense 69 strips balance their keys.
  - Width 3 does nothing (the fake puts no mass on the 1 090 windows D_3 forbids); least forbidden width of
    the non-extendable mass: 4: 0.077, 5: 0.076, 6: 0.051, 7–12: 0.034.
  - At depth 2 on the proxy with D_5 (η 0.012177): no mass is left at widths ≤ 5 (a consistency check), and
    15.9 % lies on non-extendable mixed cycles, least width 6 (0.102) to 12, contribution −0.0014.
  - The minimized automata are small (D_3 85, D_4 734, D_5 5 655 states; `search/strip_forbid.py`), and
    the product barely grows because a product vertex already holds two strip letters: on the proxy at
    depth 1, D_4 takes K 916 → 2 221 but cycle rows only 154 k → 162 k (+5 %). **So [CA]'s efficiency
    should be measured in product rows, not K**, for factors of this kind.
  - Values (coupled, the 69's cascade; own = the 69's windows, 2/145 at depth 1, 0.0109409 at depth 2):

    | depth, factors | proxy G + X207 | G's windows | own |
    |---|---|---|---|
    | 1, none | 0.0206798 | 0.0186657 | 2/145 |
    | 1, D_4 | 0.0193800 | – | 2/145 |
    | 1, D_5 | **1/54** | **1/54** | – |
    | 1, D_4 × stripe memory (last 4 letters over {5, a}) | 0.0163744 | – | – |
    | 1, D_5 × stripe memory | **0.0143029** | **0.0138237** | 2/145 (memory alone) |
    | 2, D_4 | 0.0150197 | – | – |
    | 2, D_5 | ≈ 0.012178 | 0.0109289 | – |

    (All windows without factors: 0.0206854 at depth 1, 0.0178313 at depth 2.) **With D_5 the outside
    classes cost nothing at depth 1**, and with the stripe memory as well 93 % of the depth-1 gap closes.
    On all windows both factors are nearly free (depth 3: 86.2 M product edges plain, 95.7 M with D_5,
    99.8 M with D_5 × the last six letters over {5, a}). The exact pipeline, its symmetry folding and
    `implicit_bf` take both factors (local test: G minus 69, own cascade × D_5 × memory, depth 3: exact η = 0,
    CERTIFIED).
- **D.1 depth profile: [CA conj:thinslab] fails as stated at depth 1.** 50 % of the fake's 69-window
  mass lies within 2d + 2 = 4 columns of a restart (either stream), but 41 % lies on runs with no restart
  within 20 columns: the period-10 pure-69 own fakes (χ = +0.2), still present at depth 1. Depth 1 mixes
  own fakes with mixing; the test that matters is at depths 2–3, where the own value is 0.0109 / 0.0033
  and the all value 0.0178 / 0.0171. Unit `178` saves those duals (with D_5).
- **D.3 separation.** sep₁ = sep₂ = sep₃ = 0 (as expected: balanced keys fix single letters, and the
  cascade run already determines recent letters, which is why block keys added nothing); the first
  separation is at n = 4–5 (sep₅ = 0.0065, total variation 0.21) on **stripe words over {5, a}**
  (`555a5`, `aaa5a`, `aaa55`): the letters of the 0db6d word fix AC{5555, aaaa} and of the depth-4 gauge
  fake. A 31-state memory of the last four letters over {5, a} is the I.2 candidate; it is queued on the
  proxy with D_4.

**Deferred.** Y.2 (domino coupling in tall strips) and Y.3 (Peierls dual on the proxy) until D and I
settle; I.3 (recency counters, scars) only if the depth-2/3 separation turns out to be death-conditioned;
I.5 (abstract joint extension) is the general form of D_w and is next if D_w helps but saturates.

## 4f. Evaluation of the sea-and-gas note [SG] (2026-12-24)

[SG] = `paper/period2_10_sea_gas_roadmap/period2_sea_gas_roadmap.tex` (29 pp., against `3d067c2`). Its question:
now that pruning and memory have turned the all-window problem into short bursts in a nearly solved background,
what should be measured, and what should be added? Its plan letters Q, N, U, O are new and kept.

**Adopted.**
- **Test the background where it is used** (the sea value, Q.1). η(T) ≤ η_sea(T in W) ≤ η(W) [SG eq:seabounds];
  memory cannot change the sea and D_w changes it only by making pairs of run states unreachable
  [SG cor:seainv]. So one cheap LP can rule out a whole family of depth-4 runs. This is now a **gate**: no
  depth-4 certificate attempt before its sea is 0.
- **Measure excess per outside window** (the defect slope Λ, Q.3): the conjecture at a skeleton ⇔ Λ ≤ 0, it is an
  LP of the same size, dilution cannot fool it, and each value is a theorem of a new kind (density above ½ needs
  outside windows in proportion). In use as `SLOPE_BASE=T.json SLOPE_M=M` (the truncated form, η + λ/M).
- **Count in product rows; sizes add** for D_w [SG prop:additive]. Vertical counters never help [SG
  prop:columns], and agreement on n-letter words bounds the excess only by about 1/n [SG thm:finiteglue]. So word
  separation (D.3, Y.1) is no longer used to choose factors.
- **Its decision rules**, applied to the units that had finished (stated before the outcomes were known):

  | unit | outcome | rule | action |
  |---|---|---|---|
  | `194` G, depth 4, 6:1:none | ≈ 0.0004–0.0007 (KKT 2.9·10⁻⁴, both bounds still rising) | 10⁻⁵ … 10⁻³ | compare with the sea at depth 4 (unit `201`); `199` is **not** submitted |
  | `195` parity | cancelled | any | – |
  | `196` all, depth 3, bound | exact, density ≤ 0.504346788 | as expected | exported (`200`), kernel check `205` |
  | `197` 6:3:run1 | 0.0037372 | below 0.0038 | N.1, and run1 memory at depth 4 (unit `204`) |
  | `198` D_7 | 0.0085543 | above 0.0085 | **stop widening the pruning**; N.4 is not started |

**Sharpened by our first runs (2026-12-24).**
- **G does not contain the core: `0x09d4e` is one of the 69 but not one of G's 134.** So every run on G's windows
  sees only 68 core classes, and "the sea inside G's product" is the sea of those 68 (827 of the 835 windows).
  G⁺ = G + `0x09d4e` contains the whole core. (Corrected 2026-12-24: an earlier version of this section compared the
  68 with the 69 and concluded that pruning lowers the core's own value to 0.0025. It does not.)
- **Own values at depth 3**: the 69 have 0.0032973 without pruning, 0.0032256 with D_5 and 0.0032255 with D_6. The
  sea of the 68 inside G's product is 0.0024721. So at depth 3 `0x09d4e` alone costs about 0.0008, and values on G are
  not comparable with values on all windows: the floor for G is at most 0.0025, for all windows it is 0.0032255.
- **The sea grows little when the core is embedded in all windows**: 0.0032255 → 0.0032835 at depth 3 with D_6. The gate
  for an all-window run is still the all-window sea. It costs little, because only the edges that read core windows
  have to be stored (`product_build … EMIT`).
- **U.3 is closed: the X207 cascade does not work as a summand.** On the proxy G + X207 at depth 1 the 69's
  cascade gives 0.0206796, the product with X207's cascade 0.0159685, and the best sum of two certificates
  0.0205796: 2 % of the gain survives, against the 50 % the rule asked for. The two cascades help only when one
  potential reads both states at once. (Control: the 69's cascade added to itself returns 0.0206796.)
- **N.1 is not a refinement of the cascade.** The full live-suffix automaton has 1 083 / 9 342 / 220 690 states
  at depths 1–3 (cascade 916 / 5 030 / 34 135). On G's windows at depth 1 it gives 1/50 against the cascade's
  0.0186657: the moment of a restart is information that the chain of live threads does not carry. So it is
  tested at depth 3 alone and side by side with the cascade (unit `206`).
- **The sea closes at depth 4** (Q.1): exact η = 0 certificates with D_6 for the 69's windows inside the all-window
  product (unit `213`) and for G's 68 core classes inside G's product (unit `212`), each in under 13 minutes. The gate for all-window depth 4
  is open, and Q.2 (a new core) is not needed for the background.
- **Domino coupling (U.1–U.2) works without memory.** Equal counts for 3 × 4 blocks along a strip and 4 × 3 blocks
  across two strips take G's value at depth 1 from 1/54 to 0.0155039 (64 % of the gap to the own value) and at
  depth 2 from 0.0109289 to 0.0104528. The window coupling cannot do the latter: its value on G was already that
  of the sea (0.0109290). With a
  look-ahead of one column as well, G at depth 1 is at 2/145, the own value (the window coupling: 0.0138040).
- **Partner filter** (`PARTNER=1`): an edge counts only if some remaining edge below reads its bottom row pair in the
  same state, and some edge above its top one. The value is the same in every test (6 LPs, depths 1–2). It keeps
  149 k of the core's 5.5 M cycle edges at depth 3 and 2.4 M of G's 9.7 M, but 98 % on all windows, so it speeds up
  the work on G and not the all-window runs.
- **N.2 works with a cap of 1.** The look-ahead counter multiplies the cycle edges by 1.6 / 3 / 10 / 23 for caps
  1 / 2 / 4 / 6, so the proposed L = 6 is out of reach at depth 3. But one column is nearly enough at depth 1: G's
  value falls from 1/54 to 0.0138040 and the proxy's to 0.0138164, against the own value 2/145 = 0.0137931. A long
  backward memory does the same there at twice the rows, so depth 3 must decide between them (`210`, `211`).

**Changed.**
- *Order.* [SG] waits with all-window depth 4 until the sea of G⁺ closes and the depth-3 slope is small. We keep
  that, and put the all-window sea of the 69 in front of it, since it is the cheaper and earlier obstruction.
- *Unit `204`.* The best memory (run1) goes to depth 4 on G's windows once, floating, before any change of core:
  the depth-3 gain over 6:1:none was 0.0008, as large as the whole depth-4 residue of `194`.

**Deferred.** N.3 (burst-tolerant extension) until its states are counted; O.2 (finite closure on paper) remains
open, with the gap [SG] names (mass escaping vertically).

## 5. Plan

Status: ☐ not started, ◐ in progress, ☑ done, ✗ closed.

**Hardware**

| # | task | decides / stop when | status |
|---|---|---|---|
| H.1 | cluster units for centre LPs (`strip-union`, one long job) and parallel Lean blocks (`lean-blocks`, about 20 blocks at once on a large-memory node) | a union end to end in a day | ◐ units being written (2026-12-09) |
| H.2 | GPU floating screen (matrix-free PDHG) of large unions before exact work | fakes found early | ☐ |

**Sector (the A3 theorem)**

| # | task | decides / stop when | status |
|---|---|---|---|
| S.0 | unions by centre rounding: D (134) ☑ Lean, H (144) ☑ Lean (2026-12-10); **E1 (B2 + C2, 133) ☑ exact** (2026-12-11); **I = H + 09c4e + 1cee7 (146, K = 155 620) ☑ exact** (2026-12-10: round 0; centre LP 8.3 h on 2.45 M folded rows; independent check over 6.65 M step edges); **H + 0db6d with the word factor (145, K = 99 076) ☑ exact** (2026-12-10: round 0; centre LP 37 min unreduced; independent check over 2.46 M step edges); **H + 0c663 (145, K = 159 281) ☑ exact** (2026-12-10: round 0; centre LP 4.5 h with `SCC_ONLY` + `SYM` on 2.08 M folded rows; D = 2²⁶; independent numpy Bellman–Ford over all 5 751 799 step edges, `search/strip_bf_check.py`: fixed point after 287 sweeps). No union has shown a fake. Left for A3: C2 (10), 0c663, 0743a, 08e47, 0da6d, 15aad, 0db6d (16 classes; 0c663 and 0db6d are certified with H, not yet jointly) | each union exact, or a fake | ◐ |
| S.1 | union repair by cutting planes around the carried-over φ, rounded exactly on the active cycles; first measure the positive-cycle region of the carried-over φ on D2 and D | LP rows and wall time against the centre route; stop at 10⁵ cycles without convergence | ✗ as proposed: on D2, 41 % of skeleton states have no unique old partner and the carried-over φ has maximum cycle mean 368, so the repair is not local. Replaced by **S.1′ `SCC_ONLY`** ☑ (4.4×, default in `strip-union` units) |
| S.3 | Moore minimization of the up × down product for the intersection language | K reduction; then whether η = 0 survives (one LP) | ✗ K −25 to −36 %, but η = 4.8·10⁻⁴ on the minimized 69-class skeleton: minimization loses memory the certificate needs |
| S.4 | pruning/memory split M × A for the blowup groups (08e47; 0c663 + C2) | blowup groups certified at sizes near H's | ✗ no size gain: H + 08e47 E₄(H)* × E₃(W) 690k, × E₂(W) 306k, against E₄(W) 412k; the reset two-tier skeleton E₄(H)° × E₂(A3) has 1.25·10⁶ states |
| S.7 | asymmetric depths (up 4 × down 3 or 2); up alone at depth 4 gives η = 0.0094 on the 69 classes | whether a shallower side keeps η = 0 (one LP each on the 69 classes) | ✗ (up, down) = (4,2): η = 0.0070 (K 17k); (4,3): 0.0036 (24k); (3,3): 0.0056; (4,4): 0 (35k). Both sides need depth 4 |
| S.5 | 0db6d at depth 5 (floating LP with the 69 classes); if η = 0, exact; if not, decode the fake again | [SR conj:A3d5]; a growing obstruction height would be evidence for the complex case | ✗ superseded by R.2 (stopped after 11 h in the depth-5 automaton build): depth 4 plus a word automaton suffices |
| S.6 | the final A3 certificate (all 162 classes; depth 4 × AC{5555, aaaa}), on the cluster; Lean (needs the word factor in the soundness export) | **the A3 sector theorem** | ◐ **certificate ☑ (2026-12-11): unit `96` (S.6c three-phase solve with row generation, one H200, 2.3 h) gives an exact η = 0 certificate for all 162 classes at depth 4 × AC{5555, aaaa}** (round 0, |T̂| = 101 389, exact slack 0 on all 1 048 824 572 cycle edges; `runs/strip-eps3-A3/union_A3_eps3_exact.npz`). Lean: units `97`–`100` submitted next. Before: unit `94` (IPM route) **OOM at 900 GB** (2026-12-10) after building the fold: K = 3 659 951, **1 488 343 381 product edges, 1 048 824 572 on cycles, folded LP 4.98·10⁸ rows × 1.16·10⁸ columns** (200× union I). Route now: S.6c, matrix-free |

**LP scaling ([ST], feeds S.0 and S.6)**

| # | task | decides / stop when | status |
|---|---|---|---|
| X.2 | bisimulation quotient of the cycle part of the product graph; series reduction (Fourier–Motzkin on h orbits of in- or out-degree one) | adopt if ≥ 20 % fewer rows (D2, then H) | bisimulation ✗: every D2 cycle edge has its own weight form, so nothing merges (the depth-4 state pair determines the window history). **Series ◐**: 70 % of cycle vertices have in-degree 1; on the folded D2 LP it gives rows 69 997 → 47 772 and columns 52 275 → 30 053, and the IPM takes 56 s instead of 139 s (2.5×); with up to 8 rows on the other side 40 299 rows and **20 s (7×)**. End-to-end on D2 (`SERIES=2`): **exact certificate in round 0**. ◐ adopted, then **withdrawn as default**: at `SERIES=8` the IPM ended "Unknown" on union I (2.45 M → 1.97 M rows) and on H + 0db6d, which the unreduced LP solves (37 min). Diagnosis on the dumped H + 0db6d LP: elimination lengthens rows (max 68 nonzeros at k = 8) and IPX (dualized) then needs ~55 iterations with a slow linear phase; at k = 2 it converges in 22 min. Not a clear win at scale: keep off |
| X.5 | looser IPM stop (`HIGHS_OPTS`) | the loosest tolerance whose T̂ still rounds to an exact certificate in round 0 on D2 and H | ✗ small: on D2 the last 15 of 48 IPX iterations (gap 2 → 3·10⁻⁹) take 22 % of the time; HiGHS IPX solves its Newton systems by preconditioned CG, so the α ≈ 2 exponent belongs to IPX |
| X.4 | working-set centre LP; first test conj:inherit on D2 ⊂ D ⊂ H | adopt if the total time is below half the folded LP's | ✗ (2026-12-10). **conj:inherit holds on H → I**: 39 104 of the 39 404 edges of T(I) (99.2 %) are images of T(H) along the joint run (`search/strip_inherit.py`); none of the other 300 reads a new window. But row generation around the centre converges slowly: the centre of the relaxation moves the letters it frees into ranges that unseen rows forbid. On I (seed 73 k rows, centre LP 86 s) round 0 adds 28 768 cycles (413 k edges), and the 485 k-row LP of round 1 ran > 1.5 h; on 69 + 0db6d, 18 rounds (1 140 s) still find 633 cycles per round, against 13 s for the full folded LP (`search/strip_workingset.py`). The new separator `csrc/cycle_sep2.c` (subtree disassembly) stays: 14× faster than `cycle_sep` |
| X.1 | colour refinement of the folded LP | adopt if ≥ 1.3× fewer classes than orbits | ✗ 1.001× on D2 (69 997 → 69 949 rows): no fractional symmetry beyond the two symmetries |
| X.3 | gauge fixing | keep if not slower on D2 | ☐ |
| R.1′ | support of 0db6d's depth-4 fake in the skeleton (|U|/K) | whether a localized refinement (R.2) can be small | ☑ the interior dual (all optimal fakes) lives on 15 989 edges, 6.3 % of product vertices and 7 499 of 35 037 skeleton states (21 %); half its mass on 953 states. U ⋉ A_w with a 10-state word automaton adds about 7·10⁴ states: local, though not tiny |
| X.8 | warm-started exact check: integer longest-path relaxation from −D·h of the floating LP proves max cycle mean ≤ 0 directly (`csrc/cycle_mean.c`, third argument) | exact-check time at A3 scale | ☑ D2: check 965 s (cold Howard) → < 1 s (same certificate); **E1: Howard ran > 2 h; warm start certified in < 1 s** (independent numpy Bellman–Ford over all 3.3 M step edges agrees: 129 sweeps) |
| R.1 | necklace statistics of 0db6d's fake: top and bottom word frequencies under the Markov measure of its interior dual (`search/strip_fake_words.py`) | the shortest distinguishing word | ☑ all words of length ≤ 3 agree exactly (to 4·10⁻¹³); the first difference is at length 4: **5555 vs aaaa** (four still live cells in the upper vs the lower row of the pair; 1.78 vs 2.08·10⁻³), a G-closed pair |
| R.2 | the depth-4 skeleton × the Aho–Corasick automaton of {5555, aaaa} (`WORDS=5555,aaaa`), globally (the factor is so small that localizing it is unnecessary) | η = 0 without depth 5 | ☑ **69 + 0db6d: exact η = 0 in round 0** (K 35 055, 18 states more than without the factor; centre LP 13 s; independent check over all 430 396 step edges). H + 0db6d running; unit `94` is now the full A3 (162 classes) with the factor |
| X.6′ | another IPM: Clarabel (direct LDL, faer) on the folded D2 LP | faster than IPX | ✗ numerical error at iteration 37 (157 s) |
| S.6a | sizes of the final skeletons (H + C2, H + 0c663, H + 08e47, A3 = 162 classes) | how S.6 is computed | ☑ **locally** (2026-12-10) with `csrc/ext_automaton2.c` (fingerprinted raw states, subsets freed once explored, 256-bit next-column masks; byte-identical to the old builder; union I: 868 MB → 29 MB, 422 s → 13 s). Up automaton / product K: I 43 607 / 155 620; H + 0c663 45 933 / 159 281; H + 08e47 84 499 / 411 983; H + C2 1 815 190 / –; **A3 384 569 / 3 659 113**. The up automaton is not monotone in the window set: C2 with H explodes it (only jointly: each C2 class alone adds < 70 k; leaving out 0d46a, 0ca65 or 0ac56 gives 0.2–0.6 M), and the remaining A3 classes shrink it again Cluster (unit `93`, 2026-12-10): A3 K = 3 659 113, 3 276 251 on cycles (one SCC of 3 263 274); **H + C2 K = 50 163 396** (one SCC of 5.0·10⁷) |
| S.6b | **A3 by local repair** of carried sub-certificates: carry φ from the exact sub-unions (I, H + 0db6d, H + 0c663, E1) along the joint runs; find the positive cycles of the carried weights (`cycle_mean` feasibility mode); free φ only on the skeleton states of a region Q around them, and h on the vertices of edges reading Q; solve that small LP with the rest fixed; grow Q until feasible; the exact check is global | an A3 certificate without a 6·10⁷-row LP | ✗ (2026-12-10, union I from H). The letter-freeing region is not local (19 k letters free 78 % of the rows, `csrc/repair_region.c`). The φ-only cutting plane (`search/strip_cutplane.py`: positive cycles as rows, min L1 change, exact implicit equalities) found 5 233, 2 820, 3 162, 3 091, 2 861 cycles in rounds 0–4 (57 min), and the repair kept spreading (1 440 → 4 328 letters changed) |
| S.6c | **the route to A3**: the full folded LP by a first-order method (the `pdhg` code of the thin LPs: 2·10⁸ rows at 0.34 s/iteration on 4 H200s), with the **ε-interior objective** in place of the analytic centre: maximize Σ s_e subject to A y + s ≤ b, 0 ≤ s ≤ ε. If some point has slack ≥ ε off T, every optimal point has s = ε off T and 0 on T, so any optimal point (vertex, PDHG, IPM) identifies T; the exact check decides | same | ◐ (2026-12-10, `search/strip_eps_interior.py`) **on D2 (folded LP 70 k rows), ε = 10⁻⁶: IPM (120 s) and CPU PDHG (300 k iterations, 25 min) give the same T̂ of 55 011 edges, with no slack between ε/10 and ε, and both round to an exact certificate in round 0** (the analytic centre's T̂ needed round 2). PDHG needs ~10⁵ iterations on D2: at 60 k it is not clean (ε = 10⁻⁶: KKT 0.64; ε = 10⁻⁴: KKT 0.64, 5 215 rows in the band); the IPM split is clean for ε ≤ 10⁻⁴ and visibly not at 10⁻³ (2 408 rows in the band). Halpern PDHG and the scaled form are no better. **A3 needs it matrix-free** (unit `94`: 1.05·10⁹ cycle edges; scipy assembly OOM at 900 GB): (1) C product arrays; (2) GPU ε-interior PDHG over edges (two h, two letters per row; ~40 GB); (3) exact rounding on T in C; (4) exact check by `cycle_sep2`. Test on I or H + 0c663 first. **2026-12-11: the three-phase solve (`search/strip_eps3.py`, `EPS3=1` in `strip_group_cert.py`, unit param `eps3`) — exact in round 0 on D2 and union I from ~1.3·10⁴ PDHG iterations, no IPM.** (i) The slack box by projection (`pdhg.EpsOperator`), then without slack variables at all (`row_eps`: the ε term is the row function max(t − b, −ε) in the dual prox): the full ε-LP on D2 converges in 112 k iterations (KKT 8·10⁻¹⁰, T̂ = T), against 300 k / 3·10⁻⁶ with bound rows. (ii) **Identifying T is the slow part; given T, PDHG finds the point in ~4.5 k iterations** (A_T y = b_T, A_N y ≤ b_N − ε, `row_eq`: free duals on T). (iii) **Phase 2: dropping rows only drops implicit equalities, and each implicit equality has a dual certificate supported on T, so the ε-LP on any row set C ⊇ T has tight set exactly T.** With C = {slack < 100 ε} at an 8 192-iteration point: D2 26 623 of 69 997 folded rows, union I **72 590 of 2 454 366 (3 %)**; T̂ exact on both (union I: the 39 336 implicit equalities; the stored T has 68 more edges that are tight only by the old rounding's choice), by IPM (60 s) or by PDHG (25 k iterations at 0.003 s). Phase 3 from the phase 1 point: 4.5–5.4 k iterations; rounding round 0, exact, on both. **The iteration counts do not grow from D2 to union I (35× larger)**; the IPM route took 8.3 h on union I. Trust-box variants of phase 2 (keeping rows outside C feasible) fail: the rough point is not within 10⁻³ of a feasible one in φ. GPU storage for A3 (~2·10⁹ folded nonzeros): `SparseOperator` lean mode (int32 indices, float32 coefficients, chunked products, preconditioner statistics on the device) ≈ 25 GB + ~50 GB of vectors: one H200. **Unit `95` (union I on one H200 NVL, 2026-12-10): exact in round 0, 117 s for the whole unit** (phase 1 8 192 iterations in 15 s = 1.9 ms/iteration on 9.8 M nonzeros; phase 2 7 s; phase 3 3 520 iterations in 8 s; rounding 17 s); independent Bellman–Ford check passes. Unit `96` (A3): phase 2's point on C violates rows outside C (−32 249 ε₂), and phase 3 then diverges (four rounds). **Fix (2026-12-11): row generation in phase 2.** The rows with slack < θε at its point join C, and phase 2 is redone. D2 from 2 048 phase 1 iterations: 4 rounds. Union I: 2 rounds, then exact in round 0. Resubmitted |
| S.6d | **Lean at A3 scale**: the kernel check of the A3 certificate (1.49·10⁹ product edges, ≈ 1.8·10⁸ vertices, K = 3.66·10⁶) | a plan whose cost is measured, not guessed; then the A3 export | ◐ (2026-12-11) **The word factor in Lean: done** — 69 + 0db6d with AC{5555, aaaa} kernel-checked to the sector theorem (`StripSW0d4`, `StripSW0a`; standard axioms). **Kernel cost measured** (1 024-vertex probes, cumulative profiler): it is tree walks and small terms, not arithmetic. A read cost 0.45 ms (`NTree.find` by `brecOn` and `testBit`); `NTree.walk` (`GolDensity/NatTableFast.lean`: the recursor and `Nat.ble`) 0.15 ms; identical walk terms are shared by the kernel's cache (8 fields of one chunk 0.32 ms against 1.1 ms); list steps ≈ 30–60 µs an element. **No new proofs needed** — `TabCert2`'s fields are arbitrary functions, so the export decides the representation: `FGET` (fast walk), `PACK=1` (records key/hv/offset and next/φ), `PACK=2` (walks shared per state and per vertex's edges, chunk-aligned edge lists). Same certificate, all block files: 3 660 s → 1 743 s (PACK=1) → 1 551 s (PACK=2), each end to end to the sector theorem. **Elaboration**: Lean decodes a numeral in time quadratic in its length, plus ~5 ms a definition: chunks of ~16 kbit (`CHUNK_BITS`) are 2.5× faster than 1 024-field chunks. **`search/strip_lean_export3.py`**: the PACK=2 format from the flat product arrays (`PRODUCT_NOTRIM`), numpy Bellman–Ford (`reduceat`), bit-array packing, data sharded over modules (`SHARD_MB`), per-file `UpTo` steps; reproduces export2 on SW0 (same nv, edges, C) in 12 s. `lean-blocks` unit: `shards` built in parallel. **A3 estimate**: ~19 GB of source in ~600 shards (~15 CPU-h to elaborate), kernel ≈ 13 walks a vertex at depth ~20 (≈ 0.3 ms) + logic ≈ 400 CPU-h; the soundness export is sized by K, not by the product. **Both reductions done (2026-12-11 night)**: the mask checker `GolDensity/StripCheck3.lean` (`fastVertOK2 → vertOK`; masks, biased naturals, raw `Nat` reads: 2.1–2.4×) and orbit checking `GolDensity/StripSym.lean` (φ averaged over {1, S, V, SV}, one vertex per orbit, `edges_of_sym`, `density_half_of_sound_sym`): 69 + 0db6d has 54 879 representatives of 216 248 vertices, certificate blocks 354 s against 1 551 s, built to the sector theorem (standard axioms, `lean_SW0y_build.log`); union I 943 930 of 2 149 017, built to its sector theorem (standard axioms, `lean_SUY_build.log`, 55 min wall on 4 cores): certificate blocks 4 770 s (3 990 vertex at 4.2 ms a representative + 780 state at 5.0 ms) against 16 409 s in the old format. Unit 97 exports A3 with `sym`. Revised A3 estimate (calibrated on union I): 4.6–7.8·10⁷ representatives (the orbit ratio is 3.9× on 69 + 0db6d, 2.3× on union I) × ~4.2 ms + 3.66·10⁶ states × 5 ms ≈ 60–100 CPU-h of certificate blocks, against ≈ 400 before; the skeleton soundness (unchanged, ~6 ms a product row or joint state, sized by K) is ≈ 6 CPU-h of product rows plus the simulations |

**Tight set (M.3)**

| # | task | decides / stop when | status |
|---|---|---|---|
| T.1 | the exact depth-5 tight set on the 69 classes | the object of M.3 | ☑ (centre split: 41 680 edges < 10⁻¹³) |
| T.2 | genuineness inside T̂ [SR cor:Tsearch]; spectral radius ρ_T first | the remaining 3 426 edges; [SR conj:rigid5] | ☑ **ρ_T = 1.3283** (log ρ_T 11× the ground-state entropy). **Exhaustive per period** (2026-12-12, `csrc/band_tight_all.c`: all T̂ bands of period p are the closed walks of T̂, genuineness exact by longest paths on the restricted transfer): every T̂ band of period ≤ 28 is genuine; through p = 96 (81 periods; 70, 75, 80, 84–86, 88–96 overflow or time out) **38 812 of 41 660 tight edges (93.16 %) on genuine bands**, 554 of the 3 426 left by the sampled searches now covered; coverage still rising with p. The rest is decided at depth 6 (T.4) |
| T.3 | constructive coverage from X/Y tilings and rotor-slot families | detours explained as tile junctions | ☐ |
| T.4 | depth-6 cycle-slack LP for detours still uncovered | charged at depth 6, or a new kind of fake | ☑ **charged** (2026-12-12): depth-6 up automaton of the 69 (44 886 states, 1 h 40 min; `csrc/ext_automaton2.c` now to depth 6), product K = 176 087, centre by eps3 on the CPU in 167 s, |T₆| = 87 538, exact certificate in round 0. **Same genuine bands as depth 5, most non-genuine ones gone** (p = 41: 2/218 → 2/50; p = 51: 2/2 686 → 2/494); **96.7 % of T₆ on genuine bands at p ≤ 54** against 90.7 % of T₅; final (p ≤ 87) **97.86 %** against 93.16 %. Depth-5 detours are junction fakes charged at depth 6, which supports [SR conj:rigid5] (T converges to the genuine bands with depth). Sweep to p = 96 running |

**Full problem**

| # | task | decides / stop when | status |
|---|---|---|---|
| F.1 | defect spectrum κ_A(c): the largest bonus t on windows of class c that keeps η = 0 on A ∪ c [SR def:kappa]; pilot on the 69-class core, then all 2 941 non-A3 classes on the cluster | [SR q:spectrum]; A4 candidates (κ = 0) | ◐ pilot: κ(0x09d4e) = 0 at depth 4 relative to the 68 core classes, but every 0x09d4e edge is slack (≥ 3.2·10⁻⁴) at depth 5 on the 69: the A4 candidate is a depth-4 junction, charged at depth 5. **Triage of every class outside A3** (2026-12-11, unit 101, K.1 script, 9 s a class): no class lies on a cycle of its depth-4 skeleton with the 69-class core; 2 851 of 2 941 are settled exactly by the carried core certificate; the other 90 change the extension pruning. Their union with the 69 has η > 0 at depth 4 (η = 0 infeasible); per class, 88 are exact alone (round 0) and **two carry a depth-4 fake alone: 0x03512 and 0x0caed** (both among the 472 classes that can lie on cycles with A3 at depth 0; the word factor AC{5555, aaaa} does not remove either). **Decoded** (2026-12-11, depth 4 without the word factor): η = 2.97·10⁻⁴ (03512) and 2.26·10⁻⁴ (0caed). 0caed's heaviest fake cycles have length 8, with top 75d91f46 and bottom 30cc0f03; no vertical stacking of its rows is a period-2 oscillator. Top and bottom word frequencies first differ at length 4 (0caed) and 5 (03512). Adding those words, closed under the symmetries, to AC{5555, aaaa} (34 and 10 words) does not remove either fake. With AC{5555, aaaa} active the fakes are unchanged (same η, same heaviest cycles). 0caed's length-8 cycles chain at the letter level: X/Y/Y with bottom 330cc0f0 stacks on Y/Y/X with top 330cc0f0. But no vertical stacking of the 48 rotations of their rows is a period-2 oscillator (transfer search on row pairs). So the defect is in the vertical extension, which a horizontal word automaton does not see. **Both are exact at depth 5** (2026-12-11, with AC{5555, aaaa}): 69 + 0caed K = 79 418, |T̂| = 41 660; 69 + 03512 K = 78 928, |T̂| = 41 966; round 0, IPM centre ~11 min each, independent Bellman–Ford check passes (`results/local/S69_{0caed,03512}_depth5_words_exact.npz`). Depth 5 became cheap once `csrc/ext_automaton2.c` handled it: the up automaton of the 69 takes 157 s (25 946 states, as the 6.2 h Python build). **So every one of the 2 941 classes outside A3 has an exact η = 0 certificate with the 69-class core: 2 851 carried, 88 at depth 4, 2 at depth 5**. **Relative to A3** (2026-12-11, `search/strip_cycle_filter.py`): of the 471 classes outside the certified 162 that lie on cycles with them at depth 0, **468 read no cycle edge of the A3 + c product by depth 3** (457 at depth 1), so they have frequency 0 next to A3; only **0x019ad, 0x02699, 0x08fa3** remain, and **A3 + the three is exact** (unit `103`, 2026-12-11: 165 classes, K = 3 761 520, round 0). **Against the 165, no outside class reads a cycle edge at depth 3** (468 at depth 0, 13 at depth 1, 4 at depth 2, 0 at depth 3): the 165 are closed under adding one class. Lean: units `104`–`107` |
| F.0 | cycle core of defect classes **jointly** with the 165 (the full-set core contains every class of every horizontally periodic configuration, of any density, so it is large; by core reduction it is what a full proof certifies, section 4c, unit `110`) | the size of the defect problem next to the sector | ◐ (2026-12-12) with the 468 depth-0 candidates (633 classes): **249 outside classes stay on cycles at depth 1, 239 at depth 2** (13 and 4 one at a time). The 165 are closed under one class, not under several: **defects cooperate**. The joint skeleton grows 35 k → 1.37 M states from depth 1 to 2, so joint class addition cannot reach the full set. The 239 alone have no wide strips at depths 1–2 (η at the floor −1): no 2-D defect regions, only thin ones (lines next to sector rows). Depth 0: full set, the 165 and the defect windows give η = 1/11, 1/11, 1/13. **Minimal families**: shortest cycles give 264 families at depth 1; filtered alone on 165 + X, 62 keep cycle edges at depth 2 and **26 at depth 3** (38 classes; 13 pairs, 7 triples, mostly; among them the old set-D glue 0389c + 0d56a, 03b1c + 09d6e). Unit `109` filters the 26 at depth 4; unit `108` compares η at depth 2 (402-class joint core against A3's 0.0125) |
| F.1′ | **exact defect costs** (2026-12-12): `BONUS_CLASSES`/`BONUS_SCALE` in `strip_group_cert` (and `strip-union` units) certify η = 0 for χ + (1/b)·1[X], i.e. κ(X) ≥ 1/b exactly | the Peierls condition class by class, then family by family against the 165 | ◐ **κ₆₉(0x09d4e) = 1/2 at depth 5**: ≥ 1/2 by an exact certificate (independent Bellman–Ford with a negative control), ≤ 1/2 because genuine doubly periodic configurations with 09d4e windows and density ½ − f/4 exist already at period 10 (`band_tight_all` with bonus weights on T̂(½)). The eps3 route is validated. **The 69-class core's spectrum at depth 5 is complete**: κ = 0 for 68 classes, each on a genuine density-½ band of T₅, and κ = ½ for 0x09d4e. **The sector's ground-state classes are exactly 134 of the 165**: those with T edges at depth 4 × AC (unit 103's certificate). 126 are on genuine bands by p = 13, each with an explicit oscillator re-checked by Conway's rule (`results/local/A3x3_ground_witnesses.json`, `search/ground_witnesses.py`); the other 8 come from the A2/A3 family witnesses. So A∞ ⊇ the 134, and **unit `112` proves the converse** (2026-12-13: exact η = 0 for χ + (1/1000)·1[31 classes] on the 165, round 0, |T̂| 101 261, exact slack 0 on all 1 065 019 872 cycle edges; independent Bellman–Ford: unit `153`). The other 31 (27 static/complementary fillers of `base`, 09d4e, 019ad, 02699, 08fa3) have κ > 0. One class at a time every outside class is off cycles next to the 165 (κ = +∞); the cooperating families are next: unit `111` κ₁₆₅(0064b + 0385c) ≥ 1/1000 (the genuine costly pair), then the depth-4 survivors of unit `109` |
| F.1″ | Lean for defect costs: `StripRegular.word_bound` is generic in χ, but the checkers (`StripSym`, `StripCheck3`) hardcode χ per column letter (`TabCert.chiN`), while the bonus depends on the whole window. So a certificate for χ + t·1[X] needs (a) a weighted `StripBound` (phase-averaged frequency of X; about 300 lines) and (b) bonus variants of the checker and the exporter as new modules, leaving the existing ones untouched while the 165 chain runs. The result is density ≤ ½ − (t/2)·f_X | a Lean Peierls theorem once unit `112` is exact and exported | ☐ |
| F.2 | two-tier (reset) skeleton on A3 plus the cheapest defect classes | whether a shallow defect tier suffices | ◐ **size ✗ in the reset form** (2026-12-12): on the 69 + 09d4e, E₅(68)° × E₂(69) has K 291 k and 51 M product edges (31.7 M on cycles), against 1.54 M (0.53 M) for the plain depth-5 product. A sector automaton cannot prune configurations of the larger set (defects may be anywhere), so all pruning comes from the shallow tier and deep memory multiplies it. Deep pruning needs the deep tier on the larger set itself, which is the size problem: defects are handled by filtered families (`109`, `111`) or by another certificate form (`search/strip_twotier.py`; `SKEL_TABLE` in `strip_group_cert`). This measured a pruning tier that runs everywhere. [BS]'s localized tier, idle in sector mode, is worse: 2.05·10⁸ edges (B.5) |
| F.3 | feature discovery for the full set (program search) if F.2 shows zero-cost junction families | — | ☐ |

**Beyond the sector ([BS], 2026-12-12; section 4c)**

| # | task ([BS] id) | decides / stop when | status |
|---|---|---|---|
| B.1 | the sieve and core reduction as stated results. The one-defect theorem follows from the depth-3 filter and the exact 165 certificate (G.2, the mathematics) | — | ☑ proofs checked (computer-assisted; Lean is B.8) |
| B.2 | the size of what must be charged. First core₁(W) (unit `110`, bigmem; G.1). Then the outside phases: brute force of small tori for period-2 configurations with no window in the 165, with their classes and densities | whether core₁(W) fits one certificate; whether an outside phase comes near ½ | ◐ unit `110` submitted (2026-12-12). Tori (2026-12-12): there are avoiders on 4 × 4 (80), 4 × 6 (96) and 5 × 6 (90), the densest at 0.267; none on 4 × 5, 5 × 5, 3 × 6, 3 × 8, 3 × 9, 4 × 7. **SAT** (`search/sector_avoiding_sat.py`, checked against brute force): densest avoiders 4/9 on 6 × 6, 5/12 on 6 × 8, 12/49 on 7 × 7, 13/30 on 6 × 10, and at least 9/20 on 8 × 10 (9 classes; B3/S23 and the classes checked independently). **Upper bound, exact: every period-2 configuration with no window in the 165 has density ≤ ½ − 1/86** (coupled strip LP on the 2 938 outside classes, depth 0, η ≤ −1/43; floating optimum −0.02372, uncoupled +1/13; `results/local/outside2938_depth0_coupled_eta-1_43_exact.npz`, `search/strip_coupled_check.py` certifies). So the outside phases lie in [9/20, ½ − 1/86]. With the (up, gen 0) generation-relaxed automaton the coupled value is −0.0314 (floating; 1.1·10⁶ rows, 98 min), so μ ≈ 1/32. **In Lean (2026-12-13): `Out0_density`** (`GolDensity/StripOut0*`, the first coupled certificate kernel-checked, standard axioms): every configuration whose windows lie in the 2 938 outside classes has density ≤ ½ − 1/86. **Its period-2 form is in Lean too: `period2_density_Out0_of_no_Y165`** (`GolDensity/StripOut0Final.lean`, standard axioms): every period-2 configuration with no window in the 165 has phase-averaged density ≤ 21/43 = ½ − 1/86. Every admissible window lies in the 165 (`Y165vl`) or in Out0's lists (`StripSplit`, 64 kernel evaluations of `admList`, 40 min). **Class form** `period2_density_Out0_of_no_classes` (`GolDensity/StripY165Classes.lean`, a witness (representative, symmetry) per listed window): hypothesis `∀ j i, ¬ InY165 (winCode x j i)`, the form of the sector theorems, so with unit `107`'s `A3x3d4_sector_density_half` the two bookends share one class predicate (after a `decide` that the representative lists agree) |
| B.3 | coupled LPs at depth: coupling columns (rot, flip) in the arrays LP. Cases: the 69 at (3, 3), plain 1/179; and the 69 + 0caed at depth 4, plain 2.26·10⁻⁴ (R.1, R.2) | [BS conj:symdepth]. If either reaches 0, retest A3 at depth 3 coupled; if neither, close | ☑ (2026-12-12, `search/strip_coupled_eta.py`, `search/logs/strip_coupled_eta.log`). The 69: depth 1 1/68 → 2/145 (6 %), depth 2 1/77 → 0.010941 (16 %), **(3, 3) 1/179 → 0.0037957 (32 %)**: the gain grows but the sector's own fakes survive depth 3. **69 + 0caed at depth 4: 2.26·10⁻⁴ → 7.6·10⁻¹¹; 69 + 03512 at depth 4: 2.97·10⁻⁴ → 2.9·10⁻¹⁰ (both zero)**: coupling closes both vertical fakes outside A3 one depth early (they needed depth 5 uncoupled). Depth (4, 3) on the 69: 0.0036023 uncoupled, 0.0016599 coupled (not 0). The A3 retest is answered without running: η grows with the class set, so A3 at depth 3 coupled is ≥ 0.0038 > 0. Exact coupled certificates: `search/strip_coupled_exact.py` (tight-set rounding with the g columns) and the independent `search/strip_coupled_check.py`. **69 + 0caed at depth 4 is exact coupled** (round 0, |T̂| 24 098, D = 2²⁵; the independent check certifies after 161 sweeps; `results/local/S69_0caed_depth4_coupled_exact.npz`) |
| B.4 | coupled full set at depths 0–1 (R.3) | how far the floor of 1/11 moves | ◐ depth 0 (2026-12-12): **1/11 → 1/31**, the same as the 165 alone (1/11, 1/31): at depth 0 the outside classes add no fake beyond the sector's. Depth 1 is cluster-sized (2.9·10⁸ edges up-only); wait for `110` |
| B.5 | localized two-tier on the 69 + 09d4e (compare F.2: K 291 k) and the 69 + one family: size first, then the excursion LP (T.1) | [BS q:size]; whether a frozen sector tier suffices | ✗ **size** (2026-12-12, `search/strip_twotier_local.py`, `search/logs/strip_twotier_local.log`). E₅(68)° × loc₂ E₂(69) has K 315 536, 3.8·10⁷ vertices (2.4·10⁷ in sector mode), **2.05·10⁸ product edges, 1.67·10⁸ on cycles**: 133× the plain depth-5 product, 4× F.2. Idle in sector mode, the pruning tier no longer checks the letters that follow a sector state, and the reset tier never rejects, so any letter may follow any sector state. The two sides also reset independently, so even the sector part grows (2.6·10⁵ idle states against 7.9·10⁴). A frozen sector tier gives up the sector's own pruning. Closed in both forms (F.2) |
| B.6 | defect costs of the families that survive `109`: exact bonus certificates on 165 + F (`hpc/make_kappa_units.py`, per family or joint). Upper bounds come from genuine configurations (P.2, T.2) | the κ map. Any κ → 0 is decoded first | ◐ `111` pending; `109` partial: 9 of the first 10 families survive depth 4 (8 distinct survivor sets): units `113`–`120` written |
| B.7 | geometric taxonomy of the surviving families (wall orientation, thickness, junctions) (P.3) | which families share a certificate | ☐ |
| B.8 | Lean: the sieve lemma and core reduction, then gluing (G.2, L.1) | the one-defect theorem kernel-checked | ◐ **core reduction is in Lean** (B.13: `period2_density_half_of_core_chain`; gluing is not needed). First instance on data, 2026-12-13: `S69D0_density_half` (`GolDensity/StripS69Chain.lean`, standard axioms). One depth-0 rank round (`StripS69D0`, 4 096 vertices, R = 74, checked in 55 s) takes the 69 classes plus a joint set of 1 692 outside classes (`hpc/units/data/S69_d0_joint1692.json`, greedy) down to the 69. With `S69d4T` (η = 0) and the skeleton's local soundness from the existing simulation certificates, every configuration with windows in those 1 761 classes has density ≤ ½. At depth 0, 2 729 of the 3 034 outside classes are removable one at a time. The 165 version waits for `107`, then depth-3 rounds (`search/strip_lean_rank0.py` generalizes once rounds carry a skeleton) |
| B.9 | falsification: dense configurations built from families and outside phases (P.4) | a configuration above ½ ends the programme | ongoing (`band_genuine`, tori) |
| B.10 | coupled certificates in Lean. Finite form of the coupling: for a box Q and each σ ∈ D4, the uncoupled inequality holds for σx on σQ (the class set is D4-closed); summed over D4 the g terms cancel along each window's orbit, since rot and flip permute the group. In `StripRegular` the excess becomes a function of the window (χ + Σ_T g_T∘T − g_T) instead of the letter | the outside bound (B.2) and coupled sector pieces kernel-checked | ◐ **the theory is in Lean** (2026-12-13, standard axioms): `GolDensity/StripCoupled.lean` (the eight images, box transport, `sum_cpl_images`, `period2_density_of_coupled_strips`, level of either sign) and `GolDensity/StripCoupledCert.lean` (`CertW`/`word_boundW`, the numbered checker `TabCert2C` with a coupling table, letter maps `mv3` with `W3_lmap`, `closedOK`, `cplOK`, and `TabCert2C.density`: density ≤ ½ + η/2). Exporter `search/strip_lean_export_coupled.py` (depth 0; checks that Lean's `mv3` is `rot90`/`flip` on every window). First instance: the outside bound, `GolDensity/StripOut0*` (5 828 vertices, η = −1/43) |
| B.14 | **hybrid skeleton** (2026-12-13): a sector's extension skeleton made total (restart on death, else stay at the start), read on all admissible windows. It never dies, so `period2_density_of_regular_cert` applies with no core rounds and no block lemma, and the certificate size is set by the sector (`SKEL_CLASSES` in `search/strip_coupled_eta.py`) | whether one sector skeleton can carry the whole plane | ◐ on the 69's windows it gives the plain η (1/68, 1/77 at depths 1, 2); with the 29 phase classes too. **On all 44 919 windows at depth 1: η = 1/18** against the 69's 1/68; **coupled 0.0207** against the 69's coupled 2/145 = 0.0138. Both fakes lie (almost) inside the 165: the 69's skeleton restarts on the rest of the sector, so these runs measure the sector read through a smaller sector's skeleton, not interfaces with the outside; the test is the 165's skeleton (running). One CEGAR step (the fake's six classes outside the 69, all in the 165, added to the skeleton): 0.0368, with a diffuse new fake (305 classes); the limit of skeleton growth is the full set's own depth-1 η ≥ 0.0149. × the generation-relaxed automata: > 13 GB at depth 1, stopped. **Every hybrid contains the sector's restart product**, whose η is 0.00104 at depth 4 on the 69 (plain: 0), so an uncoupled hybrid at depth 4 cannot certify. The route stands or falls with the restart fakes: **coupled at depth 4 they are 0.00055** (uncoupled 0.00104, plain 0), so they survive coupling; depth 5 running; the 69's skeleton at depth 2: **0.0591, worse than depth 1** (a deeper skeleton restarts more; the fake again inside the 165); the 165's skeleton at depth 1 running; unit `150` |
| B.13 | **rigorous iterated core; the block lemma** (2026-12-13). (a) *Counting, with plain products only.* Cut each row at the columns where a window within d + 1 rows is outside W_t. On each segment, read the strip from the start state: local soundness of the extension skeleton keeps the runs alive, so the segment is a path of the plain product of W_t. A rank (SCC topological order) rises on every edge off a cycle. So windows outside W_{t+1} (the plain product's cycle windows) occur ≤ R_t times per segment, and B_{t+1} ≤ (2d+3)·B_t·(R_t + 5) + R_t, with B₀ = 0. No restart runs, free product or simulation lemma are needed (the first version used them; its checks are moot). Core rounds computed with `search/strip_cycle_core.py` (units `110`, `121`) are rigorous, the depth may grow between rounds, and each round is certified by a rank function checked edge by edge. (b) *Block lemma.* Restart all runs at a grid of columns of spacing M; drop a row pair whose run dies from that block's chain (cost O(M), O(n) deaths). Then density ≤ ½ + η + C′/M + O(M/n), where η is the **plain** LP's η on the final core. The proof is in `docs/RESEARCH_LOG.md` (2026-12-13, block lemma) | the size of the final core W* of W, and η ≤ 0 on it at some depth | ◐ (a) and (b) are proved on paper; **(b) is proved in Lean** (`GolDensity/StripDefects.lean`, standard axioms: `period2_density_of_regular_cert_defects`, and `period2_density_le_half_of_regular_cert_defects` for η = 0, given at most K bad strips per row for every width; and in coded form with local soundness (`GolDensity/StripDefectsCode.lean`: `SimCert.lsound` and `ProdCert.lsound` reuse the existing checks; `TabCert2.density_half_of_lsound_sparse`: η = 0 and at most Bw invalid windows per row give density ≤ ½). **(a) is proved in Lean too** (`GolDensity/StripCount.lean`): `rank_path`, `row_count` (one round: B_{t+1} ≤ 7(2d+1)B_t + ((2d+1)B_t + 1)R) and `rows_count_chain`. **`period2_density_half_of_core_chain` is the whole reduction**: core rounds with rank functions (`RankOK`) on locally sound skeletons, plus a final numbered certificate with η = 0 on the last set, give density ≤ ½ for every configuration whose windows lie in the first set. Standard axioms. The Bool checker for `RankOK` is `RankTab` (`GolDensity/StripRank.lean`: `RankTab.rankOK`, vertex and start checks as for `TabCert2`). The start set is in Lean too (`GolDensity/StripAdm.lean`): `admOK` is `pairwin.admissible_table` cell by cell (44 919 windows, equal as sets), and `winIn_admList` proves that every window of a period-2 configuration is admissible. So **`period2_density_half_of_core_chain_p2` reduces the conjecture to finite data**: rank tables for core rounds from `admList`, the skeletons' local-soundness checks, and one numbered certificate with η = 0 on the last set. All of these are decidable checks. What remains is the exporter and the certificates themselves (units `110`, `121`, `122`), and their size: unit `103`'s scale, 10⁹ edges, is beyond kernel `decide`, so the Lean data step needs sharding or a verified external checker). Simulation: 0 violations (the 69 at depths 1–3; 191 classes at depth 2; the 160-class proxy core at depth 3). The exact cut-and-restart product (`search/strip_cut_product.py`) reads all 69 classes on cycles at depths 1–3 and has the plain η there. The restart-tolerant LP that (b) replaces gives a fake at depth 4 (0.00104 where plain is 0); it is moot. Its restart-only cycles pair states that each lie on plain cycles (99.2 %) with new relative phases, since skeleton orbits on periodic words can have a multiple of the word's period (`search/strip_restart_only.py`). Proxy cores: outside classes shrink 239 → 41 over depths 1–5 (69 + 239); with 29 phase classes, the phases form their own components at depth 4 |
| B.12 | (moot unless W* is too large, by B.13(b)) interface tension: the excess per unit length of a straight interface between the sector and an outside phase (or a wall), read by rows parallel to it, so a joint certificate on the interface classes only. With coupling, any orientation of the interface is read along its length in some frame; a bend costs a cut. Thin slabs are then paid by 2σ per unit length instead of μ·t | [B.11]: whether σ > 0 is certifiable with interface classes alone, and whether bends are rare enough (a bend of a straight interface costs C) | ☐ idea (2026-12-13) |
| B.11 | (superseded by B.13(b), the block lemma: no gluing is needed) gluing, crude form (2026-12-13). In each of the 8 orientations, cut every row into maximal runs of three kinds of cells: deep sector cells (all windows within distance r ≈ 5 in the 165: the sector certificate), cells within distance r of an outside window (the full-set coupled certificate, η_W), and outside cells (the outside certificate, margin μ). Each cell uses one coupled certificate in all eight orientations, so its g terms cancel. Every run end costs at most a constant C (the open-strip terms). So the density is ≤ ½ as soon as every outside region R satisfies μ·\|R\| ≥ η_W·\|N_r(R) ∖ R\| + C·(run ends) | which outside regions are paid without wall costs: those of thickness ≥ T* ≈ 2(2rη_W + C)/μ. Today (r = 5, η_W = 1/31, μ = 1/43, C ≈ 1), T* ≈ 120. So the crude form pays only thick regions; thin ones need κ (B.6) or better μ and η_W (depth-1 certificates of the outside and the full set, cluster-sized) | ◐ (2026-12-13, `search/strip_sync_test.py`). The cuts move from row to row, so each row pair is compared on two column sets. That costs the φ difference of the skeleton runs started at the two cuts, until they agree. Sync medians 3/5/6/10 letters at depths 1–4, max 46. With φ off the cycles set to 0, a cut on a synchronizing row costs about 1–3 (median 0.002, max 2.9), so C ≈ 1–3 and T* ≈ 200. But 5 of 300 depth-4 walks never synchronize, and there the cost grows about 0.1 a letter. **So walls cannot pay a cut** (κ · thickness ≈ 0.05–0.1 per unit length): they, junctions and the sector between nearby walls go into joint certificates on 165 ∪ U. Cuts inside thick phases need a gauge condition: equal φ-sums per period for two skeleton runs on one periodic word (pair-product cycles). **Gauge tested** (2026-12-13, 69 classes). The pair condition (`search/strip_gauge_lp.py`) costs η at depths 3–4 (0.00645 against 1/179; 0.0018 against 0). The **exact condition** (`search/strip_gauge_triple.py`) uses the triple product of the two strip rows around a row pair, with each strip row's slack shared; on a cycle the h terms cancel. It is **free at depths 1–3** (1/68, 1/77, 1/179). At **depth 4 it costs η ≈ 0.00096** (PDLP, with a control: plain 0 to 10⁻¹¹), and the word factor does not change that; the certificate as found violates it. Depth 5 is running. Way out if it stays positive: the proof may delay a restart. On a periodic row of period p, a delay below p puts both runs at columns that agree mod p, so they enter the same skeleton cycle and their mismatch stays bounded ([WS lem:phase]; m > 1 phases are harmless) |

**W\* tracks ([WS], 2026-12-13): the main line.** Decision: measure K(W*, 4). If it is ≲ 4.5·10⁶,
run unit `122` as is. If it is ≲ 3·10⁸, use the implicit pipeline (E.1–E.4). If it is larger, shrink W*
or lower the depth (W.2–W.4) and measure again. If it is still too large, glue (C.4) when the
proximity spectrum is short.

| # | task | decides / stop when | status |
|---|---|---|---|
| W.1 | K(W*, d) for d ≤ 4: unit `121` (after `110`); unit `151` on the 655-class set meanwhile | the branch | ◐ locally (E.3, 2026-12-13): round 1 at depth 1 keeps **2 590 of 3 103** classes (product 5.37·10⁸ vertices, 5.73·10⁹ edges, 26 GB, 20 min). Round 2 does not fit locally: with fewer windows the up automaton *grows* (112 525 → 167 860 states) and the product exceeds 6.4·10⁸ vertices. So 1 920 ≤ \|W*₁\| ≤ 2 590. Unit `155` continues from there |
| W.2 | core rounds at depths 5–6 by streaming SCC (E.3); certify W*₆ at depth 4 | how much depth shrinks W* [q:sandwich] | ◐ E.3 done; unit `155` escalates (d,1) → (d,d). **Growth (2026-12-13)**: the 446-class depth-1 core of the 655 set (163 of the 165 + 283 outside, 4 phases) has 4 884 / 145 673 / 4 475 326 up states at depths 1–3 (×30, ×31: loose). The 69 has 483 / 1 078 / 3 464, and the 160-proxy (a depth-4 core) 1 821 / 6 684 / 18 010. So the rounds must reach depth ≥ 2 before the sets become tight, and the depth-2 and depth-3 rounds on mixed cores are the cost (10⁸–10¹⁰ vertices) **[WS conj:tight] fails on the proxy (2026-12-13)**: its own W*₂ (the (2,2) fixpoint, 433 classes, 425 genuine) has U₁, U₂, U₃ = 4 541 / 139 858 / 4 346 236, so g₁ = 30.8 and g₂ = 31.1 against the conjectured ≤ 5. Final cores are loose, and K(W*₄, 4) is in the 10⁹–10¹⁰ range. Gen is a fixpoint, as predicted: one depth-1 round keeps all 1 920 (5.76·10⁸ vertices) |
| W.3 | decode the coupled (3,3) fake of the 69 (η 0.0038); add its distinguishing words; re-solve; then the 165 | [conj:depth3]: depth 3 + words in place of depth 4 (factor ≈ 25 on a loose W*) / two rounds without halving η | ☒ 2026-12-13, **stop rule met**. Round 0: η 0.0037957; top and bottom word frequencies agree to 10⁻⁹ through length 3, and one-sided words appear at lengths 5 and 7 (235c8, d5570f5). Round 1, AC(closure, 12 words): 0.0033030 (−13 %); the fake moves to new one-sided words at lengths 4, 5 and 7 (8a2a, 13544, 80f0e8a, …). Round 2, AC(52 words): 0.0029928 (−9 %). The fake's classes stay the same throughout (01bbd, 07278, 0dbe9, …). Words chase it row by row but cannot remove it: the fake is vertical, and depth 4 is what removes it |
| W.4 | min-ℓ₁ correction from the lifted depth-3 certificate to an exact depth-4 one, on the 69 | [conj:local]: few LP unknowns / support > 30 % | ☐ |
| W.5 | finish the genuine sweep; larger tori for survivors of W.2 | \|Gen\|; Occ ∖ Gen | ◐ 1 920 of 3 103 |
| W.6 | proximity spectrum (SAT: an outside class within ℓ ≤ 40 of the sector) | whether gluing can shrink the joint set | ◐ 2026-12-13, saturated on tori up to 16 × 16 (`search/proximity_vacuum.py`, `results/local/proximity_{vacuum,G}.json`, `search/logs/proximity.log`): **652 of 1 757** genuine outside classes come within 6 columns of vacuum; **466 of 1 786** non-G classes within 4 of a G window (383 adjacent). So a large part of Gen meets G at short range: the joint set J_T of a glued proof is a large part of W*. Larger distances need larger tori; deprioritized behind the hybrid (decision-tree item 8) |
| E.1 | implicit product: reachable vertex keys from the skeleton tables and the window bitmap, index by sorted keys or a minimal perfect hash, successors on demand | bytes per state / unit 103's product in < 50 GB | ☑ 2026-12-13 (`csrc/implicit_bf.c`: hash table of vertex keys, edges regenerated) |
| E.2 | streaming integer Bellman–Ford over E.1 (OpenMP); independent check of units `103`/`112` | that the check scales / agreement with the in-pipeline exact check | ☑ local (κ(09d4e): 139 sweeps, same edge count as the numpy check). **Unit `154` (2026-12-13): unit 112's certificate CERTIFIED independently**: 2.26·10⁸ vertices, 1.28·10⁹ step edges regenerated per sweep, fixed point after 98 sweeps; check 650 s on 32 threads with a 12.9 GB table (unit 112's pipeline: 728 GB). The Python skeleton build (834 s) is now the larger cost. **MaxRSS 34.7 GB for the whole job** (skeleton build + 12.9 GB vertex table), i.e. ≈ 9 KB per skeleton state end to end against ≈ 190 KB in unit 112's pipeline. So G = 134 rests on two independent checks |
| E.3 | block-triangular SCC on the implicit product | core rounds at depths 5–6 | ☑ 2026-12-13: `csrc/implicit_core.c` (Pearce over generated successors; up/down automata from `ext_automaton2`, no joint table, no edge list), `search/strip_core_implicit.py`; the same cores as `strip_cycle_core.py` (the 69 at depth 2; the 655 set, 4 rounds), 9× faster. Unit `155` runs the full set at depths 1–4 |
| E.4 | **revised 2026-12-13**: a memory-lean phase 1, not its removal. Prototype (`search/strip_rowgen.py`, Howard oracle `csrc/pos_cycles.c`, boxstep stabilization) on the 69 at depth 4, warm-started from the lifted depth-3 table: no serious step in 150 rounds, the max cycle mean stays at the depth-3 level 5.59·10⁻³, and the row set reaches 16 % of the cycle edges. The LP is degenerate and its cycles are long: a cycle outside the row set can sit ~10⁻⁴ below the max mean, so every move activates new ones. eps3's phase 1 (one first-order pass over all rows) picks the right 0.7 % at once (unit 112: 3.37 M of 504 M, then +36 k, +7 k, +353). So keep phase 1 and shrink its storage: a CSR product (dst int32 + letter, ~5 B per edge, vertex states per vertex) plus float32 duals, ~10–17 B per edge, in place of the host build's ~500 B per edge | the 165 under 100 GB | ◐ design |
| E.5 | Dantzig–Wolfe cycle generation with stabilization | only if the row set outgrows a device | deferred |
| E.6 | Lean data step at scale: shards read the same files as the exact check; sharded `decide` or a verified checker | the trust base | when K(W*) is known |
| C.1 | exact gauge at depth 5 on the 69 | whether depth closes the depth-4 gap | ◐ 2026-12-13: no result. The exact gauge LP at depth 5 (45.8 M triple vertices; 3 128 219 rows, of which 2 603 276 gauge rows; 2.4 M columns) did not converge in PDLP within 6 h. Deprioritized: the restart product, the same desynchronization mechanism, closes exactly at depth 5, and the hybrid route needs no row-dependent cuts. GPU PDHG if gluing is ever needed |
| C.2 | cycle classes of the restart dual (co-cyclic or phase-split) | [conj:commoncause], restart half | ☐ cheap |
| C.3 | do the 5 drifting depth-4 walks occur in G-configurations? | [conj:sync] | ☐ |
| C.4 | interface LP (synchronized, [prop:grid]) between a joint certificate and Out₀ | the fallback | deferred |
| C.5 | **the outside bound for everything outside G** (2026-12-13): the coupled depth-0 LP on the 2 969 classes outside the 134 ground-state classes (the 2 938 outside + the 31 charged, vacuum included) | whether (G2) can be taken relative to G instead of Y* | ☑ local: the same value as Out₀, **η = −1/43 exact** (`results/local/noG2969_depth0_coupled_eta-1_43_exact.npz`; independent BF check 28 sweeps; control −2/43 fails). So a period-2 configuration with no window in G has density ≤ ½ − 1/86. The gluing then needs only G-regions and the proximity to G (W.6, TARGET=G). **In Lean (2026-12-13)**: `period2_density_NoG_of_no_classes` (`GolDensity/StripG134Classes.lean`; data `StripNoG*`, split `StripNoGAdm0–7` against `StripG134`), standard axioms only: a period-2 configuration with no pair window in the 134 classes of G has density ≤ 21/43. 19 modules, 1.2 h locally, ≤ 13.3 GB each |

**Decision tree** ([SR §9], with our changes).

1. H.1 first: it is cheap and removes the memory ceiling.
2. S.5 decides whether A3 needs depth 5. If 0db6d's fake survives depth 5, decode it and test its
   bands for genuineness before anything else: that is the only place a counterexample on the sector
   could appear.
3. S.1 succeeds (small exact repairs): use it for every union and drop the centre LP. It fails:
   centre LPs on the cluster, with S.3/S.4 to keep K near 10⁵.
4. S.3/S.4 keep K near 10⁵ for the blowup groups: S.6 at depth 4 (5 for 0db6d). They do not: the
   final certificate is 10⁷-scale; run it on the cluster with S.1 and plan Lean accordingly.
5. After A3: the defect spectrum (F.1) decides the shape of the full-set attempt. All κ > 0 leads to
   F.2; zero-cost classes are decoded first (Programme III).
6. After the 165 (Lean) and `112`, follow [BS] as amended in section 4c:
   - B.3 first. It is cheap, and a depth step would shrink every later skeleton. Done: coupling does
     not move the sector a depth, but it closes vertical fakes (0caed) and certifies the outside
     phases below ½ at depth 0. Use it wherever a fake is vertical, and for every bound on the outside.
   - Unit `110` (B.2) next, on bigmem. Its size decides whether one joint certificate on core₁(W),
     with a bonus, is in reach at a useful depth. The tiered forms that keep a deep tier on the sector
     only (F.2, B.5) fail on size: a reset tier gives up the sector's own pruning.
   - The family costs (B.6) proceed on GPUs throughout.
7. After [WS] (2026-12-13): the main line is one certificate on W* (W.\*/E.\* tracks above). E.2
   first, because it tests the memory model on unit 103's real certificate. W.3/W.4 run locally in
   parallel. The gauge (C.\*) is a diagnostic and the fallback.
8. (2026-12-13, late) Final cores are loose (×31 per level), so K(W*, 4) ~ 10⁹–10¹⁰, and the
   joint set of a glued proof is most of W*. But the restart product of the 69 is **exactly η = 0 at
   depth 5**, which removes [WS obs:adaptive](b). The **hybrid** (the 165's depth-5 skeleton, total
   restart, read on all windows; sector-sized) becomes the main candidate. Unit `158` tests it on the 69
   first; then the 165's restart product at depth 5; then the full hybrid on the cluster.
9. (2026-12-14) **The hybrid is in doubt.** On the 69's own windows the hybrid is ≈ 0.0154 at depth 4,
   against 0.00104 for the restart product and 1/77 for itself at depth 2: every death is a free
   restart, and deeper runs die more often. A death credit is sound (deaths ≤ 4(2d + 3) × non-sector
   windows) but about 100× too weak. Its size would be fine: on all 3 103 classes the hybrid of G's
   skeleton (14× smaller than the 165's) has 5.7·10⁶ vertices at depth 3 and grows ×6–8 a level.
   - Unit `158`'s own-window job at depth 5 decides it. If η > 0 there, close the hybrid; the main line
     returns to [WS] (one certificate on W*, out of reach at ~10⁹–10¹⁰ skeleton states) and gluing (C.\*).
   - If η = 0 there, run G's hybrid on the 165's windows (the sector theorem with a 14× smaller skeleton),
     then on all windows at depth 5.
   - Later the same day: the hybrid's fake is **exact** (η ≥ 0.0154699 at depth 4,
     `search/strip_hybrid_fakelp.py`). The **cascade** (every depth 1..d, nested total restarts;
     `CASCADE=1`) provably has no restart fakes on the sector's own windows (η ≤ restart product), and on
     larger sets it ties every death to a non-sector window within d rows. It costs ×10–13 a level. Unit
     `159` asks whether it closes the desynchronized fakes at depth 4 (69, own windows). **Answer: yes**
     (PDHG η = 3·10⁻⁸; exact certificate: unit `161`). If it does, test
     the 559-class set at depth 4 (~3·10⁸ edges), then G on the 165, then G on all windows at depth 4
     (~5·10⁹ edges, a sharded build). If not, depth 5 is needed and the cascade is out of reach on all windows.
10. (2026-12-14, evening) **Main line: the coupled cascade of the 69 on all windows at depth 4.**
    - The cascade is a total automaton, so its certificate is sound on any window set
      (`GolDensity/StripTotal.lean`, `sound_table`). It closes at depth 4 on the 69's own windows
      (unit `159`; mass 0 on every restart edge, as the induction predicts).
    - The 69's cascade is 4× smaller than G's: ~8.5·10⁸ cycle rows on all windows at depth 4, unit
      112's scale.
    - It gives no depth outside the 69, so it must be **coupled**: uncoupled, the all-window value at
      depth 2 is ≈ 0.054 (own windows 1/77), the outside floor. Coupled, everything outside needs little
      or no depth: G's other 66 classes alone are exactly 0 at depth 0, and no-G is −1/43.
    - Steps:
      - C-a: unit `162` (coupled: all windows d3, G's windows d4, all windows d4).
      - C-b: extend the exact pipeline with coupling columns (g free in phase 1, unknowns in the exact
        rounding) and the checkers with a per-window integer weight. **Done at small scale
        (2026-12-14):** `strip_coupled_exact.py CENTRE_METHOD=eps3` with the cascade, and `implicit_bf`
        with `IMPLICIT_WX` (the 69's coupled cascade at depth 1 is exactly 2/145, certified twice;
        negative controls fail). Left: SYM folding of the g columns (needed only near 10⁹ rows). A fixed g
        taken from a sub-certificate does not transfer (the not-69 g sits at the box), so g stays free.
      - C-c: the exact certificate on the cluster (~8.5·10⁸ rows, SYM-folded). **Pipeline ready
        (2026-12-14):** `strip_group_cert.py COUPLE_C=1` puts the coupling into the folded lean eps3 pipeline
        of units 103/112 as zero-orbit-sum window adjustments, constant on the swap/vflip orbits
        (`search/strip_cpl.py`, 8 409 unknowns on all 3 103 classes), unknowns in the exact rounding too;
        `implicit_bf` checks the result with its own D4 orbit-sum test. Unit `163` (the certificate) and
        `164` (its independent check) are written; submit 163 once unit `162` shows the coupled value near 0
        on G's windows at depth 4.
      - C-d: Lean: export the cascade table (`tableStep`), the coupled certificate blocks as for no-G.
        **In progress (2026-12-14):** `GolDensity/StripCheck3C.lean` (the mask checker for `TabCert2C`,
        per-edge constant `eta − D χ(b) − cpl a b d`; builds, standard axioms); `strip_cpl.to_g` (the
        coupling as integer g_rot, g_flip, the form `TabCert2C.cplOK` checks); the sharded exporter
        `strip_lean_export3.py` with a coupled cascade mode (certificate with uD, `CASCADE_CLASSES`, FAST):
        total step (`sound_total`), tables cpl/G_R/G_F, window checks, density, and with `ALL_ADM=1` the
        admissibility split with an empty Y and `period2_density_<name>` for every period-2 configuration.
        Not yet: the SYM orbit checker for coupled certificates (without it the kernel checks ~4× more
        vertices than unit 106's A3x3 run per edge).
      **Chain ready end to end (2026-12-14, late):** the `strip-lean-export` unit takes `cascade_classes`
      and `all_adm` (export without soundness modules; manifest with the window-check and admissibility
      files; audit of `period2_density_<name>`), and `lean-blocks` units consume the manifest unchanged.
      Tested through both unit kinds on G minus 69 (own cascade, depth 3, coupled): identical modules,
      standard axioms. Without the SYM checker unit 163's Lean check is ≈ 4× unit 106's (~16 block units).
    - **Result (2026-12-15): it does not close.** Unit 162: coupled, all windows, depth 3, η ≈ 0.01709
      (own windows 0.00330); depth 1: 0.02069 (own 2/145). The mixing cost grows with depth (0.0069 → 0.0138),
      and unit 163's eps3 phase 1 diverges (no η = 0 point). Next: the classes of the mixing fake and the 69
      plus those classes as a proxy skeleton (below, "No rounding-ready point").
    - **Decision tree for unit 163** (the 69's coupled cascade, all 3 103 classes, depth 4, η = 0 exact):
      - Certified → unit `164` (independent `implicit_bf` with the D4 orbit test) → a `strip-lean-export`
        unit (`cascade_classes` S69, `all_adm`, ~660 GB bigmem) → `lean-blocks` units → the theorem for every
        period-2 configuration (`period2_density_<name>`). In parallel, optionally the coupled SYM checker
        (`StripSymC`, a new module: `certSC`, the coupling's swap/vflip invariance as a 2¹⁸ kernel check,
        `TabCert2C.density` for an orbit certificate) to cut the Lean check by ≈ 4×.
      - No rounding-ready point → read unit 162's coupled all-window values at depths 3 and 4 and the
        classes of the depth-1 fake (local, `DUAL_CLASSES`), then test the 69 plus those classes as a proxy at
        depths 2–4. If the mixing cost does not fall with depth, the outside classes of the fake join the
        skeleton (a cascade on 69 ∪ X), or are charged by a Peierls bonus.
    - If coupled all-window η stays > 0 at depth 4, decode the fake (where it lives decides between G's
      skeleton, a deeper cascade, or a Peierls bonus).
    - Risk (2026-12-14): 82 of the 126 ground-state witnesses mix the 69 with G's other 66 classes, so
      the 69's cascade restarts inside genuine ground states. Unit `162`'s G job (and locally depth 2)
      measures whether that costs anything. If it does, the skeleton must be G's (≈ 10× larger on all
      windows: ≈ 9·10⁹ cycle rows at depth 4, beyond one GPU without folding or a matrix-free solve).
      At depth 2, coupled, it costs 5·10⁻⁶ (0.0109463 on G's windows against 0.0109409 on the 69's own);
      uncoupled it costs 0.041 (0.05396 against 1/77), the whole uncoupled all-window floor. So the
      coupling, not the skeleton, carries G's other classes.

11. (2026-12-15) **The mixing floor.** The 69's coupled cascade on all windows levels off near η ≈ 0.017
    (depths 1–3: 0.02069, 0.01783, 0.01709) while its own-window value goes to 0 at depth 4.
    - The fake (`search/strip_cascade_fake_decode.py`, depth 1): the excess sits on dense 69 strips (75 % of
      the windows, mean χ +0.079); G minus 69 (17 %, χ −0.185) and outside G (8 %, χ −0.080) are sparse
      **balancers**: they complete the key balance and the rotation invariance the coupling imposes more
      cheaply than 69 strips can. At depth 2 the outside part is spread (207 classes; 115 for 95 %).
    - Proxies (depth 2, coupled, 69's cascade): the 69 plus the 13 heaviest depth-1 outside classes cost 0
      (= own); G plus the 20 heaviest outside-G classes give 0.012824 (27 % of the gap; outside G only 2.8 %
      of its fake). So the floor is collective: depth on a few added classes will not remove it.
    - Candidates:
      - (a) G's cascade (depth on G minus 69 as well): local proxy test running; on all windows at depth 2
        it is 32 M rows (a GPU hour), at depth 4 ≈ 3·10⁹ (one H200 for the solve, ~4× unit 163's host memory).
      - (b) **Taller strips**: bands of 4 rows (two rows of windows per strip, potentials on 3-row codes,
        256 letters). Gives every window, outside classes included, one more row of actual (not possible)
        context without a skeleton; a new pipeline. The all-window extension automaton is trivial at depth
        1 (K = 1), so depth on all windows adds nothing at depth 1; height is different information.
        **Tested at depth 0 (`search/strip_tall.py`, 2026-12-15): weak.** The 69: uncoupled 1/11 → 2/29,
        coupled 1/59 → 1/59 (no gain); all windows, coupled: 1/31 = 0.03226 → 0.03009 (679 842 tall windows,
        499 580 cycle rows, 289 s). Not pursued unless the skeleton route stalls.
      - (a′) **Units `167`–`169`** (2026-12-15): unit 166 shows the 69's cascade also pays for G minus 69 at
        depth 3 (G's windows 0.0067956 against own 0.0032972; at depth 2 it was free), so G's cascade is the
        next skeleton: 167 (the 69's cascade on G's windows at depth 4, exact), 168 (G's own cascade at
        depth 4, exact), 169 (G's cascade on all windows at depth 2, own at depth 3). Memory: unit 163 peaked
        at 81 GB for 7.5·10⁸ product edges (~110 bytes an edge in the lean folded pipeline), so G's cascade on
        all windows at depth 4 (≈ 3·10⁹) needs ≈ 330 GB of host memory and one H200 (≈ 4·10⁹ folded nonzeros).
      - (c) A Peierls bonus on the outside classes (density ≤ ½ − κ·f_out) is the statement itself, not a
        route to it.
      - (d) **Unit `170`** (written 2026-12-15, conditional): G's coupled cascade on all windows at depth 4,
        exact — the candidate certificate for the whole conjecture on G's skeleton. Submit only if `168`
        certifies and `169`'s all-window depth-2 value is well below the 69's 0.0178313. Size (local,
        2026-12-15): G's cascade on all windows has K = 16 903 / 117 473 / 871 005 runs at depths 2–4 against
        the 69's 5 030 / 34 135 / 213 122 (×3.4–4.1), so ≈ 3.9·10⁹ cycle edges at depth 4, ≈ 460 GB host and
        ≈ 86 GB on one H200; the unit asks 800 GB. Then `171` (written): the independent implicit
        Bellman–Ford check of `170`'s certificate (~10⁹ vertices, a 2³¹-slot table). The Lean export at this
        size needs a **streaming exporter** (the present one builds the product: ~660 GB at unit 163's scale,
        several TB here): potentials from `csrc/implicit_bf.c`'s fixed point (dumped keys and h), orbit
        representatives by key arithmetic, edges regenerated per representative. To be built once `169`
        says `170` is worth running. Units `155` and `157` were cancelled before starting (sacct, elapsed 0);
        not resubmitted: W* is off the main line and lh2500 is full with `167`–`169`.
      - **Result of `167`–`169` (2026-12-15): G's cascade does not remove the floor.** `169`: G's cascade on all
        windows at depth 2 is η ≈ 0.01577 against its own 0.00966 (gap 0.0061; the 69's: 0.01783 against
        0.01094, gap 0.0069), so depth on G minus 69 removes ~12 % of the mixing gap and the floor comes from
        the classes outside G. `167`: the 69's cascade has no η = 0 point on G's windows at depth 4. `170` is
        **not submitted**. `168` (G's own cascade at depth 4) looked feasible but the eps3 driver discarded
        clean unconverged phase-2 points; fixed. Not resubmitted: G is inside the 165, whose sector theorem
        is proved, so `168` mattered only as a step to `170`. Next: item 12.
      - **Lean side ready for a large coupled certificate (2026-12-15)**: `GolDensity/StripSymC.lean`
        (`vertOKSC`, `cplSymOK`, `edges_of_symC`, `density_sym`; standard axioms) checks one product vertex
        per orbit of {1, S, V, SV} with the coupling verified invariant under the letter maps; the exporter
        and `strip-lean-export` units take `sym` with `cascade_classes`. Test `Gm69s3`: 2 071 of 6 740
        vertices, builds, standard axioms — a third of the Lean vertex checks of the plain coupled mode.
      - **Write-up debt**: `paper/gol_density.tex` was last revised 2026-11-04 and has none of the strip
        sector programme (the 165-class sector theorem in Lean, the no-69 and no-G bounds, the ground-state
        set of exactly 134 classes, the cascade). **Draft (2026-12-15)**: `paper/drafts/strip_sectors_section.tex`
        (pair windows and excess, strip certificates, the 165 sector theorem, the ground-state set G, the
        outside bounds, mixtures as work in progress; compiles cleanly with the paper's preamble), for
        review before merging after `sec:period2`; its last subsection waits for item 12.

12. (2026-12-15) **Depth on the outside classes the fake uses.** The coupled cascade restarts on every
    window outside its skeleton, so outside-G windows get no depth, and `169` puts the floor outside G.
    - What does not help: potentials on 2- or 3-column blocks (the run state already fixes recent letters);
      pruning classes that never occur (97.6 % of the depth-2 fake's outside mass is on classes seen in
      genuine tori); taller strips (item 11b).
    - Adding the fake's outside classes to the skeleton is cheap. The depth-2 fake (unit `166`) uses 207
      outside-G classes (20 / 56 / 115 / 160 for 50 / 80 / 95 / 99 % of its outside mass); cascade sizes on
      all windows, K at depth 2 / 3: the 69 5 030 / 34 135; + 20: 5 897 / 36 357; + 56: 12 238 / 57 043;
      + 115: 27 233 / 102 746; + 207: 109 719 / 515 793 (G-based: 16 903 / 117 473 up to 331 391 at
      depth 2 and 3 729 884 at depth 3 for G + 207). Own windows at depth 1: the 69 2/145, the 69 + 20 1/59.
    - Depth 4 (local, 2026-12-15): K = 289 121 (69 + 56), 447 997 (69 + 115), 2 007 387 (69 + 207),
      against 213 122 for the 69. So a depth-4 certificate on all windows with the 69 + 115 skeleton is
      ≈ 2× unit `163` (≈ 1.6·10⁹ product edges, ≈ 180 GB host): one node.
    - **Unit `173`** (gpu, 12 h): the 69 + X_k cascade at depth 2, coupled, k = 20, 56, 115, on its own
      windows and on all windows, with the fake's classes. Decision: if the all-window value falls toward
      the own value as k grows, the route is the 69 + X cascade at depth 4 (K ≈ 0.5–2 M, the size of
      units `103`/`112`); if the fake moves to further outside classes at the same level, the floor is
      collective and the cascade route is closed.
    - **Unit `174`** (gpu, 24 h; 2026-12-15): the 69 + X20 and 69 + X56 cascades at depth 3, coupled, own and
      all windows. With the 69's cascade, depth 2 → 3 lowered the all-window value by only 0.0007; if it
      now falls by much more, the next unit is the exact depth-4 test (eps3 with its stop rule).
    - **Result of `173`/`174` (2026-12-16): class addition is collective.** All windows at depth 2:
      0.01783 / 0.01634 / 0.01566 / ≈ 0.01486 for k = 0 / 20 / 56 / 115; depth 2 → 3 for 69 + X20 only
      ≈ −0.0005. About −0.001 per doubling of k: not a route to 0.
    - **Information, not pruning.** On all windows the cascade never rejects; it helps by giving the
      potentials information. **Unit `175`**: a second cascade (X207's) side by side with the 69's
      (`SKEL2_CLASSES`, sound as a product of total automata), on the proxy G + X207 (which reproduces the
      all-window depth-1 value, 0.02068) and on all windows at depths 1 and 2. A local run on the proxy is
      under way. (Correction: the all-window depth-1 extension automaton has K = 112 526 and prunes; it is
      not trivial. Its up × down product, ~4.7 M states on 44 919 windows, is too large for a product graph.)
    - Certified bounds meanwhile: `strip_coupled_exact.py X0=` turns any saved PDHG point into an exact η
      bound. Best value in hand: the 69 + X115 cascade on all windows at depth 2, η ≈ 0.0148551, i.e.
      density ≤ 0.50743 for every period-2 configuration against 0.50825 in Lean. **Unit `176`** reruns it
      with `SAVE_X`; then X0 certification (52 M cycle edges), `implicit_bf`, and a Lean export of ~2.7 M
      product vertices (tens of blocks against unit `106`'s 4 216).

13. (2026-12-16) **Decode the floor, then add the information that separates it** ([CA], section 4e).

    | # | task | decides / stop when | status |
    |---|---|---|---|
    | 175 | secondary cascade 69 d1 × X207 d1 (proxy; all windows d1, d2) | proxy ≤ 0.0172 proceed; ≤ 0.0190 screen; else close class-based cascades | ◐ running |
    | D.1 | depth profile of the fake (69 mass by distance to restarts) | [CA conj:thinslab] | ◐ depth 1: 50 % within 4 columns, 41 % far (own fakes); depths 2–3 from `178` |
    | D.2 | one- and two-row extension of the fake's cycles; least forbidden width | whether sound pruning attacks the fake | ☑ depth 1: 23.8 % non-extendable, all mixed, contribution −0.006 (balancers), widths 4–6; all windows with D_5: depth 2 26.5 % (width 6: 18.1 %), depth 3 26.0 % (width 6: 15.2 %); `182` measures D_6, D_7 |
    | D.3 | separation profile sep_n, n ≤ 8, plain and after restarts | which information separates | ☑ depth 1: order 4–5, stripe words over {5, a} |
    | D.4 | lift screening of candidates on the fake's support | drop factors that cannot help | ☐ (direct proxy solves are cheap enough so far) |
    | D.5 | brackets: warm-started certified upper bounds, exact restricted fakes | efficiency of survivors | ☐ |
    | I.1 | forbidden-factor pruning D_w (`FORBID=w`, `search/strip_forbid.py`) with the 69's cascade, proxy then all windows | sound pruning on all windows | ◐ all windows: D_5 → D_6 at depth 3 0.0121 → 0.0098442; D_7 at depth 2 ≈ G's value; at depth 3 the D_6 fake still has 8.7 % non-extendable by one row (widths 7–12), 18.7 % by two, both balancers; D_7 is 4× the product |
    | I.2 | stripe-word memory (last 4–6 letters over {5, a}, `WORDS`) | horizontal separation | ◐ with D_5 at depth 1: proxy 0.01430, G 0.01382, own 2/145: 93 % of the gap |
    | I.3 | recency counters, scars | death-conditioned separation | ◐ G's windows depth 3: memory closes 40–65 % of the gap to own (best: the dying run's depth-1 component as label, ≈ 0.0040); parity nothing; all windows: −0.0009, the outside-burst excess untouched; unit `197` |
    | I.4 | secondary cascades chosen by screening | only if `175` passes | ☐ |
    | I.5 | abstract joint extension E^α_j | thin slabs head on; the limit of D_w | ☐ next if D_w helps but saturates |
    | I.6 | the loop with efficiency accounting (in product rows) | the route to an all-window certificate | ☐ |
    | Y.1 | separation orders of every decoded floor fake | [CA q:sepgrowth] | ◐ depth 1: 4–5 |
    | Y.2 | domino coupling, tall strips, proxy depth 0 | pair-level rotation consistency | ☐ deferred |
    | Y.3 | Peierls dual at small β on the proxy | cheapest defect geometries | ☐ deferred |
    | V.1 | certified general bound, `implicit_bf`, Lean | a better bound in Lean | ☑ **depth 3 in Lean: `period2_density_Bnd3`, density ≤ 0.504346788** (2026-12-24, units `196`, `200`, `205`, standard axioms; depth 2 was `period2_density_Bnd2`, 0.506330520) |
| V.4 | Lean soundness of forbidden-factor pruning | pruned certificates in Lean | ☑ 2026-12-19: SimCert of D_w^up + ProdCert of the split skeleton (`search/strip_lean_forbid_sound.py`), standard axioms |
    | V.2 | certify every new best all-window point by `X0=` | a bound ladder | ☐ |
    | V.3 | the strip-sector section into the paper | write-up debt | ◐ draft `paper/drafts/strip_sectors_section.tex` |

    **Unit `178`** (gpu, 24 h): the 69's coupled cascade × D_5 on all windows at depths 1–3, against G's
    windows × D_5 at the same depths, duals saved (sparse) for D.1–D.3. (It replaces `177`, plain duals: those
    are mostly the mass D_5 removes.) **Unit `179`** (gpu): D_5 × the last six letters over {5, a} at depth 3
    on the 69's own windows, G's windows and all windows. **Unit `180`** (gpu, exact): the second form of the
    candidate certificate, the 69's cascade × D_5 × that memory on all windows at depth 4 (≈ 1.16× unit
    `163`), folded eps3 with exact rounding and the phase-1 stop rule; η = 0 there is the conjecture (after the
    independent check and the Lean export).

14. (2026-12-24) **Close the sea, then drive the slope to zero** ([SG], section 4f).

    | # | task | decides / stop when | status |
    |---|---|---|---|
    | Q.1 | sea value of the core with D_6 inside G's product (its 68 classes in G; `201`, `212`) and inside all windows (all 69; `202`, `213`) | positive at depth 4: no all-window or G run with this core and pruning can close; go to Q.2 | ☑ depth 3: 0.0024721 / 0.0032835; depth 4: **0 / 0, exact** |
    | Q.1′ | own values of the 69 at depth 3 with D_5, D_6, D_7 (`207` and local runs) | the true floor of the depth-3 tables | ☑ none 0.0032973, D_5 0.0032256, D_6 0.0032255, D_7 0.0030531; with dominoes and D_6 **0.0028443** (without `0x09d4e`: 0.0024350, with dominoes 0.0017968) |
    | Q.2 | the cascade of G⁺ (135 classes) as the skeleton, D_6 (`221` on G⁺, `222`, `224` on all windows) | triggered: `204` stayed near 0.0004 | ◐ **adopted**: G⁺ without memory 1/54 → 0.0134401 (depth 1), 0.0109409 → 0.0093492 (depth 2), 0.0032952 at depth 3 (best with the 69's cascade: 0.0038881 with run1 memory), **0 at depth 4** (floating), also as a sea inside the all-window product (`225`); all windows at depth 1: 0.0142495 |
    | Q.3 | slope LP: G's windows with T = the 69 (`203`), then all windows at depths 2 and 3 with T = G⁺ (`209`) | replaces η as the measure of progress; if it does not fall from depth 2 to 3, depth is not the route | ◐ G, depth 3, M = 50: V(1/50) = 0.0045077, λ = 0.0098; `209` queued |
    | Q.4 | share of outside windows in every saved dual | baseline for Q.3 | ☑ in the research log |
    | N.1 | live-suffix restarts, alone and × cascade (`206`) | keep if below 0.0037 on G's windows at depth 3 | ✗ dropped: with G⁺'s cascade no strip on G⁺ restarts any more |
    | N.1′ | run1 memory at depth 4 on G's windows (`204`) | ≤ 10⁻⁵ (the sea is 0): `199` with run1; else Q.2 | ✗ 6:3:j stays at 0.0003–0.00045 → Q.2 |
    | N.2 | look-ahead counter (`LOOKAHEAD=1`) on G (`210`) and on all windows (`211`) | keep if it gains half of what 6:1:none gained | ✗ beside memory: G, depth 3: 0.0054825 → 0.0049902 without memory, 0.0043127 → 0.0040369 with 6:3:j, 0.0037372 → 0.0036476 with 6:3:run1 |
    | N.3 | burst-tolerant extension, b ≤ 5, depth 2: count states | stop above 5× the plain size | ☐ |
    | N.4 | lazy forbidden words of widths 7–12 | – | ✗ by the rule for `198` |
    | U.1–U.2 | four-row patterns: domino coupling solved directly instead of by cuts (`search/strip_domino.py`; `215`, `217`, `221`, `222`, `224`) | proceed if the gap to G's value halves | ◐ **adopted**. With G⁺'s cascade: G⁺ 0.0133779 / 0.0088067 / 0.0026330 at depths 1 / 2 / 3; **all windows at depth 1 0.0133780, the core's own value, with the dual entirely on the core**; at depth 2 0.0095 (G⁺ 0.0088067); depth 3 running |
    | U.3 | X207's cascade as a summand (`search/strip_additive.py`) | half of the product's gain | ✗ 2 % |
    | O.1 | best genuine slope on tori to 108 cells (`search/genuine_slope_sat.py`) | a torus with Σχ = 0 and an outside window: G⁺ is not the whole ground state; Σχ > 0: the conjecture is false | ☑ 111 tori: none with Σχ = 0 and an outside window (30 decided, 81 timed out); −0.05 (6 × 8, 5 × 14) is the best known |
    | O.2 | finite closure on paper | – | ☐ |
    | V.1 | unit `196` in Lean: export `200`, kernel check `205` | `period2_density_Bnd3`, density ≤ 0.504346788 | ☑ `205` |
    | V.2 | certify `198`'s D_7 × 6:3:j point (≈ 0.50392) | only if V.1's Lean cost is acceptable at 2× the size | ☐ |

    **Current order (2026-12-25).** The background is settled: the sea of G⁺ has an exact η = 0 certificate at depth 4 (`229`, checked by
    `250`). What is left is the price of outside windows, and the all-window value (0.0066 at depth 4) sat above 0 because the potentials
    forgot too much, not because of the class set. (a) **Split where the dual breaks flip invariance** (`search/strip_split.py`; units `256`–`258`):
    each round gives φ one more column of memory exactly where the last optimum needs it. Follow the value against the number of rows:
    does it head to 0? (So far 0.0023 at 71 M rows, `260`, falling like rows^−0.6; a fit with a positive limit is as good, so this is open.
    Lower bounds from a subset of the rows can fall to 0 without meaning anything, `263`; only all-row values count.) (b) If it does: an exact η = 0 certificate on all windows by the center/tight-row route (`strip_group_cert.py`), then Lean.
    That needs an explicit automaton in the Lean export (the soundness proof asks only for a map onto split D_6 and totality otherwise),
    and split D_6 in the loop from the start. (c) A stall above 0 would *not* show that three rows are too few
    (corrected 2026-12-25; earlier versions of this item said so): with unlimited memory the three-row value is the true maximum
    (paper `prop:thin`, Lean `Thin.tendsto_c2thin`), so its limit is 0 exactly when the period-2 conjecture holds. A stall means memory in the wrong
    places. What is open is whether the value **is** 0 at some finite memory, as it is for G⁺'s windows at depth 4 (`229`). A fourth row (dominoes, `215`)
    or the relational skeletons of [SG] can only make the same value cheaper to reach. (d) Bounds on the way go to
    Lean when they pay for a kernel check (`271`: 0.501071453, ☑ `period2_density_Bnd5`).

    **Update (2026-12-25, night): letters belong inside the loop, and X is closed.** Giving every state the last 3, 4, then 5 letters *at every split* (`hpc/tools/mixl.sh`) needs 1.2 × fewer rows than the loop without them
    at 0.006, 1.9 × at 0.002, and takes X to **0 at 4.9 M rows**; without letters X stood at 0.00012 at 24.3 M. The 0 is exact and independently checked (section 2). So (iii) below is answered (`278` is not needed), and defects can be
    paid for at finite memory. **On all windows it gains too, a few rounds after a letter is added** (`gl-all-letters`, V100): 0.00355 at 27.9 M rows, 0.00257 at 41.2 M, 0.00231 at 46.8 M (KKT 2·10⁻⁵), 0.00195 at 59.9 M; without letters 0.0035 took 35.5 M and 0.0028 took 51 M.
    So 1.3 × fewer rows at 0.0035, about 1.5 × at 0.0023, and the exponent is 0.7–0.8 instead of 0.5–0.6. Order now: (a) this loop to what 16 GB hold; (b) its continuation on an H200 (`281`) replaces `277`, which adds the letters once, to a table grown without them; (c) X in Lean ☑ (`X47s_sector_density_half`); X ∪ the 165 (212 classes) ☑ exact with X's table and ☑ in Lean (`U212_sector_density_half`).
    (d) **Enlarging a closed sector** (new, 2026-12-26): X's table on G⁺ + 216 ∪ the 165 (379 classes) reads 0.0011, and the letters loop from there 0.00068, 0.00032, 0.00020, 0.00014, 0.00009 at 23.4 to 37.2 M rows, 0.00002–0.000045 at 48.1 M, 0.000008 / 0.000025 at 62.2 M (KKT 1.7·10⁻⁵, hardly moving over 11 000 more iterations), and **0 in floating point at 80.5 M rows** (round 8, lean solver: primal 1.3·10⁻⁸, dual −8.6·10⁻⁷, KKT 3.0·10⁻⁶ after 25 856 iterations). ☑ **Exact and independently certified** (section 2; `hpc/tools/exact_fast.sh`, which needs no sparse matrix of all rows). All windows solved on this table as it is (515.0 M rows) told nothing: 22 of 32 M vertices had no warm value, η 0.30 after 10 000 iterations. The generic all-window loop is ahead, so `282` is dropped unless (e) and (f) stall.
    Not shown: that all windows reach 0. X did so only after the fifth letter.
    (e) **The lean solver** (new, 2026-12-26; `FAST=1`): 17 bytes a row and 0.046 s an iteration at 80 M rows, so the V100 holds about 6.5·10⁸ rows instead of 10⁸. All windows with five letters (`281`'s run) therefore go on here (`gl-all5`): 149.3 M rows after the fifth letter, then 18 % more a round. The gate of `281` holds: judge after five rounds. Rounds (primal / dual, KKT 6–9·10⁻⁵): 0.00144 / 0.00154 at 149.3 M rows, 0.00091 / 0.00100 at 210.7 M, 0.00057 / 0.00063 at 296.4 M, 0.00025 / 0.00032 at 416.4 M, 0.00012 / 0.00017 at 584.3 M, **0.000010 / 0.000037 at 692.2 M** (round 10, 17 920 iterations, KKT 3.9·10⁻⁵; the size limit of the card). The exponent grows from −1.3 to beyond −2: the bend that X and the 379 classes showed before they closed. With kernels for the φ columns an iteration takes 11.7 ms at 80.5 M rows and 13 ms at 149 M.
    (f) **Refine generously, then merge back** (new, 2026-12-26; `search/strip_coarsen.py`, `MERGE=` in the loop). The loop only ever added memory. On solved tables the current dual uses little of it: with 1 % of the use given up, X's closed table keeps 6 % of its states and 43 % of its rows, the 379 classes' 11 % and 33 % (26.7 M rows), the five-letter all-window table 34 % and 63 % (94.5 M).
    This is an estimate from one dual, not a bound, and the solves decided it (2026-12-26). **Above 0, merging in every round keeps the value:** all windows, round 1, 149.3 → 94.5 M rows at the same 0.00144 / 0.00147; X in the loop (`gl-mergeX`) 0.00086 (converged) at 1.83 M rows and 0.00044 / 0.00048 at 2.11 M, where the loop without merging needed 3.9 M for 0.00107.
    **At 0 only a mild merge keeps it:** three passes 0 within tolerance (X at 4.0 M rows, the 379 classes at 53.6 M), eight passes 0.0022 and 0.0025, because the dual at 0 is far from unique. **Adopted for all windows** (`gl-allM`, from round 3 of `gl-all5` merged to 149.2 M rows): 0.00071 / 0.00078 at 176.9 M rows, 0.00059 / 0.00064 at 190.2 M, 0.00042 / 0.00047 at 207.8 M, 0.00016 / 0.00023 at 345.0 M, 0.00005 / 0.00013 at 437.7 M, 0.000024 / 0.000076 at 490.3 M, **−5·10⁻¹⁰ / −4·10⁻⁸ at 558.0 M: 0 within the solver's accuracy** (rounds 1, 2, 3, 5, 7, 8, 9; round 9 solved further to KKT 10⁻⁷; floating point, not a certificate), about 30 % fewer rows than `gl-all5`. X in the loop closes at 2.39 M rows (4.92 M without). A merge gives up at most 2 % of the value (`MERGE_ETA`): with a fixed 1 % of the importance the 379 classes lost a fifth of the value in every round and stalled at 0.00009; with the cap 0.00005, then 0.00003.
    It keeps states apart that lie over different states of D_4 × the forbidden words, so its tables stay checkable and exportable. Next: this loop to 0 or to what 16 GB hold (about 6.5·10⁸ rows); the same loop on the 379 classes from their round 3 (`gl-U379M`), for a closed table small enough for Lean.
    (g) **Beyond the card** (new, 2026-12-26; `ROWGEN=theta`, `FL.solve_rows`): iterate on the rows with slack below theta only and look at all rows now and then; all rows then need 5 bytes each on the card instead of 17. On X (round 38 from round 37's point, TOL 2·10⁻⁶) all three runs end at 0 within 3·10⁻⁷: all rows 11 392 iterations, theta 0.1 35 % of the rows and 8 000 iterations, theta 0.02 18 % and 8 896. On all windows, round 9: 63.7 M of 558.0 M rows (11 %) from its own point, half the card.
    (h) **The exact stage at this size** (2026-12-26): phase 2 holds its rows in 21 bytes instead of about 100 (`EdgeOperator`, the same matrix), and the independent checker can start from the certificate's potentials (`H0=`; only a hint, the graph is built and every step checked as before).
    **If all windows read 0:** exact stage (`exact_fast.sh`), independent checker (some hours here), then export and Lean check on a many-core node (about 25 times `284`). **If not at 10⁹ rows:** certify the best round as a bound.
    **Stop rule:** two successive rounds that lower the dual by less than 5 % for 15 % more rows: then letters again or a sixth letter before more size.

    **Next (2026-12-25, evening; waits for lh2500, which is drained).** (i) `273`–`275`: density ≤ 0.500595868 in Lean (`period2_density_Bnd6`). (ii) `277` (replaces `276`, cancelled before it started): `260`'s round 24 with four letters of memory in every state, 284.7 → 298.8 M rows, then its loop on to about 1.0·10⁹ rows on one GPU (one, because the two-GPU run `272` hung when a GPU failed). On X, round 26, the same step lowered the exact bound from 0.003135 to 0.002236 for 5 % more rows; at round 45 the CPU run did not converge and shows no gain in exact numbers; on all windows it is not known. X = G⁺ + 47 classes left the square-root law near
    6 M rows and reads 0.00017 at 21.5 M; all windows need 18–41 times X's rows, so the same bend is due between 0.2 and 1·10⁹ rows. **Gate:** if the value at 10⁹ rows is on rows^−0.5 (0.0006) or above, splitting alone does not close the plane at a size that can be certified, and the
    next ingredient has to treat the outside windows differently. (iii) `278`: X itself to 0 with five and six letters of memory (25.4 and 27.3 M rows, from round 67's 0.00012–0.00015), then its exact certificate (`hpc/tools/exact0.sh`): the first closed window set with defects. Closed as shortcuts: small steps, trial splits, one-sided memory, carrying X's table to more windows. In reserve: the mirror coupling (2–7 %, needs a new lemma in Lean).

    **Earlier order (2026-12-24, evening).** (a) `221`, `225`: G⁺ at depth 4 with its own cascade is 0 in floating point, alone and
    as a sea among all windows (☑; an exact certificate is still to be made). (b) `222`, `224`: does the all-window value stay
    near the core's? Depth 1 yes, depth 2 +0.0007, depth 3 running. (b′) `227`, `228`: G⁺ plus the 47 or 216 outside classes that
    carry half or 90 % of the outside mass of `222`'s dual. If this proxy is not 0 at depth 4, depth 4 cannot close. (c) If all hold: an all-window certificate at depth 4 by
    row generation. Solve on G⁺ and the violated rows only, and check all rows with an implicit product (vertices in
    a hash table, edges regenerated, as `csrc/implicit_bf.c` does). The rest of this item is the earlier order.

    **Order.** (1) ☑ Q.1 decided the core: the sea is 0 in the all-window product, so keep the 69 and go on with
    `204`, then `199` with the best factors. (2) At depth 3 compare N.1, N.2 and
    U.2 on one scale, the slope on all windows; take the best two to depth 4. (3) An all-window depth-4 run needs
    both a zero sea (☑) and a depth-3 slope well below 0.05.

**Programmes II–V** (HB structure, ground states and finiteness, transfer principles, search
discipline) are unchanged from the archived roadmap and are not the current focus. Their open items:
local absorption without rotors (0.5, ◐); the rotor core S8; A∞ finiteness and `0x09d4e` (now
folded into F.1); the discrepancy ratio (☑ no growth).

## 6. What the cluster is asked

Units are in `hpc/units/`; status in `hpc/README.md`. `hpc/submit.py` generates the script; the user submits it,
or a session that the user has allowed to manage jobs does (`--submit`; since 2026-12-24).

**Current (2026-12-24).** All on one node (4 H200, 192 CPUs, 1.5 TB).

| unit | state | what it decides |
|---|---|---|
| `193_strip_cascade_S69_all_scar_f6_d3` | ☑ 0.0089162 | memory on all windows: −0.0009 |
| `194_strip_cascade_S69_G134_d4_f6_float` | ☑ ended at its iteration cap: 6:1:none ≈ 0.0004–0.0007, without memory ≈ 0.0024 (neither converged) | depth still lowers G's excess, but does not visibly reach 0 |
| `196_strip_cascade_S69_all_d3_f6j_bound` | ☑ exact: η ≤ 72927/2²³, density ≤ 0.504346788 | V.1 |
| `197_strip_cascade_S69_scar_run1_d3` | ☑ 6:1:run1 0.0039919, 6:3:run1 **0.0037372** | N.1 |
| `198_strip_cascade_S69_all_d3_f7` | ☑ D_7 0.0085543, D_7 × 6:3:j **0.0078399** | pruning is saturated |
| `199` | written, **not submitted** | waits for a zero sea and `204` |
| `200` | ☑ Lean export of `196`, `implicit_bf` CERTIFIED | V.1 |
| `201_strip_sea_S69_G_d34` | depth 3 ☑ 0.0024721 (the 68 core classes in G); its depth-4 job cancelled (too slow to tell 0 from 5·10⁻⁴) → `212` | Q.1 |
| `202_strip_sea_all_d3` | ☑ T = the 69 0.0032835, T = G⁺ 0.0055905 | Q.1 |
| `203_strip_slope_G_d34` | M = 50 ☑ V(1/50) = 0.0045077; the rest cancelled | Q.3 |
| `204_strip_cascade_S69_G134_d4_run1` | 6:3:j between 0.00031 and 0.00045 after 93 000 iterations; stopped | N.1′ → Q.2 |
| `205_lean_all_Bnd3` | ☑ **all modules, axiom audit standard** (3.9 h, 24 jobs, blocks up to 15 GB) | `period2_density_Bnd3`: density ≤ 0.504346788 |
| `206_strip_suffix_G_d3` | ✗ cancelled (superseded by `221`) | N.1 |
| `207_strip_own_S69_d3_pruning` | ☑ none 0.0032973, D_5 0.0032256; the rest done locally, job cancelled | Q.1′ |
| `208_strip_sea_all_d4` | ✗ cancelled (superseded by `213`) | Q.1 |
| `209_strip_slope_all_d23` | ✗ cancelled; to be repeated with G⁺'s cascade | Q.3 on all windows |
| `210_strip_lookahead_G_d3` | ☑ 0.0049902 / 0.0040369 (6:3:j) / 0.0036476 (6:3:run1); cap 2 dropped | **N.2**: closed, little beside run1 |
| `211_strip_lookahead_all` | running | **N.2 on all windows**, against 0.0078399 |
| `212_strip_sea_G_d4_exact` | ☑ **exact η = 0** (the 68 core classes in G) | Q.1 at depth 4 inside G's product |
| `213_strip_sea_all_d4_exact` | ☑ **exact η = 0** | Q.1 at depth 4: **the gate for all-window depth 4 is open** |
| `214_strip_mirror_own` | ☑ 0.0107692 on the 69 at depth 1, at 160× the edges | two-sided cascade: closed |
| `215_strip_domino` | G: depth 2 0.0104528, depth 3 0.0044224; all windows at depths 1–2 running | U.1–U.2 |
| `216_strip_domino_all_d3` | on hold: first the skeleton of G⁺ (`222`) | U.1–U.2 on all windows at depth 3 |
| `217_strip_Gplus_d3_factors` | ☑ dominoes 0.0045332, run1 0.0038881, both 0.0033386 | factors on G⁺ with the 69's cascade, depth 3 |
| `218_strip_Gplus_d4_scar63run1_exact` | ✗ cancelled after `204` | N.1′ |
| `219_strip_Gplus_d4_scar63j_exact` | ✗ stopped: no η = 0 point (minimum slack −0.009 after phase 1), as `204` shows | N.1′ |
| `220_strip_domino_Gplus_d4` | ✗ cancelled (superseded by `221`) | – |
| `221_strip_skelGplus_d4` | ☑ G⁺, window coupling: depth 3 **0.0032952**, dominoes 0.0026330; depth 4 **0** (8.8·10⁻¹⁰, KKT 2.5·10⁻⁷, floating). Stopped before dominoes at depth 4 (not needed) | Q.2: is G⁺ closed at depth 4 by its own cascade? |
| `222_strip_skelGplus_all` | ☑ depth 1 window 0.0142495, dominoes **0.0133780** (exact bound); depth 2 dominoes 0.0095037–0.0095179 (stopped at KKT 1.4·10⁻⁵) | Q.2 + U.1: all windows with G⁺'s cascade |
| `223_strip_skelGplus_all_d3` | ✗ replaced by `224` | – |
| `224_strip_domino_skelGplus_all_d3` | ✗ stopped (0.4 s per iteration, far from converged after 9 000); replaced by the matrix-free solver | all windows, depth 3, dominoes: the next certified bound (now 0.504346788), and does the value stay near G⁺'s 0.0026330? |
| `225_strip_sea_Gplus_all_d4` | ☑ **0** (4.6·10⁻¹⁰, KKT 2.9·10⁻⁷, floating; 440 M cycle edges, 12.3 M after the partner filter) | the sea of G⁺ inside the all-window product at depth 4: the gate for an all-window certificate there |
| `226_strip_margin_all_d1` | ☑ μ = 0.0226 at η = 0.0133782, μ = 0.0461 at η = 0.02 | Q.3 with the new factors: what an outside window can pay for, depth 1 |
| `227_strip_proxyX_d2` | ☑ G⁺ + 47 classes: 0.0088785; G⁺ + 216: 0.0093399 | does a small proxy carry the all-window excess at depth 2? (47: a tenth of it; 216: three quarters) |
| `228_strip_proxyX_d34` | ✗ stopped: replaced by `235` and `239` | – |
| `229_strip_sea_Gplus_all_d4_exact` | ✓ **exact η = 0** (4.6 h; 439.7 M cycle steps checked) | the exact certificate for the zero of `225`: patterns with only G⁺'s windows have density ≤ ½; independent check in `250` |
| `230_strip_implicit_all_d123` | ☑ depth 1 0.0142478 (D_5), depth 2 0.0101709–0.0101859, depth 3 **0.00833–0.00838** (stopped at KKT 7·10⁻⁵) | the matrix-free LP (`search/strip_implicit_lp.py`) on all windows, window coupling |
| `231_strip_implicit_all_warm` | ☑ depth 1 with D_6 **0.0133762**, all of the dual on the core; a primal warm start does not shorten the solve | each depth started from the one before |
| `232_strip_implicit_all_D7` | ☑ depth 2 with D_7: 0.0098948–0.0099161 (G⁺: 0.0092657); depth 3 dropped | does D_7 remove the outside windows? No |
| `233_strip_implicit_all_d4` | written, not submitted: with G⁺'s cascade it cannot reach 0 | all windows at depth 4 |
| `234_strip_implicit_all_skel2` | ☑ a separate depth-1 cascade of G⁺ + 47: 0.00947–0.00954 | information across outside windows |
| `235_strip_implicit_X47` | ◐ depth 3 on X: G⁺'s cascade 0.00436–0.0045, X at depth 1 and G⁺ below **0.00351–0.00366** (G⁺ alone 0.0032952). Ablation at depth 2: exact one-row pruning gains nothing (0.0101), D_6 gains through the memory of φ (0.0095). The rest dropped: `238` answers it on all windows | skeletons compared on G⁺ + 47 and G⁺ + 216 |
| `236_strip_implicit_all_mixed` | ☑ depth 2: depth 1 from X, depth 2 from G⁺ 0.00960; X at both **0.00923–0.0093** | cascades of larger sets |
| `237_strip_implicit_all_d3` | ✗ stopped at 0.0077 (primal, rising) – 0.0088 (dual, falling), KKT 1.1·10⁻³: at most a tenth better than G⁺'s cascade | depth 3, X at depth 1 and G⁺ below (178 M rows) |
| `238_strip_implicit_all_d3_XXX` | ✗ stopped at 0.0064–0.0076 (KKT 1.1·10⁻³, checkpoint kept) | depth 3 with X's full cascade (435 M rows): better than G⁺'s 0.0083, far from G⁺'s own 0.0033 |
| `239_strip_implicit_X47_d4` | ☑ stopped at 0.000014 (primal) – 0.00065 (dual), still falling (KKT 6·10⁻⁴, checkpoint kept). **Undecided** (corrected 2026-12-25): the primal figure is not a bound while its rows are violated by 5·10⁻²; at depth 3 it rose from 0.0004 to 0.0019 as the solve converged | the gate for depth 4 |
| `240_strip_implicit_all_cost` | ✗ 0.00989–0.01002 at depth 2 for 2.3× the rows of G⁺'s cascade (0.01018) | cost-counting depth-1 automaton: closed |
| `241_strip_implicit_all_keep` | ☑ 0.01156 with a fixed list (10.8 M rows): the fakes move to the forgotten runs | truncated cascade |
| `242_strip_implicit_all_loop3` | ☑ 0.00825 → 0.00766 → **0.00738** (primal) in three rounds with 35–41 M rows; the full cascade (435 M rows) 0.0064–0.0076; stopped for `244` | **truncated cascade grown by sampling the dual** (depth 3, X's classes) |
| `243_strip_implicit_all_loop3Y` | ✗ 0.01034 → 0.00900 → 0.00859 (31–61 M rows), stopped | the same with 351 classes, whose full cascade cannot be built |
| `244_strip_implicit_all_loop4X` | ✗ 0.00743 → 0.00672 → 0.00642 → 0.00630 → **0.00617** (62–91 M rows), levelling off; stopped, its lists go to 248 | **all windows at depth 4** with X's classes, truncated |
| `245_strip_implicit_all_loopG4Y2` | ✗ 0.00822–0.00847 (110 M rows), stopped | G⁺ at depths 1–4 and the 351 classes at depths 1–2 side by side (`CASCADE_PARTS`) |
| `246_strip_marked_all_d2`, `247_strip_marked_all_d2_full` | ✗ void: the run lists kept the marked component switched off | meant to test **marked strips**; the values are the unmarked cascade's |
| `248_strip_implicit_all_d4_bound`, `255_…_q23` | ✓ **η ≤ 13831/2²¹ = 0.006595135, density ≤ 0.503297567**, exact, checked independently | 244's skeleton with split D_6; 255 is the 2⁻²³ rounding for Lean |
| `249_strip_marked_X47_d3` | 0.00411–0.00491 after 60 000 iterations (113.2 M rows), not converged | **marked strips**, first real test on the proxy X47 at depth 3 (0.00436–0.0045 without marks) |
| `252_strip_marked_X47_d3_long` | ✗ stopped at 0.00406–0.00453 | 249 continued: marks gain at most a few 10⁻⁴ for 8 × the rows; closed for now |
| `253_strip_lean_export_Bnd4`, `254_lean_all_Bnd4` | ✓ exported (797 block files, 1.11 GB); kernel check ✗ stopped after 207 good blocks, replaced by `271` (a better bound) | the Lean theorem `period2_density_Bnd4` for that bound |
| `250_strip_bf_implicit_sea_Gplus_d4` | ✓ **CERTIFIED** (213 sweeps) | independent check of 229's certificate (the sea of G⁺, η = 0 at depth 4) |
| `256_strip_split_all_d1`, `258_…_fast`, `257_strip_split_all_d4` | 0.01338 → 0.00659 (17.7 M rows); 0.00614 (36.6 M); from 248's point 0.00494 (121 M); stopped for `259`, `260` | **states split where the dual breaks flip invariance** (`search/strip_split.py`); the current main line |
| `259_strip_split_grow6`, `260_…_grow12` | `259` 0.00223 at 75 M rows, stopped (less efficient than `260`); `260` stopped after round 24: **0.00111** at 284 M (numerical); its GPU went to the weak-pruning runs | splits ranked by gain per added row; value ~ rows^−0.5 to rows^−0.63 (−0.49 over rounds 17–20), limit undecided |
| `267_strip_split_g12r13_exact` | ✓ **η ≤ 2294597/2³⁰ = 0.002137010, density ≤ 0.501068505**, exact, checked independently | from `260`'s round 13 (79.8 M edge orbits) |
| `268_…_lean_form`, `269_strip_lean_export_Bnd5` | ✓ η ≤ 2247/2²⁰, density ≤ 0.501071453, certified, exported (912 block files, 1.08 GB) | the same with split D_6 at 2⁻²³ for the Lean theorem `period2_density_Bnd5` |
| `270_lean_test_Bnd5`, `271_lean_all_Bnd5` | ✓ `StripRegular.Bnd5F_sound` (soundness of the explicit automaton, standard axioms); full check ☑ **all modules, axiom audit standard** (58 min, 48 jobs): `period2_density_Bnd5`, density ≤ 0.501071453 | builds on the node's own disk (`local`) |
| `260`'s round 20, Lean form (run in the interactive session, no unit; files in `$RUNS/keep/g12r20`) | ✓ **η ≤ 3003/2²¹ = 0.001431942, density ≤ 0.500715971**, exact, checked independently (56 196 287 vertices, 769 539 675 steps) | superseded by round 24 |
| `260`'s round 24, Lean form (interactive session; files in `$RUNS/keep/g12r24`) | ✓ **η ≤ 9997/2²³ = 0.001191735, density ≤ 0.500595868**, exact, checked independently (85 562 297 vertices, 1 205 933 207 steps) | the next Lean theorem: units `273` (export), `274`, `275` (kernel check; wait for the node) |
| `272_strip_split_grow30` | ✗ no result: one of its two GPUs failed ("GPU requires reset") two minutes after the start; redo when the node is back | `260`'s loop with 30 % more rows per round, two GPUs |
| `273_strip_lean_export_Bnd6`, `274_lean_test_Bnd6`, `275_lean_all_Bnd6` | export ☑ (2 820 block files); test and kernel check queued, wait for lh2500 | the Lean theorem `period2_density_Bnd6`, density ≤ 0.500595868 |
| `276_strip_split_grow20` | ✗ cancelled before it started, replaced by `277` | `260`'s loop to 10⁹ rows |
| `277_strip_split_letters4` | to be replaced: letters pay inside the loop, over several rounds (section 5, item 14) | four letters of memory in every state (+4.9 % rows), then `276`'s loop: the gain on all windows; is the value at 10⁹ rows clearly below 0.0006? |
| `278_strip_X47_letters` | not needed: X reached 0 with letters in the loop | X with 5 and 6 letters of memory, then small splits: does X reach 0? |
| `281_strip_letter_loop` | runs in a session on the V100 (`gl-all5`, lean solver, 2026-12-26); the unit (now with `FAST=1`, needs `bin/libimplicit_rows.so` from `hpc/tools/build_cuda.sh`) is for going beyond 6.5·10⁸ rows on an H200 | replaces `277`: all windows with five letters (2.3 × the rows), then 12 % a round up to 8·10⁸ rows. Gate: judge after five rounds; above 0.0006 at 4·10⁸ rows, five letters do not close the plane at a certifiable size |
| `282_strip_enlarge_all` | dropped unless `281`'s line stalls (its first solve gave nothing on the V100: 22 of 32 M vertices without a warm value); written, not submitted; needs `runs/u379-seed` (last round of the 379-class loop) | all windows from the 379-class table (round 7: 415.6 M rows, 1 090 152 states), then the letters loop. Compare with `281` at equal rows after five rounds; continue the lower one |
| `283_strip_lean_export_U212`, `284_lean_all_U212`, `285_lean_U212_sector` | `283` ✓ (156 s); `284` ☑ all modules (359 block files, 3 to 4 jobs in a session, up to 350 s and 10.7 GB each); `285` ☑ | the 212-class sector theorem `StripRegular.U212_sector_density_half`, standard axioms |
| `279_strip_lean_export_X47s` | ✓ 146 s, 16 shards, 309 block files (run in a session, `hpc/tools/unit.sh`) | the X sector for Lean |
| `280_lean_all_X47s` | ☑ all 330 modules, axiom audit standard (4 jobs, in a session); then `StripX47sSector` (`FINAL=1 search/strip_lean_sector_gen.py`) | `StripRegular.X47s_density`, `X47s_sector_density_half` |
| `286` (export, run in the session), **`287_lean_test_Half`, `288a`-`288f` (`lean_slice_Half_0..5`), `288_lean_all_Half`** | `286` ✓; **`287` ✓** (316 modules, 1 h 49 min, 136 GB at most; `StripRegular.HalfF_sound`, standard axioms); `288a`-`288f`, then `288`, on Great Lakes `standard` nodes (20 cores, 180 GB) | `StripRegular.period2_density_Half`: density ≤ ½ for every period-2 configuration |
| `289_lean_blocks_Osc1` | ☑ all modules, axiom audit standard (2026-12-26, 23:00) | `StripRegular.oscillator_density_Osc1`: ≤ 0.506414443 for every oscillator |
| `290_lean_blocks_Osc2` | ☑ all modules, axiom audit standard (2026-12-27, 08:25; the last module after a correction of the exporter) | `StripRegular.oscillator_density_Osc2`: ≤ 0.504732072 for every oscillator (coupling in time on 3 × 4 blocks) |
| `291_lean_blocks_Osc3` | superseded by `Osc5` (≤ 0.502770960), not to be run | `StripRegular.oscillator_density_Osc3`: ≤ 0.504248291 for every oscillator (`results/strip-all-periods-Osc3/`) |
| `293_lean_test_Osc5` | ready, 20 cores and 180 GB on `standard`, estimate 1.5 h | data, main module and 45 sample blocks of the Lean form of the bound 0.502770960 for every oscillator |
| `294a`–`294h_lean_slice_Osc5_*`, then `294_lean_all_Osc5` | ready, after `293`; eight parts of about 4 h, then the last step | `StripRegular.oscillator_density_Osc5`: ≤ 0.502770960 for every oscillator |
| `292_strip_all_periods_w6` | ready but low priority (see "Standing of this route", 3.0a); a card with 80 GB or more (`gpu-rtx6000`; or `--gpu-partition maom-h200 --gpu-gres gpu:h200`), 180 GB, a chain of 4 h jobs; makes its own start from two tables in `hpc/units/data` | does the value on all windows of every period go on falling with the tie on 3 × 6 blocks? Gate: below 0.0056 at level 2 (1.99·10⁹ rows), then at least a quarter a round |
| `261_strip_split_d4_grow8` | ✗ stopped: 0.00424 at 131 M rows | the same from the depth-4 cascade: worse at three times the rows |
| `262_strip_active_test` | first test unbounded, second correct but slower than the full solve | solving on active rows (`strip_active_lp.py`); not used |
| `263_strip_active_refine`, `265_…_full_check2` | restricted value 0 after 7 rounds, **no evidence**: round 5's potentials hold on all rows only at η ≈ 0.154 | splitting on 6 M active rows; lower bounds only |
| `264_strip_active_full_check` | ✗ void (cold start with the warm-start early stop) | replaced by `265` |
| `266_strip_active_full_solve` | 0.001567 (primal), 0.001626 (dual), KKT 5.9·10⁻⁵ at the iteration limit | full LP (539 M rows) of 263's last automaton: 260's trend gives 0.0006–0.0008 at that size, so memory placed by the active rows alone is a poor use of rows |
| `251_strip_marked_all_d1` | ✓ 0.0133736–0.0133780 with marks, 0.0133769 without | no gap to close at depth 1 (G⁺'s own windows 0.0133778); a check of the marked code |

**Earlier (2026-12-20).**

| unit | state | recommendation |
|---|---|---|
| `196_strip_cascade_S69_all_d3_f6j_bound` | written 2026-12-20 (gpu, 450 GB, 16 h) | **submit**: V.1, all windows, depth 3, split D_6 × memory 6:3:j, folded, point saved, then the exact bound (expected density ≤ ≈ 0.5043); then `implicit_bf`, the Lean export and lean-blocks |
| `197_strip_cascade_S69_scar_run1_d3` | written 2026-12-20 (gpu, 200 GB, 10 h) | **submit**: 6:1:run1 with its dual (unit `191` timed out at ≈ 0.0040), and 6:3:run1, on G's windows, folded |
| `198_strip_cascade_S69_all_d3_f7` | written 2026-12-20 (gpu, 300 GB, 24 h) | **submit** (it waits for a GPU): D_7 on all windows at depth 3, alone and × 6:3:j, folded, checkpointed (275 M edges, 2.0× D_6, measured): how much of the 0.0044 all-window excess is pruning |
| `193_strip_cascade_S69_all_scar_f6_d3` | running (unfolded) | all windows 6:1:none ≈ **0.008920** at 112 k iterations (without memory 0.0098442): memory removes 0.0009, as on G's windows |
| `194_strip_cascade_S69_G134_d4_f6_float` | running (unfolded) | G's windows at depth 4 with 6:1:none, then without: does depth still lower G's excess? |
| `195_strip_cascade_S69_parity_f6_d3` | running (unfolded) | **cancel**: the parity adds nothing (6:1:none:2 ≈ 0.0045691 against 0.0045789, 3× the rows); its mod-4 and own jobs are not worth a GPU |
| `191_strip_cascade_S69_scar_f6_d3` | ✗ time limit in its 4th job | 6:1:none 0.0045789, 6:3:j 0.0043127, 10:1:none 0.0043595, 6:1:run1 ≈ 0.0040 (KKT 1.5·10⁻⁵, no dual) |
| `186_strip_cascade_S69_f6_d3` | ☑ | G's windows 0.0054825; all windows **0.0098442**; dual decoded (8.7 % non-extendable by one row, 18.7 % by two) |
| `184_strip_cascade_S69_all_f5w_bound_split` | ☑ | depth 2: η ≤ 212417/2²⁴ (in Lean: `190`); depth 3: η ≤ 198161/2²⁴, density ≤ 0.505905658 (certified, not exported) |
| `190_lean_all_Bnd2` | ☑ **all 51 modules, axiom audit standard** | `period2_density_Bnd2`: density ≤ 0.506330520 |
| `182_strip_cascade_S69_all_f67_d2` | cancelled in its D_7 job | D_6 0.0114569; D_7 ≈ 0.01097 at 29 k iterations (G's windows 0.0109289) |
| `183`, `189`, `192` | cancelled | superseded by `184`, `191`, `195` |
| `187_strip_cascade_S69_G134_d4_f6_exact` | ✗ no η = 0 point (stop rule, min slack −0.027) | |
| `188_strip_cascade_S69_all_d4_f6_exact` | cancelled (187 stopped) | resubmit only with a cascade that closes G |
| `185`, `185b` | ☑ exported | |
| `178`–`181` | complete 2026-12-17 | see the research log: floor 0.0185 / 0.0129 / 0.0121 at depths 1–3 with D_5; no η = 0 point at depth 4 on G's or all windows |
| `176` | complete: point saved (0.0148553) | superseded by `183` (not certified separately) |
| `174`, `175` | stopped | frontier points; closed |

**Earlier (2026-12-16).**

| unit | state | recommendation |
|---|---|---|
| `174_strip_cascade_S69X_d3` | own d3 k = 20 0.0041100, k = 56 0.0026093; all d3 k = 20 0.0158730, k = 56 ≈ 0.0151 (KKT 5·10⁻⁵) | **cancel** (frees a GPU for `181`): a frontier point, decides nothing ([CA]) |
| `175_strip_cascade_product_X207` | proxy 0.0159685 (below [CA]'s 0.0172: "proceed"); all d1 0.0166251; all d2 ≈ 0.0148–0.0149 running | let it end (3 h); D_5 × memory is cheaper |
| `176_strip_cascade_S69X115_bound` | running | V.1: the 0.50743 bound |
| `178_strip_cascade_S69_all_forbid` | submitted 2026-12-16 | I.1 on all windows at depths 1–3, with duals |
| `179_strip_cascade_S69_forbid_words_d3` | submitted 2026-12-16 | I.1 + I.2 at depth 3 |
| `180_strip_cascade_S69_all_d4_f5w7_exact` | submitted 2026-12-16 | the depth-4 exact attempt with both factors (stop rule after phase 1) |
| `181_strip_cascade_S69_G134_d4_f5w7_exact` | submitted 2026-12-16 | its necessary condition on G's windows (1/7 the size) |
| `173`, `169`, `167`, `168`, `163`, `162`, `161`, `159`, `166` | done or stopped | see items 11–12 and the research log |

**Earlier (to 2026-12-13).**

| unit | state | recommendation |
|---|---|---|
| `72_hb_tori_49_56` | **complete: 144/144 lattices UNSAT** (2026-12-10) | done; nothing beyond 56 cells |
| `82_strip_cegar_full` | η = 0.0226 after 3 iterations (plane bound 0.5113, worse than the proved 0.50825) | **cancel** (`scancel` jobs 28294054–28294063): superseded |
| `83_strip_cegar_A3_ext1` | 0.50304 after 14 iterations, slowing | **cancel** (28294076–28294087): the A3 route is class addition |
| `84_strip_cegar_S69_ext2` | 0.50125 after 9 iterations | **cancel** (28294100–28294111): the 69-class theorem is proved exactly |
| `87_strip_ext_A3_depths` | depth 2: 0.0125 exact; depth 3 timed out (floating 0.0057) | do not resubmit |
| `11`, `12`, `20`, `22` | thin LPs | `22` (classes used at 3×7) feeds F.1; the others only if idle |
| `93_strip_skel_A3` | complete (2026-12-10): A3 K = 3 659 113; **H + C2 K = 50 163 396** | done |
| `94_strip_union_A3` | **OOM at 900 GB** after the fold: 1.49·10⁹ product edges, 1.05·10⁹ on cycles, folded LP 4.98·10⁸ rows × 1.16·10⁸ columns | do not resubmit; matrix-free ε-interior PDHG (S.6c) |
| `94_strip_union_A3` | A3 product skeleton K = 3.66 M: one IPM on ~6·10⁷ rows cannot finish | **do not submit**; replaced by S.6b/S.6c |
| `90`, `92` | not submitted | do not submit: union I runs locally, union H is in Lean |
| `91` | not submitted | test of `lean-blocks` before the A3 kernel check |
| `103` | **complete: exact η = 0 for the 165 classes** (A3 + 019ad, 02699, 08fa3) | done |
| `108_strip_ext_core402_d2` | running (started 2026-12-13) | F.0: η at depth 2 of the 402-class joint core against A3's 0.0125 |
| `109_strip_family_filter_A3x3_d4` | **stalled; cancelled** (2026-12-13): after 10 families (23–40 min each) all four workers sat 13–17 h without output, each on a family with 0x0385c, 0x0d86e or 0x0d56a (0064b+0385c, 02616+0d86e+0d86f, 01abc+0389c+0d56a, 0385c+0d86e). One-direction depth-4 automata are normal (0064b+0385c: 520 210 states each way against 495 191 for 0389c+0d76b, which finished in 40 min), so the joint skeleton or the product blows up. Earlier: Partial sync: 10 of 26 families done; 9 keep cycle edges at depth 4, 08b77 + 0ab15 drops; in 01abc + 02652 + 0502b only 02652 + 0502b remain; K 3.4–5.2 M, 1.2–2.2·10⁹ edges, 23–40 min each | B.6: `python3 hpc/make_kappa_units.py runs/strip-family-filter-A3x3-d4/result.json 113 --skip 0064b+0385c` when complete |
| `109c_strip_family_filter_A3x3_d4_heavy` | written 2026-12-13 (bigmem, 2 workers, 24 h) | the 7 heavy families of `109`. **Why 109 stalled**: the joint depth-4 skeleton of 165 + 0064b + 0385c has K = 7 064 321 (local, 16 min; 520 210 states each way) against 3.4–5.2 M for the finished families, so ~3·10⁹ product edges and ~200 GB per family; four workers on such families exceed 660 GB. Submit any time (another bigmem node than `109b`, or after it) |
| `109b_strip_family_filter_A3x3_d4_light` | written 2026-12-13 (bigmem, 12 h) | the 9 unfinished families of `109` without 0385c, 0d86e, 0d56a (`hpc/units/data/A3x3_families_d3_light9.jsonl`); the 7 heavy ones (`..._heavy7.jsonl`) are sized locally first. Submitted 2026-12-13, pending |
| `110_strip_full_core_d1` | submitted 2026-12-12 (bigmem) | B.2: core₁(W), the object a full proof certifies; on return, list the outside classes on cycles and compare with the 468 and the outside phases |
| `121_strip_core_iter_full` | written 2026-12-13 (bigmem) | B.13: the iterated core of the full set at depths 1–4 from unit `110`'s survivors; submit after `110` returns. It stops at a depth whose up automaton exceeds 3·10⁶ states, so its output is the size of W* per depth even when depth 4 is out of reach |
| `122_strip_final_core_cert` | written 2026-12-13 (gpu) | B.13(b): the plain depth-4 certificate on W* from `121`; exact η = 0 is the theorem. Submit only if `121` reaches depth 4 with K near the 165's (W* ⊇ 1 388 genuine classes, so this is uncertain) |
| `150_strip_hybrid_coupled` | written 2026-12-13 (gpu, new kind `strip-coupled-eta`) | B.14: the hybrid skeleton coupled on all windows, PDHG: the 165's skeleton at depths 1–2 (the price of interfaces with the outside against the 165's own 0.0134 coupled at depth 1), the 69's at depths 2–3 (depth trend). Submitted 2026-12-13, pending |
| `151_strip_core_iter_A3x3p468ph` → `152_strip_core_cert_A3x3p468ph` | written 2026-12-13 (bigmem 24 h; then gpu) | B.13 on the 165 + 468 + 29 phase classes (655): the iterated depth-4 core, then its plain certificate. The 69-based proxy of the same construction (559 classes → core 160) is exact at depth 4. Exact here = the sector theorem with every known wall family included. Local preview: depth-1 core 446 (163 + 283 outside); (up 2, down 1) prunes nothing (444), so `151` probably stops at depth 3 on `max_k` and measures the wall rather than reaching `152`. `151` submitted 2026-12-13. `152` only if `151` reaches depth 4 **with K ≤ ~4.5 M** (the eps3 memory ceiling: `112` used 728 GB at K 3.76 M) |
| `111_strip_kappa_A3x3_0064b_0385c` | **cancel** (2026-12-13: `scancel 28324242`) | F.1/B.6: the first exact defect cost against the 165. **Does not fit**: unit `112` (the same LP size as `103`, K = 3.76 M) peaked at **728 GB** (MaxRSS, 2 h 17 min), about 190 KB per skeleton state, so the eps3 pipeline on one 900 GB node is capped near **K ≈ 4.5 M**. This family's joint skeleton is K = 7.06 M (~1.4 TB). A κ for it needs a leaner pipeline (section 8) or a smaller formulation; it is off the critical path while W* is the question |
| `112_strip_kappa_A3x3_charged31` | ☑ done 2026-12-13 (2.3 h) | F.1: the Peierls condition inside the sector: **exact η = 0** with bonus 1/1000 on the 31 non-ground-state classes of the 165 |
| `153_strip_bf_check_charged31` | written 2026-12-13 (bigmem 400 GB, 12 h; new kind `strip-bf-check`) | the numpy Bellman–Ford check of `112`'s certificate. Superseded by `154` (certified with 13 GB). **cancelled** 2026-12-13 |
| `154_strip_bf_implicit_charged31` | **complete 2026-12-13: CERTIFIED** (98 sweeps, 2.26·10⁸ vertices, 1.28·10⁹ step edges; 25 min) | done: the independent check of `112` |
| `155_strip_core_iter_full_implicit` | written 2026-12-13 (bigmem 600 GB, 24 h; `strip-core-iter` with `implicit`) | [WS] W.1/W.2: the iterated core of all 3 103 classes at depths 1–4 with the implicit rounds (E.3). Independent of `110`; it gives the same depth-1 core plus depths 2–4. **Submit any time**; if it reaches depth 2, `110` and `121` can be cancelled |
| `156_strip_kappa_A3x3_charged31_lean` | written 2026-12-13 (gpu, 400 GB, 24 h) | [WS] E.4: unit 112 with `lean_fold`; MaxRSS against 112's 728 GB sets the pipeline's cap on K. **Submit** |
| `157_strip_core_iter_A3x3p468ph_implicit` | written 2026-12-13 (bigmem 300 GB, 24 h) | [WS] W.2 proxy: the 655 set with implicit escalating rounds; replaces `151`. **Submit** |
| `158_strip_hybrid_S69_d5` | rewritten 2026-12-13 (gpu, 200 GB, 24 h; kind `strip-coupled-eta`, PDHG) | the restart product closes at depth 5 (exact, local). Now the hybrid itself: the 69's depth-5 skeleton with total restart on its own windows and on the 559-class set (69 + 468 + 29 phases), uncoupled and coupled; depth 4 for contrast. **Submit** (if already queued: `git pull` before it starts) |
| `113`–`120` (`strip_kappa_A3x3_<family>`) | written 2026-12-13 from the partial sync of `109` | B.6: the defect costs of its first 8 survivor sets. **Submit after `111` returns exact** (it validates the template). Later survivors: `python3 hpc/make_kappa_units.py runs/strip-family-filter-A3x3-d4/result.json 123 --skip 0064b+0385c` plus the 8 sets already written (121 and 122 are taken) |
| `104` → `105` → `106a`–`106d` → `107` | **`104` complete (2026-12-12: 345 data shards, 4 215 block files, 12.1 GB of source, 2.2 h); `105` complete (2026-12-12: 345 shards, 8.1 GB peak and 9–20 min each; top `StripA3x3d4` 27 min, 16.2 GB; `StripA3x3aData` 1.8 h, 40 GB; two 4 h jobs, resumed); `106a`–`106d` complete (2026-12-15: 4 × 1 054 block files, no failure, ~20 GB each); `107` complete (2026-12-15, 26 min): `StripRegular.A3x3d4_sector_density_half` kernel-checked, axioms propext, Classical.choice, Quot.sound — every period-2 configuration whose windows lie in the 165 classes has density ≤ ½, in Lean** | the Lean chain of the 165-class theorem, which contains A3's; `98`–`100` (A3 alone) can be skipped if not yet submitted |

Details, and the track B units, are in `hpc/README.md` ("Current status").

## 7. Stopped lines

Resume only if a decision in section 5 calls for it.

- (2026-12-24) Wider forbidden factors than D_7, lazy ones included (unit `198`: 0.0098 → 0.0086 at 2× the size);
  the parity of the restart counter (unit `195`); outside cascades as additive summands (U.3); class-based
  cascades by growing the core (units `173`–`175`); word separation as a guide to factors.
- Strip CEGAR with factor automata and the uncoupled A3 depth sweep (units `80`–`87`): superseded
  by class addition at fixed depth.
- HB violator searches beyond 8×8 boxes and 56-cell tori; patch dominance beyond n = 10; closure
  tests for |a| + |b| ≥ 13 and vertical periods ≥ 11; the 3×14 streaming tool.
- L.3–L.6 of [CR] (pressure smoothing, LLM program search, neural discriminators, tropical fits):
  deferred to the full problem.
- Closed earlier (archived roadmaps): bigger windows; charging the glue; rotor splitting; Delsarte
  cuts; uniform capping; SNARKs; H1; phase-wise HB; fitted layer-1 rules; rotor rigidity; max-plus
  intertwiners (M.2).

## 8. Software

| part | where | state |
|---|---|---|
| Python package `gol_density` | `src/`, `tests/` | pair windows, allowed sets, strip certificates (`strips`: extension automata in C, product arrays, LPs, exact cycle mean, Lean form), PDHG, work units |
| union pipeline | `search/strip_group_cert.py` (carry-over φ, `FALLBACK=center`), `search/strip_center_cert.py`, `search/strip_g3_exact.py` (exact rounding on T̂), `search/strip_skel_size.py`, `search/strip_skel_minimize.py` | ◐ |
| Lean export | `search/strip_lean_export2.py` (tables; trees above 2 048 leaves split into named subtrees), `search/strip_lean_alive_export.py` (skeleton soundness), `search/strip_lean_sector_gen.py` (Density, Classes, Sector), `search/strip_lean_build.sh` (blocks one or J at a time) | ☑ |
| M.3 tools | `search/m3_tight*.py`, `csrc/band_genuine.c` (multi-word, shifted returns) | ☑ |
| lean LP solver | `csrc/implicit_rows.cu`, `search/strip_fast_lp.py` (`FAST=1`), `search/strip_table_local.py` (numbering), `search/strip_fast_exact.py` with `csrc/tight_solve.cpp` (exact η = 0 without a sparse matrix) | ☑ 2026-12-26: 17 bytes a row instead of ≈ 125 (`tests/test_strip_fast.py`); the exact stage reproduces X (5.7 M rows; exact solve 18 s instead of 14 min), larger sets not yet done |
| C tools | `csrc/` | closure tests, torus enumeration, HB in strips, cycle mean, extension automata, product builder |
| Lean library | `GolDensity/` | standard axioms; do not rename modules upstream of the certificate checks; new work in new files |
| HPC | `hpc/` | containers, job generator, units run as chains of short jobs that resume |

## Glossary

- **Pair window**: the 3×3 block around a cell in both generations. **Class**: its orbit under the
  square's symmetries and exchange of generations. **A3**: the 161 classes seen on density-1/2
  configurations (`allowed.allowed_table("A3")`). The union target, called "A3" in [SR] and in
  section 3, is **A3 ∪ {0x09d4e} = 162 classes**: the 69 classes of the 3×10 optimum contain the A4
  candidate 0x09d4e, so every union does. A sector theorem for the 162 contains the one for A3.
  **Sector**: configurations whose windows lie in a given set of classes.
- **Open strip of width w**: rule on columns 1..w, side columns free. **λ(w)**: maximum mean row
  excess.
- **Skeleton**: a DFA reading a row pair column by column from the strip edge; here the product of
  the up and down **extension automata** of depth d (a row pair survives if it extends by d rows each
  way). **Regular certificate**: letter potentials φ on (skeleton state, letter) and vertex
  potentials h with h(t) ≥ h(s) + w_φ(e) − η on every product edge. **η = 0**: density ≤ 1/2.
- **Union**: a set of classes certified together. **Carry-over**: transferring the exact φ of a
  certified union to a larger one along the joint run of the two skeletons. **Centre rounding**:
  solve the η = 0 LP with zero objective by interior point (near the analytic centre), take T̂ = edges
  of slack < 10⁻⁹, solve exactly on T̂, add binding cycles until the exact check passes.
- **Fake**: a dual solution (pseudo-configuration) of positive excess. **Tight set T**: edges tight
  in every η = 0 certificate. **Band**: a horizontally periodic three-row strip, a cycle of the
  product graph. **Genuine band**: three rows of a doubly periodic density-1/2 configuration.
- **Defect cost κ_A(c)**: the largest bonus on windows of class c that keeps η = 0 on A ∪ c.
- **HB**: 2(#S − #D)(Q) ≤ |∂Q|. **Closure test**: exact enumeration of density-1/2 cycles of one
  family or vertical period.
