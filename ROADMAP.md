# Roadmap: future directions

Status as of 2026-11-01 (see the log and the re-evaluation below). Proved in Lean, standard
axioms only: Elkies (still lifes), 8/13, 16/31, 88/171, 0.51123 and **5089/10000 = 0.5089 for all
periods**; **the conjecture for period 3** (and density + activity/400 ≤ 1/2 for period 3, while
no such activity bound holds for period 2; **period 2 ≤ 0.50825**);
**exactly 8/15** for single phases of period 2 (Elkies' Q2) and a phase of density 22/29 > 3/4
(Elkies' Q3); density ≤ 1/2 + activity/20 for all periods; the conjecture for every oscillator with
a period vector of length ≤ 4 and for every oscillator that reappears translated after one or two
generations (except pure period 2). LP evidence: the best certificate value on the 4×4×2 window is
≤ 0.510392, and the excess over 1/2 shrinks by about ×0.93 per window cell. No counterexample has
been found (tori up to 32 cells, strips, SAT, stationary and moving defects in 329 backgrounds).
See `paper/gol_density.pdf`.

The directions below are ordered by expected value per unit of effort. Each one has a concrete
first step and a stopping rule, so that effort goes where it pays.

## Status and priorities for a period-2 proof (2026-11-08)

**Where we stand.**
- **Lean, new since 2026-11-06** (standard axioms):
  - vertical periods ≤ 7;
  - laminations by stripes or dead slabs (w ≤ 6);
  - double stripes rigid; complementary configurations = double stripes;
  - the soundness layer for coupled thin certificates;
  - the first end-to-end use of it: glue-free (all windows in A2) density ≤ 0.506495 (3×6).
- **Computation:**
  - the coupled A2 thin LP is 1/2 at 3×11 (certificate verified ≤ 0.5000035; exact rational
    certificate ≤ 0.500004);
  - glue gives no advantage up to height 6;
  - from height 7 it helps a little (0x09d4e for single windows, 8 classes D for clusters), with
    gains halving per row and gone at 3×11 in every test so far (A2 + 0x09d4e full; A2 + D
    restricted to the 3×9 support).
- **Path to a full proof if the evidence holds:**
  - (O2) the full coupled 3×11 LP is exactly 1/2 (glue completeness);
  - (O1) an exact certificate at 1/2;
  - (O3) a Lean check at scale (3×11 as built: about 1 000 CPU-h, 32 GB) plus the soundness layer
    (done).
- **On hold:** option C (vertical periods + capping, which is not uniform; matching).

**Can begin now (independent of the running jobs).**
1. **Exactness (O1), SoPlex-style iterative refinement.** Re-solve the residual LP with scaled
   residuals a few times (each round gains about 6 digits), then reconstruct rationals on the
   active set, or snap h_V and z once the residuals are about 10⁻¹⁵ and finish h_H by integer
   Bellman–Ford. Needed for any proof, the glue-free theorem included.
2. **Lean at scale (O3) on 3×8.**
   - Packed tables (about 40× smaller), modules importing only their table slices, a faster
     kernel check (incremental keys, precomputed window terms, testBit).
   - A secondary LP for a compact optimal certificate.
   - Regenerate the 3×8 data (mask bug).
   - Target: the full 3×8 check under 1 CPU-h and 10 GB, giving a Lean theorem "glue-free density
     ≤ 0.503187". It is the long pole and is useful whatever happens at 3×11.
3. **Glue structure (O2), analysis.**
   - What do the dangerous classes D have in common, and why do their fakes die with the glue-free
     ones at height 11?
   - Aim at a lemma: words with glue have slack under an extended certificate (a local glue cost
     combined with coupling, using the κ machinery).
   - Cheap, mostly thinking plus small LPs.

**Result (2026-11-09): glue helps at 3×11.** Restricted to the 69 classes of the A2 ∪ D optimum at
3×10 (a lower bound for the full LP), the coupled LP gives 0.502100 (3×10, equal to the full A2 ∪ D
value), **0.501292 at 3×11 and 0.501292 at 3×12**.
- Glue frequency 0.021 in classes 0x0391c, 0x015aa and 0x08af5.
- So the full coupled LP at 3×11 is ≥ 0.501292: the full period-2 conjecture has no certificate on
  coupled 3×11 windows. The glue-free sector (A2 alone = 1/2 at 3×11) is unaffected.
- The plateau must end (else a configuration of density > 1/2 would exist on these classes).
  **It ends at 3×14:** 0.501002 at 3×13 (glue 0.016), 0.500000 at 3×14 (bound 0.5000043, glue about
  4·10⁻⁶).
- So far a staircase: glue-free fakes end at height 11, fakes with the dangerous glue classes at
  14. The question is whether more glue classes push it higher. Base set (69 classes) plus one
  window of any class at 3×12, 3×13 is running.

**Waits for the running jobs (as planned before the result above).**
- **Restricted A2 ∪ D on the 3×10 support at 3×11–3×12** (about 1.5 h):
  - above 1/2 → glue helps at 3×11, so move to taller or wider windows (3×12, 4×9–4×10 with D) and
    find where the glue-assisted fakes die;
  - = 1/2 → class generation at heights 10–11 for further dangerous classes, then O2.
- **The full A2 ∪ D run at 3×11** (22 CPU-h, no progress visible): decisive for D if it finishes.
- **The size of the Lean effort at 3×11** depends on both: invest after O2 looks settled at a fixed
  window.
- The joint-LP extension for a rigorous A2 ∪ D upper bound: only if the restricted bounds stay at
  1/2.

## The glue-free sector certifies at 3×11 (2026-11-07)

This corrects the decision recorded for option A in the next section.

**Findings.**
- **Coupled A2 thin LP at 3×11: value 1/2.** PDLP returns 0.500000, and its certificate, evaluated
  on all 37 198 134 orbit rows (2.3·10⁸ words), gives the bound **≤ 0.5000035** (largest violation
  3.5·10⁻⁶; `VERIFY=1`). The value is ≥ 1/2 because density-1/2 A2 configurations exist.
  - The series 0.5023 (3×9), 0.5020 (3×10), 1/2 (3×11): the glue-free fakes end at height 11, as
    the 66-class restricted LP had suggested (no pseudo-measure at all at 3×11).
  - So the extrapolation "fakes at every height" was wrong for this sector.
  - Consequence, once the certificate is exact: every period-2 configuration whose 3×3 pair
    windows all lie in A2 has density ≤ 1/2.
- **Glue does not help coupled fakes.** Full sector = A2 sector under coupling at 3×5 (0.507538),
  4×4 (0.510344) and **3×6** (0.5064935 in both, the full LP over 1.5·10⁸ words, verified). If this
  persists at 3×11, the whole period-2 conjecture has a finite certificate on coupled 3×11 thin
  windows.
- **Obstacles to a proof along this line:**
  - (O1) the certificate is approximate (12.4·10⁶ variables) and must be made exact;
  - (O2) the full sector at 3×11 has 8·10¹² words, so glue words must be certified without
    enumerating them;
  - (O3) a Lean check at this scale needs a compact certificate.
- **C1, capping (`gadget/cap_test.py`, `cap_exact.py`, `cap_classify.py`).** Uniform capping is
  false.
  - The exact strip-graph test (no restriction on the cap's period) leaves 122 of the 157
    density-1/2 configurations on tori ≤ 16 cells with no horizontal cut capped within 5 rows.
  - By direction: 15 cap both ways, 16 only by vertical cuts, 4 only by horizontal cuts, 16
    neither; all 30 complementary ones cap neither way (the rigid medium).
  - The reduction "all vertical periods + capping" therefore needs cut directions chosen per region,
    and a separate argument for the rigid medium.
- **New Lean theorems:**
  - `period2_density_le_half_of_vperiod7` / `…hperiod7` (vertical period 7, by symmetry-reduced
    checks: 687 representatives, 687² paired checks, 16.4 CPU-h; generic `VSym.SymData.density`);
  - `Complementary.complementary_double_stripes` / `all_rotor_double_stripes`: complementary
    (all-rotor) period-2 configurations are double stripes, by a local proof without
    Herva–Kari;
  - `laminated_vstripes_6_density_le_half` (w = 6: 64 modules of about 500 CPU-s).
  - With the rigidity theorem, the rigid medium is characterized in Lean.

**Options 1 and 2 in parallel (2026-11-07, running).**
- **Glue under coupling (option 1).** The equality full = A2 fails from 3×7.
  - Words with at most one glue window (`SECTOR=A2g1`, a lower bound on the full LP) give 0.503693
    at 3×7 and 0.503219 at 3×8, against A2's 0.503667 and 0.503185.
  - The optimum at 3×8 uses a single glue class, **0x09d4e** (one rotor cell, the rest stator;
    closes into dead at R = 4; in no known density-1/2 configuration), at frequency 0.0021.
  - A2 + 0x09d4e (`EXTRA=`): 0.503693 (3×7), 0.503289 (3×8), 0.502355 (3×9, gain 2.3·10⁻⁵).
  - The gain vanishes at 3×11: A2 + 0x09d4e gives 0.502100 at 3×10 but **1/2 at 3×11** (bound
    0.5000003; mass on the class about 3·10⁻⁷). One-glue words at 3×9 give 0.502356, again with
    0x09d4e alone.
  - **Glue clusters help more.** Words with ≤ 2 glue windows give 0.503806 at 3×7, with 8 classes
    (0x0391c, 0x0389c, 0x0d56a, 0x015aa, 0x08af5, 0x09d4e, 0x09d6e, 0x03b1c). A2 + these 8 gives
    0.503818 (3×7) and 0.503587 (3×8, against A2's 0.503185).
  - So the dangerous set grows with the cluster size. Class generation (A2 ∪ D plus g further glue
    windows, add the classes with mass, repeat until closed) is running at 3×8; the closed D then
    gets the 3×11 test.
- **Exact rational certificate (integer Bellman–Ford):** the coupled A2 LP at 3×11 is
  ≤ 50332051/100663296 ≈ 0.500004 (h_V, z on 1/2²⁴, h_H by Bellman–Ford in one pass). At 0.500001
  and at 1/2 positive cycles remain (excess 5.5·10⁻⁶ and 1.6·10⁻⁵): the repair needs a more
  accurate starting certificate (high-precision 3×11 run going), then `thin_repair.py`.
- **Exactness (option 2).**
  - `thin_exact.py` fixes h_V and z on the grid 1/Q, computes h_H exactly by Bellman–Ford on the
    horizontal key graph (warm start: the solver's h_H), and returns an exact rational
    certificate of value c, or a positive cycle.
  - At 3×6 it certifies 0.5065 in one pass. At the optimum, rounding leaves 3-word cycles of excess
    about 10⁻⁷, so exactly 1/2 at 3×11 needs the cutting-plane repair on (h_V, z).
  - Smaller keys do not work. At 3×8, horizontal keys of 6 rows give the 3×6 value (0.506494) and
    vertical keys of 5 rows give 0.504958: the horizontal key height is the effective window height.
    A 3×11 certificate has about 1.2·10⁷ potentials over 2.3·10⁸ words.
  - Lean at that scale (vertical period 6 was 2.3·10⁶ potentials over 1.2·10⁷ edges, 7 MB, 3.6
    CPU-h) needs a new compression idea; an exact certificate checked by an independent
    exact-arithmetic program is the realistic first proof.

**Exactness at 1/2, status (2026-11-08).**
- The high-accuracy PDLP run (gap 9·10⁻¹²) still leaves row violations of 3.5·10⁻⁶: the solver's
  relative stopping test scales with ‖rhs‖ ≈ 2·10³.
- The repair loop with a rounding margin fails at c = 1/2 in round 0. The cycles of genuine
  density-1/2 configurations must hold with equality, so they leave no margin.
- The potentials are not near any small grid (m ≤ 120), and they are only half sparse: 3.8·10⁶
  of 4.5·10⁶ h_H and 3.6·10⁶ of 7.8·10⁶ h_V are nonzero.
- Exactly 1/2 therefore needs exact rational arithmetic: an exact solve of the repair subproblem
  without margin, or the active-set reconstruction of `exact_lp.py` adapted to this scale.
- The exact bound 0.500004 stands. The vertical-period proofs avoided the issue because they have
  no vertical transfer (h_H by integer Bellman–Ford alone).
- **Lean soundness layer done:** `ThinCoupled.thinCoupled_sound` (any coupled thin certificate
  ⇒ density bound for configurations with all windows in a rotation-closed allowed set; standard
  axioms; `GolDensity/ThinCoupled/`).

**Lean prototype measurements (stage 3, 2026-11-08; `search/thin_cert_*.py`, `thin_chk_gen.py`,
`GolDensity/ThinCoupled/Proto6*`).**
- **3×6, end to end:** `ThinCoupled.Proto6.glue_free_density_le` proves that every configuration whose
  3×3 pair windows all lie in A2 has density ≤ 6373180/12582912 ≈ 0.506495 (integrated, standard
  axioms; 64 check modules, about 40 CPU-min, ≤ 9.4 GB each).
  - `allowed_rho` (A2 is rotation-closed) is a check over the set bits of the 4 096 successor masks
    (0.2 s), using ρ⁴ = id.
  - **Bug found and fixed:** NumPy had turned 64-bit masks ≥ 2⁶³ into floats, so the first
    `allowed` was A2 minus 33 codes, the all-dead window among them, and nearly vacuous. The
    regenerated masks agree with A2 on all 2¹⁸ codes, independently re-checked. The untracked
    3×8 data must be regenerated.
- **3×8:** an exact certificate at c = 6331561/12582912 ≈ 0.503187 (6·10⁵ horizontal, 4.9·10⁵
  vertical potentials, about 38 bits each), verified in Python on all 2 230 475 words.
  - Lean as built: 524 MB of `.olean` (about 400 bytes per entry, binary search trees), 12.4 ms per
    word, 19.8 GB peak in one module, so modules must be split finer. About 8 CPU-h in total.
- **3×11 as built:** about 1 000 CPU-h and 32 GB of `.olean`, infeasible.
- **Needed, in order:**
  1. packed tables (about 32 entries per Nat literal, about 40× smaller), with each check module
     importing only its slices;
  2. a faster kernel check (keys built incrementally down the rows, precomputed window terms,
     testBit; target about 1 ms per word);
  3. a smaller certificate (a secondary LP that shrinks h_V; 58% of the vertical values are already
     zero);
  4. the full 3×8 at under 1 CPU-h and under 10 GB before committing to 3×11 (then perhaps
     100 CPU-h and 1–3 GB).

**Bottlenecks if the 3×11 runs come back positive, and the Lean plan (2026-11-08).**
1. Glue completeness (the mathematical gap): A2 ∪ D = 1/2 at 3×11 is evidence, not proof. The full
   3×11 LP has 8·10¹² words; it needs a structural lemma (glue words have slack under an extended
   certificate) or a separation method that never lists the words.
2. Exactness: the repair loop from the high-accuracy certificate (run going, solver progress in
   `hp_3x11.highs.log`); the exact bound 0.500004 is already in hand.
3. Lean, the largest engineering task.
   - About 1.2·10⁷ potentials over 2.3·10⁸ A2 words, against vertical period 6 (7 MB, 3.6 CPU-h)
     and vertical period 7 (0.75 MB by symmetry, 16 CPU-h); data modules above about 10 MB have
     proved impractical.
   - Plan:
     - (i) the soundness layer: coupled thin certificate ⇒ density bound for oscillators with all
       windows allowed, rotation term included (running);
     - (ii) certificate compression: a secondary LP choosing a structured optimal dual (few
       values, local tables plus sparse corrections, the 8 symmetries);
     - (iii) a prototype at 3×8 (Lean theorem "glue-free density ≤ 0.5032") to measure the cost
       per word and the data size (running).
   - The glue part can enter Lean only as a proved lemma, so 1 and 3 are linked.

## Toward a full proof for period 2: evaluation and options (2026-11-06)

The goal is a proof of density ≤ 1/2 for period 2, not better numbers.

**Where we stand.**
- **Lean:** period 2 ≤ 0.50825 in general. Exactly 1/2 only for structured classes: vertical
  periods ≤ 6, short period vectors (with (5,1)), small glue families, laminated
  configurations, and the rigidity of the double stripes.
- **Computation, no counterexample anywhere:** vertical periods ≤ 9, translation families with
  r ≤ 10, every torus ≤ 50 cells. Glue costs density in every geometry measured: families about
  1/56 per glue window, lines of width ≤ 6 at least 1/28, finite boxes.
- **The obstruction:** the LP's fake solutions are real pieces of density-1/2 oscillators joined
  by seams that are consistent on every window of the LP and impossible in the plane: a 2D
  consistency (marginal) problem.
- **The new lever:** rotation coupling. It cuts the fakes (A2-only 0.502332 at 3×9 against the
  plateau 45/89) and halves the glue credit.
- **The crux:** a full proof needs either an exact finite certificate (LP value exactly 1/2 at some
  window; unknown whether one exists, and possibly beyond Lean's present scale), or an argument of
  unbounded range. "Glue costs density", proved in general, is as strong as the conjecture.

**Options.**
- **A. Decide whether a finite certificate can exist** (chosen 2026-11-06; days, mostly compute).
  - Follow the coupled fake solutions of the A2-only thin LP for k = 7–11 or more.
  - Test the Fine–Wilf hypothesis: the fakes are real dense strips sewn by seams of different
    vertical periods that agree on k rows; such seams exist at every height, which would rule out
    an exact thin certificate.
  - Test which 2D window shape kills the family (4 or 5 columns, with coupling), and estimate the
    certificate size if the value reaches 1/2.
  - Why first: every certificate proof depends on the answer, and it decides between B and C.
- **B. A certificate on real patches, in two steps** (if A is positive).
  - Step 1: a finite certificate for the glue-free sector with a small glue credit λ.
  - Step 2: a local rule that charges each glue window to slack in nearby genuine windows, found
    by an LP over structured transfers with constraints generated by SAT on real patches (real
    patches cannot contain fake seams).
  - Risks: the payment radius (G4: glue can be locally optimal in sparse surroundings) and the
    size of the Lean check.
- **C. An argument of unbounded range** (if A finds fakes at every window).
  - (i) Conjecture ⟸ all vertical periods (uniformly in p, e.g. by a potential computed by a finite
    weighted automaton reading the column) + uniform capping of strips (V4: bounded except the
    rigid double stripes, which the rigidity theorem isolates).
  - (ii) Matching: for period 2, density ≤ 1/2 ⟺ live stator ≤ dead stator; Hall's theorem, where
    the first test is whether minimal Hall violators stay bounded.
  - Research-level; start with falsification tests.

**Plan for A.**
- A1. Follow the fakes cheaply. Lower bounds suffice to show fakes persist: the LP restricted to the
  classes of the previous optimum and their neighbours gives value ≤ the full LP. Push k = 10–14
  this way; run the full A2 LP (upper bound) where it is affordable (k = 10 running).
- A2. Anatomy. Take an extreme coupled optimum at k = 8, 9, 10 (`p2_thin_vertex.py` plus coupling:
  crossover gives a vertex). Decompose it into vertically periodic strips and seams, and find the
  height at which each fake dies (`p2_thin_seams.py`; the coupling constraint does not depend on
  the height). Look at whether the strip periods grow with k and whether the rotated content is
  real.
- A3. Fine–Wilf test. If the seams pair periodic edges of different periods p, q with
  p + q − gcd(p, q) > k, each fake dies at a height set by its periods, and a new one with longer
  periods appears. The family persists iff dense strips and partners of unbounded periods exist:
  measure the densest strip of given width and period with the vertical-period tools.
- A4. 2D windows. Thin LPs four columns wide (4×k, coupled, A2-only) for small k: word counts first,
  then values. Do they remove the family at a fixed k?
- A5. Decision. The LP reaches exactly 1/2 at some reachable size → estimate the certificate size,
  then go to B. A fake family persists with excess decaying in k → thin windows cannot certify;
  if 4×k does not help either → C.

**Optimizations for these explorations.**
- LP solvers: HiGHS 1.15 has PDLP (first-order, scales to 10⁸ nonzeros, approximate) and a
  parallel IPM. Use PDLP for values and supports at large k, and exact IPM with crossover only on
  restricted supports.
- Restricted LPs as lower bounds (support classes plus neighbours) instead of full LPs, as the
  15-class runs did at 3×7–3×9.
- Warm starts: the potentials of height k − 1 extend to height k (keys of k rows from keys of
  k − 1 rows), giving a feasible dual and a starting point.
- Words: the A2 sector is 20–40 times smaller than the full one. Symmetry reduction under the
  shape group already gives 8×; with coupling no further group is available.
- Memory: the word arrays are int64 per row of 6 bits; packing k ≤ 10 rows into one uint64 per
  word saves about 10× and makes k = 11 fit.
- Seams and lifetimes are exact combinatorics (multisets of periodic windows), with no LP needed
  once a vertex is known.

**Results of A (2026-11-06; `p2_wide_thin.py`, `p2_rot_vertex.py`, `p2_word_extend.py`, logs in
`search/logs/impossibility/`).**
- **Values, coupled LP, A2 sector** (excess over 1/2 ×10⁴):

  | width \ height | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
  |---|---|---|---|---|---|---|---|
  | 3 | 122 | 75 | 65 | 37 | 32 | 23 | 20 |
  | 4 | 103 | 69 | 65 | 28 | 16 | | |
  | 5 | | 51 | 28 | (running) | | | |
  | 6 | | | 28 | | | | |

  No window up to 36 cells reaches 1/2. The excess falls roughly geometrically in the window area
  (about ×0.93 per cell, as for the full LPs since October): about 10⁻³ near 40 cells and never
  exactly 0 if the trend holds.
- **Glue plays no part.** With coupling the full LP equals the A2 LP (3×5: 0.507538; 4×4: 0.510344
  against the uncoupled full 0.510391), so the coupled fakes need no glue. The glue-charging step
  of option B is moot; the obstruction lies entirely inside the density-1/2 sector.
- **The fakes are splices of real strips.**
  - The extreme coupled optima at 3×6 and 3×7 decompose into vertically periodic 3-column strips
    (47 and 144 strips, periods up to 86 and 167). Each is feasible exactly up to its own height
    (`p2_thin_seams.py`: left and right edges first differ one row higher).
  - Fakes are replaced at the next height by others with longer periods: restricted to its 54
    classes, the 3×8 optimum gives exactly 1/2 at 3×9; the 66 classes of the 3×9 optimum still
    give 0.502007 at 3×10 and admit no pseudo-measure at 3×11.
  - At height 6, widths 3 and 4 give the same value; the value ≈ 0.502793 occurs at 4×7, 5×6 and
    6×6. Beyond about 4–5 columns, height is what limits a fake.
- **No cheap cut removes them.** Every one of the 2 330 words of the 3×7 fake extends to a valid
  9×13 patch (`p2_word_extend.py`; known orphans fail at once). The fake is made of real local
  patterns and is wrong only in how they are joined over long vertical distances: the 2D
  marginal problem, in its Fine–Wilf form.
- **Decision (A5), corrected on 2026-11-07 (previous section): the A2 sector reaches 1/2 at 3×11.** Recorded first: no finite certificate is within reach, and the mechanism (splicing periodic
  strips whose edges agree on k rows) is available at every height. A certificate, if one exists,
  is far beyond explicit LPs and beyond Lean. Option C is indicated. B survives only in a changed
  form: its real-patch idea does not help at the word level, since the fake words are real.
- **Optimizations used.**
  - PDLP is about 20× faster than the interior-point method at 3×9 (281 s against 5 782 s; same
    value to 10⁻⁶).
  - Sparse row triples built by joining (no dense tables) and 128-bit codes, so windows up to 6
    wide and rows up to 6×6 (7·10⁷ words, 1.3·10⁷ orbit rows, about 1 h) work.
  - Rows stored as uint8 or uint16.
  - Class-restricted LPs give lower bounds in seconds.

## Impossibility theorems and experiments: results (2026-11-06)

The plan (theorems I1–I5, experiments V1–V4) is in the next section. Logs are in
`search/logs/impossibility/` and `search/logs/gadget/`.

**Short version.**
- Two new Lean theorem types: double stripes are rigid, and laminated configurations have
  density ≤ 1/2.
- Every glue line of width ≤ 6 costs density (at least 1/28 per glue window).
- Coupling the thin LP with the 90° rotation breaks the 45/89 plateau: the A2-allowed values fall
  from 0.505618 to 0.502332 at 3×9.

**Proved in Lean (standard axioms).**
- **I3, rigidity** (`GolDensity/Rigidity.lean`, 11 s).
  - `Rigidity.dstripes_rigid`: for every R, if (A, B) agrees with the double stripes on
    Q(R+2) ∖ Q(R) and both Life equations hold on Q(R+1), then (A, B) is the double stripes on
    Q(R+2).
  - `double_stripes_no_finite_defect`: a period-2 configuration that agrees with the double
    stripes outside a finite set agrees with them everywhere (any position, orientation and
    phase).
  - Proof: peel rows from the top, not rings. A row is a walk in a graph on pairs of 4-bit
    columns, forced by the two stripe rows above, the collar cells at both ends and the equations
    on two rows. Five kernel checks; no corner or small-R cases. Only a U-shaped collar is used.
- **I1, laminated configurations** (`GolDensity/Laminated*.lean`, `search/laminated_lean.py`).
  - `Lam.laminated_density_le_half` turns kernel checks of a strip potential (bitsliced, as for
    vertical periods) into density ≤ 1/2 for period-2 configurations whose two generations agree
    with a slab on the rows 0, 1 mod (w + 2).
  - Instances: vertical stripes for w ≤ 5 (w = 6 building: 64 check modules, about 500 CPU-s and
    10 GB each); horizontal stripes and dead slabs for w ≤ 4. The w = 5 build takes 4 min.

**Computed.**
- **I2, finite defects.** No closure inside vertical stripes on Q(R) has more live cell-phases than
  the stripes, for R ≤ 5 and both alignments (`gadget/deficit_sign.py`; R = 5 takes 18–23 min;
  R = 6 running).
- **I4, the line κ (V2, `gadget/line_kappa.py`).**
  - 30 strip cases (width 1–6, the same density-1/2 background on both sides) carry glue on a
    cycle, and every one has κ_line > 0. No glue line costs zero.
  - Smallest κ_line:
    - vertical stripes: **1/28** (w = 5, 6; a 6-column cycle with deficit 2 and 56 glue windows);
    - horizontal stripes: 1/20 to 2/15;
    - double stripes, including the shift-2 phase wall: 1/18.
  - So every lamination by these strips has density ≤ 1/2 − φ_glue/28: the "charge sent along the
    wall" of the glue-line status exists for widths ≤ 6.
  - Dead | dead strips: the heaviest mean of live − w is at most 2/3 for w ≤ 6, below the 2
    cell-phases of slack per column of a dead slab.
- **V3, the 3×4 fake walls (`gadget/fake_wall.py`).**
  - The plan's premise was wrong: the 210-pattern support of the fake face contains no window of
    dead, stripes or double stripes. Its walls run between pieces of small oscillators.
  - Inside the support subshift (3 wide × 4 tall windows): every band lies on a cycle at height 4,
    12 do at height 5 (glue runs ≤ 2 columns), and none at height ≥ 6. With 4 wide × 3 tall
    windows nothing survives at height 5.
  - So the face is excluded by windows that are taller across the wall, not longer along it.
- **V4, the closing layer (`gadget/closing_layer.py`).** Layer = the closing radius into dead
  minus (n − 1)/2.
  - Vertical stripes, n = 4–40: 1.5–2.5.
  - (7,4) density-1/2 cycles, n = 4–40: 1.5–3.5.
  - Double stripes: 7.5, 8.5 and 9.5 at n = 4, 6, 8 (radius n + 5). The layer grows linearly.
    Presumably (not checked) a pinned patch forces a larger double-stripe region around itself, as
    a row of the rigidity proof is forced by the rows above it. So the rigid medium shows no
    uniform closing layer (into dead, n ≤ 8). The periodic-approximation argument of V4 would have
    to close double stripes into another background or handle them separately.

**V1, orientation coupling** (`p2_thin_rot.py`; the 3×3 marginal invariant under the 90°
rotation).

| window | full LP | full + rotation | A2-allowed | A2 + rotation |
|---|---|---|---|---|
| 3×4 | 88/171 = 0.514620 | 0.512195 | 0.514620 | 0.512195 |
| 3×5 | 0.509158 | **0.507538** | 0.509158 | 0.507538 |
| 3×6 | ≤ 0.506704 (GPU) | – | 0.506623 | 0.506494 |
| 3×7 | ≥ 45/89 | – | 0.505618 | 0.503667 |
| 3×8 | ≥ 45/89 | – | 0.505618 | 0.503185 |
| 3×9 | | – | 0.504065 | **0.502332** |

- **The 45/89 plateau is an orientation artefact.** The dense vertical stripe with fake vertical
  seams must reappear rotated, where the thin windows check it along its length. (Without coupling
  the plateau ends at 3×9 too, at 0.504065; coupling gains 0.0017 there.) At 3×8 the
  coupled optimum uses 54 classes (34 without coupling), less of the five A2 classes (mass 0.076
  against 0.135) and more of the A1 core motifs.
- **Glue credit.** With glue = outside the 1 191 set, λ* falls from 1/4 to 1/8 at 3×4 and at 3×5
  (Dinkelbach steps, `LAMBDA=newton`).
- **Full 3×5.** 0.507538 is below the Lean bound 0.50825. A Lean version needs a rotation
  transfer, sound by averaging over the four rotations of a configuration. It is not done: the
  gain over 0.50825 is small, and the user asked earlier not to push certificates.
- Whether the A2 + rotation values reach exactly 1/2 at a finite height decides whether the
  glue-free step of the dangerous-configurations strategy can work with coupled thin windows.

**What this says about the plan.**
- The line route works where it applies: lines of width ≤ 6 pay for glue (κ_line ≥ 1/28, against
  ≈ 1/56 for families), and laminations are proved in Lean.
- But the LP's fakes are not lines in a background: V3 shows the 3×4 fake walls die at height 6.
  The 3×7/3×8 fake was a vertical structure that coupling largely removes.
- So the obstruction to a finite certificate is two-dimensional consistency, and the cheapest
  lever found is orientation coupling.
- Next: the A2 + rotation series at k = 10 (about 4·10⁷ words); and whether coupling also lowers
  λ* at 3×5–3×6. The Peierls-type decomposition (plan, point 5) stays open.

## Impossibility of extended high-density structure, and the period-2 bound (2026-11-06, planned)

Question (user): can the U1–U3 results motivate theorems that rule out extended high-density
structures, and would such theorems help prove Δ₂ ≤ 1/2? This section is the plan; results are
in the previous section.

**The logic.**
1. **What a partial theorem buys.** A counterexample is itself an extended high-density
   structure, so a theorem "no structure of type T has density > 1/2" is the conjecture
   restricted to T. It helps the full bound only together with a reduction: every configuration
   of density > 1/2 contains type-T structure with positive density. The theorems we have are of
   this kind: vertical period ≤ 6 (Lean; ≤ 9 exact), families with r ≤ 10, tori ≤ 50 cells.
2. **Information findings do not enter a density proof.** Density cannot see finite-cost events,
   so no forcing, no wires, termination and the rigidity of double stripes cannot be used
   directly. Their role is reading R1:
   - A fake LP solution is consistent on every window of its size yet globally impossible.
   - A system that carries no information over long distances should expose that
     inconsistency at a bounded window size. That argues that a finite certificate exists.
   - No general theorem says so: the 2D marginal problem is undecidable.
3. **Three findings concern density.**
   - No positive finite defect in stripes (R ≤ 4; more is running).
   - No positive line defect of width ≤ 6 (stripes, dead and mixtures).
   - Every extendable 3×3 window occurs in a periodic configuration. This one adds nothing to the
     LPs: extension pruning (G2) already left 16/31 unchanged, so the fake solutions use real
     windows.
4. **Thin windows see horizontal walls only.**
   - A 3×k window contains the whole cross-section of a horizontal wall of width ≤ k − 4, with
     two background rows on each side. The thin LP's horizontal consistency is the strip
     transfer along the wall. So thin LPs check horizontal walls as U3 does, and U3 says these
     walls gain nothing.
   - A vertical structure they see only 3 columns at a time. A maximizing measure can be taken
     D4-invariant, but the thin LP couples nothing across the 90° rotation, so it can put its
     fake gain on vertical structures.
   - The 3×7/3×8 fake (45/89) is such a structure: a dense vertical stripe (vertical period 8,
     10 columns, density 17/32, all glue), sewn to sparse strips by vertical seams that agree
     on ≤ 8 rows.
   - The glue of the 3×4 fake face clusters into oscillating domain walls in vertical stripes.
5. **The excess sits on glue windows.**
   - With the exact genuine-only certificate g (3×3, 3×4, 3×5), the local excess
     e = density − 1/2 + ∇g is ≤ 0 on every genuine window. All excess sits on glue windows,
     at most λ* per window (1/4 on 3×3, 3/40 on 3×4).
   - Exact computations give the true cost of glue in each geometry:
     - area: families, vertical periods and tori, κ ≈ 1/56;
     - line: strips, not yet measured;
     - compact: boxes (`deficit_sign.py`).
   - Glue costing density in every geometry, plus a decomposition of glue clusters into these
     geometries, would give the conjecture: a Peierls argument with glue windows as contours.
   - The decomposition, including the corners and junctions where clusters meet, is the missing
     rigorous step, and it is as hard as the conjecture. U3 (no junctions, everything
     terminates) is evidence that junctions are benign, not a proof.
   - This is item 4 of the glue-line status ("a charge sent along the wall"), now with an exact
     tool for the line case.

**Theorems the data suggest.**
- **I1. Laminated configurations** (a partial result for the bound).
  - Statement: if a configuration agrees with vertical stripes on two consecutive rows out of
    every w + 2, with w ≤ 6, its density is ≤ 1/2. The same holds for dead and mixed slabs.
  - Proof: two background rows decouple the strips, and each strip has a Bellman–Ford potential
    (U3: the heaviest cycle mean is ≤ 0).
  - Lean: the VPeriodBits layer with fixed boundary rows in place of the cyclic wrap. A state
    has 4w = 24 bits at w = 6, the scale of vertical period 6 (3.6 CPU-h).
- **I2. Finite defects in stripes.** No closure on Q(R) inside vertical stripes has more live
  cell-phases than the stripes. Shown by SAT for R ≤ 4; R = 5–7 are running. Lean would need a
  fixed-boundary discharging certificate or kernel LRAT; not planned.
- **I3. Rigidity of double stripes, every R** (structural; of value for a paper, not for the
  bound).
  - Statement: a width-2 collar of double stripes forces the interior.
  - Proof idea, to be checked: peel one ring at a time. Along a side, the equations at the
    collar's inner row should fix the sum of every 3 consecutive unknown cells, so the row
    propagates from the corners. (Measured: one interior for R = 2, 4, 6, and the solver
    rejects every candidate pin in about a second per radius up to R = 10.)
  - Lean: a finite propagation lemma per residue mod 4, plus induction on R and the side length.
- **I4. Line κ** (to be computed in V2). In strips of width ≤ 6 over stripes, dead and mixtures,
  density ≤ 1/2 − κ_line·φ_glue (A2 glue), certified by Bellman–Ford with weight live + κ·glue.
  This is the line analogue of the family κ.
- **I5. The 3×3 language.** L₃(X₂) consists of 2 566 classes, each realized on a torus by an
  explicit closure, and the 537 orphans are UNSAT (DRUP proofs can be produced). This is a
  reference result, of no use to the LPs (point 3).

**Experiments that could move the bound** (cheapest first, each with a decision).
- **V1. Orientation coupling (about a day).**
  - Change: add to the thin LP the constraint that its 3×3 marginal is invariant under the 90°
    rotation. Equivalently, couple 3×k and k×3 windows on their common 3×3 marginal. This is
    valid because symmetrizing an invariant measure over D4 keeps its density.
  - Runs: 3×4, 3×5 (0.509158) and 3×6 on the full LP; 3×7 and 3×8 with A2 (45/89). At k = 7–8
    the rotated dense stripe (10 wide) is not yet contained in a window, so the effect may need
    k ≥ 10.
  - Decision: if the values drop, the fake was a vertical structure that horizontal checking
    removes; then couple more (3×j ↔ j×3 sub-windows through a second thin family). If nothing
    moves, the fake is two-dimensional and point 4 is not the obstruction.
  - Lean: a rotation transfer q(w) − q(rot w) is sound by averaging the inequality over the four
    rotations of a configuration, since density is rotation-invariant. This needs an extension
    of the certificate checker.
- **V2. Line κ (hours).** Parametric Bellman–Ford on the U3 strip graphs (glue = admissible
  windows outside A2):
  - strips w ≤ 6 over stripes, dead and mixtures;
  - strips between a stripe half-plane and a glue-crystal half-plane ((3,1) and (5,2); these
    need non-rectangular backgrounds).
  - Decision: κ_line > 0 everywhere means the wall charge exists for walls of width ≤ 6. Compare
    it with the 3×4 fake walls, which gain 1/4 cell per glue window.
- **V3. Lifetime of the fake walls (hours).** For the support of the 3×4 fake face (210
  patterns), find the longest path in the strip graph (w ≤ 6, stripes on both sides, rotated so
  the walls run along the strip) that uses only support windows.
  - A finite length L means that windows of about (w + 2) × L, long along the wall, exclude this
    face. That picks the next window shape instead of ever-larger squares.
  - Cycles would mean the fake wall is real. Its value is then the strip value (≤ 1/2), and the
    gain must come from combinations across the wall instead.
- **V4. Closing layer (hours; logic only).** Measure the closing radius of n×n patches of
  density-1/2 configurations, n = 4–16. A bounded layer would make Δ₂ the limit of torus maxima,
  so a counterexample would be periodic (this bears on R4). It does not prove the bound.

**Order, cost, stopping.**
- V1 first: it is the cheapest and acts on the bound directly.
- V2 and V3 together: the wall charge.
- I1 and I3 go to Lean only if a paper section needs them; I2 and I5 stay computational.
- Stop if V1–V3 all come back flat. Then the fake solutions are two-dimensional, and the line
  view has nothing more to give.
- Not planned: general "no wires" theorems (density-blind) and U4–U6.

## Undecidability: U1–U3 results (2026-11-06)

The plan and the readings R1–R4 are in the next section. Code is in `search/gadget/`, logs in
`search/logs/gadget/`.

**Short version: no forcing and no wire at these scales.**
- Every admissible 3×3 pair window is either an orphan or closes into dead or stripes within
  radius 11.
- Every extra structure in strips of width ≤ 6 over dead and stripes ends within 4 extra rows.
- The one rigid medium, double stripes, carries bands that cannot end. They are 1D (no turns, no
  junctions), and the medium itself closes.
- U4 is not triggered. Next is U7.

**U1. Gadget verifier** (`p2sat.py`, `drup_check.c`, `calibrate.py`, `calibrate_{4,5}.log`).
- The model:
  - one step of Life as a 190-clause CNF per cell-phase (agrees with the rule on all 1024
    assignments);
  - cells are free, fixed, or taken from a periodic background;
  - pins are passed as assumptions to one incremental CaDiCaL instance;
  - projected relation enumeration.
- UNSAT claims carry DRUP proofs, checked by a forward RUP checker (`drup_check`; it ignores
  deletions, which is sound).
- Calibration:
  - Period-2 configurations in a K×K box surrounded by dead cells, SAT versus brute force: K = 4
    gives 107 = 107 (83 still lifes); K = 5 gives 503 = 503 (417 still lifes).
  - The blinker, the block and a stripe window close into dead at radius 1, 1 and 2 (re-checked by
    numpy on a torus).
  - 5 462 of 44 919 admissible codes have no extension to Q(2); the first one's DRUP proof checks.
  - The five backgrounds (dead, vertical and horizontal stripes, and the double stripes `##..` /
    `..##` in both directions) are checked at import.
- The gadget format (interior, collar, ports, relation) is the `Model` API. There is no gadget to
  verify yet.

**U2. Forcing** (`close_radius.py`, `close_candidates.py`, `close_patches.py`, `deficit_sign.py`).
- Definitions:
  - The closing radius of a pin P is the least R such that P extends on Q(R) inside a fixed
    background on Q(R+2) ∖ Q(R), with both Life equations imposed on Q(R+1).
  - Free extension imposes the equations on Q(R−1) only.
- All 3 103 classes of admissible 3×3 pair windows (modulo symmetry and phase exchange):
  - Orphans (no free extension):
    - A2: 2 of 158 (0x17f4 and 0x8bba, radius 1). Neither occurs on any torus up to 8×8, so the
      A2 tables contain two harmless unrealizable classes; the allowed set includes every static
      and complementary window by design.
    - Not in A2: 535 of 2 945 (largest extension radius 1: 395; 2: 134; 3: 4; 4: 2).
  - The other 2 566 classes extend to Q(10), with no late orphan between radius 6 and 10, and
    **all of them close** into dead or stripes:
    - all 156 A2 classes within R ≤ 6;
    - not in A2: 1 802 by R = 6 and 607 more by R = 10; the last one, 0xd947, closes into dead
      at R = 11.
  - Nothing closes into double stripes, because a width-2 collar of double stripes forces the
    interior. There is one completion at R = 2, 4 and 6, against ≥ 50 for vertical stripes. Double
    stripes are rigid.
- Real density-1/2 pieces: all 586 distinct 5×5 patches of the 169 density-1/2 cycles of family
  (7,4) (the family of the period-176 oscillator) close into dead within R ≤ 10, and into
  stripes within R ≤ 10 (one patch only into the horizontal orientation).
- Deficit:
  - No closure in vertical stripes has more live cell-phases than the stripes themselves, for
    R ≤ 4 and both alignments (horizontal stripes follow by rotation). R = 5–7 are running.
  - The per-class least deficit (cardinality bisection, 10–90 s per class) was dropped:
    3 103 classes × 4 alignments takes days, and only the sign matters.
- Conclusion: at this scale a pin never forces unbounded structure.

**U3. Straight wires** (`strip_wire.py`, `u3_*.{sh,py}`, `strip_*.log`, `band_close*.log`).
- The strip graphs:
  - widths w ≤ 6 between two background half-planes, over all alignments of dead, vertical and
    horizontal stripes, and their mixtures;
  - trimmed to bi-infinite walks, then split into SCCs and pair classes;
  - the tight subgraph comes from a Bellman–Ford potential.
- Tight subgraph: the heaviest cycle mean is ≤ 0 everywhere, after a slab correction for
  horizontal stripes, so there is no positive line defect.
- Full graphs:
  - several recurrent SCCs (up to 24 at w = 6), mostly incomparable;
  - one-way pairs from w = 4; forks, joins and a few diamonds only at w = 6 (dead | hstripes has
    5 diamonds, gone at w = 7).
  - In the tight subgraphs of stripes, the diamonds are horizontal slip lines: blocks of ≥ 2 rows
    shifted by one column cost nothing, and they switch at finite cost.
- Termination test:
  - Setup: a SAT box with m extra free rows on each side and length L; structure A is pinned at
    the left, and structure B is given by a disjunction over its phases at the right.
  - Result: **all 226 non-base SCCs** of the 30 cases (w = 4–6, dead and stripes) end in the base
    structure and start from it within m ≤ 4 (most within m ≤ 1). The apparent wires are
    artifacts of the strip width.
  - The stopping rule "one recurrent SCC" is not met literally, but every extra SCC terminates
    once it has room.
- Double stripes:
  - Along the stripes there are only rigid phase walls (shift 2); a shift of 1 is impossible.
  - Across the stripes there are bands of period 12: 2 rows of flipped phase, with Z/3-like
    labels. There are 3, 9 and 18 band SCCs at w = 4, 5 and 6, and none connects to the
    background within m = 6.
  - So bands cannot end inside double stripes. They cannot turn either, since there is no
    structure in the perpendicular direction, so there are no junctions.
  - A 12×8 band segment closes into dead, vertical stripes and horizontal stripes at R = 13, 13
    and 12 (plain double stripes: 15). What a pin cannot remove locally is the medium, not the
    band, and the medium itself closes.

**Interpretation.**
- R2 shows nothing undecidable for 3×3–5×5 pins, closing radius ≤ 11, and strips ≤ 6.
- Density is blind to finite-cost events. Labels that switch at finite cost (slip lines, every
  terminating structure) cannot carry a density gap, so they are no material for R3 or R4.
- The only unterminable lines, the double-stripe bands, are 1D and parallel: a 1D system of
  labels, which is decidable.

**Next.**
- U7: rigidity statements for the tight sector.
- At most three further probes:
  - a C strip enumerator for w = 7–8 (the Python version used 11 GB at w = 7);
  - diagonal strips, in the `vper_shear` frame;
  - band–wall crossings in double stripes, the one possible junction.
- Stop the U line unless one of them finds a junction.

## Undecidability and period-2 gadgets: interpretation and milestones (2026-11-05, planned)

Source: `background/life_period2_gadgets_and_undecidibility/Gadgets_and_Undecidability.md` (memo;
the .tex/.pdf have the same content). Idea (user): test whether the period-2 bound 1/2 is
"undecidable" by encoding Wang tiles into local period-2 interactions (gadgets). U1–U3 done
(previous section).

**What can be undecidable.** Δ₂ (the maximal density of invariant measures on
X₂ = {(A, B) : F(A) = B, F(B) = A}) is one number, and Δ₂ ≤ 1/2 is one sentence: true or false.
Computability needs a variable input; independence from ZFC is a different question that gadgets
cannot test. Readings, most relevant to this project first:
- **R1, a finite proof.** The hope behind the idea is that the slow convergence of local bounds
  (0.51123, 0.5089, 0.50825; strip LP 45/89 on 3×7 and 3×8 even with A2) reflects universality.
  The two are logically separate:
  - With a gap (Δ < q) a finite certificate always exists, because U_n → Δ (compactness; memo §6,
    and `Thin.tendsto_c2thin` here). Only a tight bound, Δ = q attained (our case), can lack one.
  - Universal maximizers do not block a finite proof. In the memo's benchmark (§3), Δ(T) ≤ 1 is
    trivial while the maximizers are all the T-tilings. Elkies' 3×3 certificate is exact although
    density-1/2 still lifes have positive entropy.
  - In rich families of SFTs, "Δ ≤ q" is plausibly Π₂-complete (as entropy is for 2D SFTs,
    Hochman–Meyerovitch), so tight bounds without finite certificates exist in families. No
    family-level theorem says whether Life's bound is one of them.
  What gadgets can show: whether X₂, or its density-1/2 sector, is rich enough that a proof must
  use Life-specific structure. Our fake LP solutions so far are geometric, not computational (a
  dense period-8 stripe of density 17/32 plus seams that agree on ≤ 8 rows).
- **R2, pinned extension (memo Q1).** EXT₂(P): does the finite paired pattern P extend to a
  configuration of X₂? Non-extension has a finite witness, so EXT₂ is co-r.e. Undecidability needs
  a finite pin to *force* unbounded structure.
- **R3, the zero-deficit sector.** Can density-1/2 configurations (no glue; windows in A2) carry
  wires and gates? This version bears directly on our method:
  - Universal maximizers would explain why the allowed set keeps growing (1191 → A1 → A2, with
    witnesses of covolume 56 and period 176), and why no search alone can certify closure.
  - Rigid maximizers would support the closure route.
- **R4, an aperiodic counterexample.** In a 2D SFT the maximal density need not be approached by
  periodic points. A tiling-driven configuration above 1/2 would be invisible to the torus,
  cylinder and family searches, though still capped by the LP bound (≤ 0.50825). If Δ₂ ≤ 1/2, no
  such construction exists (the memo's compatibility warning).
- **A trivial variant, not informative.** With a variable forbidden list F, emptiness of X₂^F is
  undecidable for a cheap reason. X₂ contains a free full shift on a grid (blocks at spacing 4
  can be placed independently: checked on 200 random 48×48 tori; spacing 3 fails). So F can carve
  out a framed macrotile encoding of any Wang SFT inside the still lifes. That says nothing about
  Life: the rules must stay fixed and only finite pins may vary (memo §3, "Limitation").

**Already in place (memo milestone A, mostly).**
- Exact model: `Defs.lean`.
- Period-2 SAT encodings: `p2_extend_sat.py`, `p2_glue_cluster.py`, `hall_violator_sat.py`,
  `moving_defect_sat.py`.
- Independent checks of witnesses in both time directions: `fam_cycles_check.py`.
- Torus enumerators: `torus/cycles.c`, `p2dump.c`.
- Transfer graphs with tight-subgraph SCCs: `vper_tight.c`, `vper_sym.c`, `fam_core*`,
  `vper_shear.c`.
- Kernel checks of finite universal statements: `Bitslice.lean`.

Missing: UNSAT certificates (pysat 1.9 CaDiCaL logs DRAT; drat-trim still to be built) and a
gadget format (interior, collar, ports, relation).

**Milestones.** Negative results record their exact search domain.
- **U0. Literature (short).**
  - Salo–Törmä's predecessor gadgets: what survives the second equation F(B) = A.
  - Undecidable extension for fixed 2D SFTs (computation seeded in a cone).
  - Known still-life and oscillator "wires" in the Life community, and whether they can end.
- **U1. Gadget verifier.** A gadget is a region Q with pinned cells, a collar of width c, and
  ports.
  - Soundness is UNSAT of "valid on Q plus the collar, and a port value outside R_G". This covers
    every infinite completion, because each one restricts to Q plus the collar.
  - Completeness is a SAT witness for each tuple of R_G, plus an explicit eventually periodic
    infinite extension, checked in both time directions.
  - UNSAT claims carry DRAT proofs; small ones can be kernel-checked with Bitslice.
  - Calibration objects: the blinker, the block grid, stripes, the (7,4) period-176 oscillator.
- **U2. Forcing (decides R2 at small scale; cheap).**
  - The closing radius of a pin P is the least R such that P extends on Q_R with an outer collar
    equal to a fixed background: dead, stripes, or a density-1/2 still life.
  - Measure it for every small pin, modulo symmetry: all 3×3 pair windows (A2 and the
    non-allowed ones) and 4×4 patches.
  - A pin that extends on every tested Q_R but closes on none is a candidate unterminable line
    defect. That is the only way a finite pin can force unbounded structure.
  - If an extendable pin always closes within a computable radius, EXT₂ is decidable.
  - Zero-deficit variant: closing into a density-1/2 background at O(1) deficit (walls cost O(1),
    `p2_walls.py`).
- **U3. Wires (can information travel?).**
  - A straight wire is a strip of width w between two half-planes of a fixed periodic background.
  - Its transfer graph along the strip has two consecutive cross-sections (both phases, 4w bits,
    plus the background phase) as states, and valid triples with the sides fixed as edges. This
    is `vper_tight.c` with the cyclic boundary replaced by the background; w ≤ 6 means ≤ 2²⁴
    states, the size of the vertical-period-6 graph.
  - A k-state wire is k recurrent SCCs with no path between them, so the state at one end fixes
    the other. A one-way path is a diode; one recurrent SCC transmits nothing over long distances.
  - Run it on the full graph and on the tight (zero-deficit) subgraph.
  - Backgrounds: dead; vertical and horizontal stripes; the (3,1) and (5,2) crystals; density-1/2
    still lifes. Diagonal wires through sheared strips.
  - First candidates: the zero-cost walls between ground states (`p2_walls.py`), and whether the
    tight SCCs on cylinders p = 7–11 are mutually unreachable (p = 8 has a positive-entropy
    component).
  - **Stop** if every strip graph with w ≤ 6 and background period ≤ 4 has a single recurrent
    SCC: there are no straight wires at that scale. Then go to U7.
- **U4. Junctions and gates (only with a U3 wire).**
  - Turns, fanout, and one nonlinear relation (NAND, or XOR for a planar crossover), each verified
    by U1 against all collar completions.
  - Wire ends are pinned SCC segments.
  - A truth table read off a few witnesses does not count.
- **U5. Tiling reduction (research-level; only with U4).**
  - A macrotile with ports for the edge colors, and a computable map from T to finite pins P_T.
  - Both directions must hold for every infinite extension, with an adversarial search for
    bypasses and unintended backgrounds.
  - A finite pin cannot force a plane-filling scaffold except through unterminable U2 structures.
    A computation seeded in a cone (the standard route for fixed SFTs) needs forced propagation
    only in a sector.
- **U6. Density (memo E).**
  - The four-class ledger (S, D, X, Y) for gadgets and seams.
  - Whether gadgets fit in the zero-deficit sector. If they do (R3), pinned density-1/2 extension
    is undecidable.
  - No gap above 1/2 is possible if Δ₂ ≤ 1/2.
- **U7. Structural alternative (memo F; the likely outcome).** If U2 and U3 find no forcing and no
  wires in the zero-deficit sector, turn that into rigidity statements: strip graphs of the tight
  sector have one recurrent SCC, with explicit components. That is what the closure route needs
  ("A2 is closed" for strips of every width), and it is a Lean target for the bitsliced checks.

**Order and cost.**
1. U1: about a day of tooling.
2. U2 and U3 in parallel: hours to a day of compute each, on existing code.
3. U4 and beyond only after a positive U3.

**Lean.** Only the finite gadget relations, via Bitslice. A formal undecidability theorem would
need the domino problem in Lean (Mathlib has Turing machines, not Berger's theorem), so it is out
of scope unless U5 succeeds.

## The structural note: evaluation and new approaches (2026-11-05)

`background/period2_life_structural_note/` (memo from another model, 5 Nov 2026). Scripts:
`search/p2_note_checks.py`, `search/torus/hall_tori.py`, `search/hall_violator_sat.py`.

**Already in the project.** The central reduction (density ≤ 1/2 ⟺ |S| ≤ |D|, S = live in both
phases, D = dead in both, the rotor drops out) is in the main paper ("Why period 2 is different"),
in the 2026-10-31 ideas below and in E9. It is not a new constraint: per cell, a + b − 1 = 1_S − 1_D,
which is the weight every LP, κ computation and Bellman–Ford potential here already uses. Elkies for
S (n_S ≤ 3 on S) and the split of the rotor were tested and refuted (paper, "The rotor cannot be
split"); positive-definite / Fourier cuts (E5) add nothing on 3×3; width-w transfer graphs with
zero-slack components are the vertical-period computation (p ≤ 9); the defect-flow certificate is the
discharging LP; the stability statement is the κ*·glue trade-off.

**New in the note, checked.**
1. *Complementary oscillators are double stripes* (S = D = ∅, F(A) = ¬A). The note's equation
   Kσ = 2σ (σ = ±1 on the rotor) plus rationality closes the classification: on a torus σ is a sum of
   characters with (1 + 2cos k₁)(1 + 2cos k₂) = 3; u = 1 + 2cos k₁ and v = 1 + 2cos k₂ are algebraic
   integers with all conjugates in [−1, 3] and uv = 3, so all conjugates lie in [1, 3], i.e.
   cos(j k₁) ≥ 0 for every unit j mod the denominator m, which forces m ∈ {1, 4, 6} (a unit always
   lies in (m/4, 3m/4) otherwise; checked m ≤ 5000); hence {u, v} = {1, 3}, k ∈ {(0, ±π/2), (±π/2, 0)},
   and a ±1 function with that spectrum is a row or column pattern 1100. With Herva–Kari (complementary
   ⟹ doubly periodic) this classifies them in the plane. Cylinders of width ≤ 8 agree. Probably known
   in the perfect-colouring literature (perfect 2-colourings of the king grid); worth a remark.
2. *Local rigidity.* An all-rotor 5×5 patch forces a double-stripe 3×3 interior; the all-rotor 7×7
   patches are exactly the 8 double-stripe patches.
3. *Glue lives on interfaces.* Every glue window of the 19 atlas patterns (crystals, witnesses) mixes
   S/D cells with rotor cells. (Partly by construction: static and complementary windows are allowed.)
4. *Radius-1 matching.* Every one of the 69 825 period-2 orbits on tori with 3 to 28 cells, the
   26 100 still lifes on tori ≤ 20 cells and the 19 atlas patterns (P176, the witness, the 41-cell
   orbit, all 15 κ* minimizers) has an injection of S into D that matches each stator to an
   adjacent cell (`logs/hall_tori_*.log`, `logs/hall_still_3_20.log`).

**Approaches to try.**
* **H1: radius-1 stator → dead injection.** Conjecture: every period-2 configuration has an injection
  S → D with each stator matched to a neighbour. Strictly stronger than the period-2 bound (Hall plus
  compactness gives |S ∩ Q| ≤ |D ∩ Q⁺|; Mathlib has Hall's theorem for infinite families). Why it
  could succeed where windows stall: a window certificate is a *local rule* for the transport, and the
  LP values say no such rule exists on small windows; Hall needs only *existence*, which alternating
  paths can coordinate globally. H1 fails iff some finite U ⊆ S has |N(U) ∩ D| < |U| (a Hall
  violator), a finite object that SAT can look for.
  - Local search (`hall_violator_sat.py`, Life at U and all its neighbours, outside free): no violator
    fits in a 4×4 box (a proof for those sizes); a 5×5 box admits a locally consistent one,
    `logs/hall_violator_box.log`: three stator rows of 3–4 cells (stripes) with dead rows between,
    capped by rotor rows of pattern X Y D. Mechanism: a stator row needs ≥ 3 dead cells among its 6
    vertical neighbours, but stacked stripes share each inner dead row between two stator rows, and a
    rotor row X Y D can cap the band with dead density 1/3 (a single row cannot be capped on both
    sides: its stators would see two X), so a capped band of k ≥ 2 rows and length L > 6(k − 1) + 4
    would violate H1. Decisive question: does such a cap occur in a genuine oscillator?
    **No** (`hall_cap_sat.py`, `logs/hall_cap_sat.log`): with Life everywhere on W × H tori
    (W ∈ {6, 9, 12}, H ∈ {8, 10, 12}) the two caps of a full two-row band need ≥ W dead cells in total;
    the best cap is X D Y D (period 4, dead density 1/2), so a capped band has Hall surplus exactly 0:
    tight, not violating. The box violator lives on the unconstrained outside. A general whole-torus
    search (`TORUS=AxB hall_violator_sat.py`) finds no violator on the 6×6 torus but takes 23 min per
    torus in this encoding.
  - Next: (i) grow the local search (Life on a wider margin around U, m = 5, 6, ...) and keep the
    smallest violators that survive; each must fail to close, as the band does, and the reason is a
    candidate lemma; (ii) a faster whole-torus search (fix U's shape from the box violators, or a
    column transfer matrix with the Hall deficit as weight); (iii) structure of the tight cases
    (surplus 0: perfect matchings, Dulmage–Mendelsohn decomposition of the S–D graph, alternating
    cycles as the freedom), which is where a proof has to be exact; (iv) if H1 fails somewhere, the
    least radius R for which it holds and the same census.
* **Interface accounting.** Pure-stator windows are still-life windows (Elkies' local discharging
  bounds them), pure-rotor windows are double stripes (rigid, density exactly 1/2), so every excess and
  every glue window sits on mixed windows. Reorganize the κ/glue accounting by interface type
  (still-life | double stripes | other density-1/2 orbit) and measure the deficit per unit interface
  length on the crystals. This is the glue program in coordinates that show the interfaces.
* **One-hop transport LP on 5×5 windows** (local version of H1): each stator sends weight to
  adjacent dead cells as a function of its 3×3 pair window; check that every dead cell receives ≤ 1
  on every locally consistent 5×5 pattern (cutting planes with a SAT/MaxSAT oracle). Feasible would
  mean a 5×5×2 certificate for the period-2 bound; expected infeasible (4×4 LP 0.5104, excess ≈ ×0.93
  per window cell), but it is far smaller than the general 5×5 LP and its dual locates the obstruction.
  Lower priority.

**Not adopted.** Bounded-radius matching as a local certificate (it is the LP; the 2026-10-31 note
stands); the summed spectral identity σᵀ(K − 2I)σ = E(S, R) − E(D, R) and the identity
3(|X| − |Y|) = E(S, X) − E(S, Y) (linear consequences of the 3×3 rule, already implied by every
window LP).

## Lean at scale: bitsliced kernel checks, and why not SNARKs (2026-11-05)

**Question.** Can succinct proofs, Merkle trees, zero knowledge or zk-SNARKs give Lean proofs for
the large families and vertical periods at acceptable cost?

**Cryptographic routes: no.** A SNARK/STARK proves "this computation accepted" with soundness that
is computational (knowledge assumptions, pairings) or holds in the random-oracle model (Fiat–Shamir):
accepting proofs of false statements exist and are only hard to find. Turning a verified proof into
a Lean theorem needs an axiom about the hash or the group (forbidden here, and not a true mathematical
statement for a fixed hash). Zero knowledge hides a witness we want to publish. Provers (zkVMs) cost
10⁴–10⁶× native execution, so even the p = 6 search (53 s natively) becomes weeks. Sum-check / GKR
interactive proofs are unconditional but probabilistic, and derandomizing them removes the savings.
Merkle trees: inside the kernel hashing only adds work, since every leaf must still be checked; the
useful part (independently checkable, content-addressed chunks combined by a small top theorem, built
in parallel or on other machines, cached by hash) is what Lake modules and `.olean` caching already
provide, and what the prefix-lemma split uses.

**Deterministic analogue that works: bitslicing.** The kernel evaluates `Nat` `land`, `lor`, `xor`,
shifts, `mul`, `div`, `pow`, `beq` on literals with GMP (checked: 2²⁸-bit numbers in seconds; false
statements rejected). A check over 2ᵏ patterns becomes a few hundred big-number operations on
2ᵏ-bit masks (bit s of the mask of cell i is bit i of s), like SIMD with 2ᵏ lanes.
`search/bitslice_vper.py` (benchmark, not in the build): vertical period p, Bellman–Ford potential h
on column pairs, for each middle column M one theorem `valid M &&& violation M = 0` over all (L, R):
Life (both directions, partial Life at the side cells, exactly the admissible words) as a gate
circuit (407–647 gates), h(L, M) as threshold tables repeated over R (one multiplication), h(M, R)
spread over L (2p masked-shift steps). Measured, core check only:

| p | slots per M | middle columns | time | memory | current Lean proof |
|---|---|---|---|---|---|
| 4 | 2¹⁶ | 256 | 1.65 s | 0.6 GB | 15 CPU-min |
| 5 | 2²⁰ | 1 024 | 18.5 s | 2.5 GB | ≈ 7 CPU-h |
| 6 | 2²⁴ | 4 096 | ≈ 2.3 CPU-h (8 parts × ≈ 1 000 s, loaded machine) | 3.9 GB per part | infeasible (53 GB lemma) |

A certificate with one potential lowered on a tight edge is rejected (exactly the theorem holding
that column fails).

**Scaling.** Cost ∝ raw slots 2⁶ᵖ × gates, not valid edges (≈ 17ᵖ), so the waste grows 3.8× per p.
With the symmetry of the column graph (4p) and splitting each M into slot blocks to bound memory:
p = 7 ≈ 3–7 CPU-h, p = 8 ≈ 150 CPU-h (cluster), p = 9 out of reach without enumerating rows
explicitly (hybrid: DFS over the first rows with pruning, bitslice the rest).
**Families:** evaluation is no longer the problem, the potential is: it must hold on every admissible
edge, not just the core, and as a table over 2⁴ʳ states it is 2³² entries at r = 8. Needed: a compact
potential (decision tree over the admissible states E, or a sum of local tables found by LP), or a
Lean-checkable trimming argument reducing to the core.

**Done: the soundness layer and vertical period 6 (2026-11-05).** `GolDensity/Bitslice.lean`
(masks over 2ⁿ slots; Life as a gate circuit, `lifeB_spec` by `decide` on 512 cases; `testBit_bad`:
bit (L, R) of the bad mask of M is `!edgeOK p L M R`; the potential as nested threshold planes with
row and column views; `vchk_sound`: a passing check gives live(M) + h(L, M) ≤ p + h(M, R) on every
valid triple) and `GolDensity/VPeriodBits.lean` (columns of an oscillator are valid triples;
telescoping; `vperiod_density_le_half : nestedOK T → (∀ M, vchk p T M) → DensBound2 (0, p) (1/2)`).
GCert is bypassed, and the potential is data: chunk assembly needs no lemma. Generator
`search/vper_bits_lean.py`, build `search/vper_bits_build.sh P FILES JOBS`.
- p = 4: `period2_density_le_half_of_vperiod4_bits`, 31 s (against 15 CPU-min).
- **p = 6: `period2_density_le_half_of_vperiod6`, `…hperiod6` (new, |s|² = 36)**, standard axioms;
  potential 0..6 on 2 309 999 pairs (11 736 534 edges), 6 planes, 7.3 MB; 4 096 checks in 32 modules,
  3.6 CPU-h user (5.7 h of module wall time, 3 in parallel on a loaded machine), ≤ 9.4 GB per module.
- Negative test (PERTURB=1): the kernel rejects exactly the perturbed column.
- **p = 7 next:** per check 16× the slots (2²⁸), 4× the columns (16 384): ≈ 230 CPU-h as is.
  Symmetry: the least Bellman–Ford potential is invariant under the row rotations, the vertical
  flip and the phase exchange (28 for p = 7; the left–right flip reverses edges and is not used),
  so check one M per orbit (≈ 600) and prove invariance of the planes in the kernel: a symmetry
  permutes the bits of the slot index, i.e. O(p) delta swaps (masked shifts) per plane, plus a
  lemma that `edgeOK` and `liveBits` commute with it. Estimate ≈ 8–10 CPU-h; memory per check at
  2²⁸ slots (masks of 32 MB, hundreds of gates) still to measure, possibly splitting slots by R.
  p = 8 (≈ 2³² slots, 65 536 columns) needs the hybrid (enumerate rows, bitslice the rest).

## A1 is not closed: family (7,4) (2026-11-05)

**Finding.** The closure test for |a| + |b| = 11 (`fam_core_sym` core, 7 649 034 states, then
`fam_tight` relative to A1) finds a density-1/2 cycle in family (7,4) with 24 window codes outside
A1. `fam_cycles_check.py` rebuilds every cycle (362) as a torus pattern and checks Life in both
directions, density exactly 1/2 and admissibility directly: one genuine period-2 oscillator of
period 176 (lattice ⟨(7,4), (9,−20)⟩, 88 + 88 live) has 48 of its 352 windows outside A1, in 5
classes: **0x026b0, 0x0527c, 0x08dd3, 0x0cfe9, 0x28fcf**. These are exactly the five classes of the
full 3×7 strip LP's irreducible set that lie outside A1 (see below): part of what looked like the
LP's fake solution is the window set of a real oscillator.
Positive control: against the old list, (7,4) shows 23 classes = 18 of the vertical-period-8 set +
these 5, nothing else.

**A2 = A1 + the 5 classes** (80 windows): 1 681 windows, 158 of 3 103 admissible classes
(`logs/p2_allowed_A2_extra.npy`, `logs/fam_tight_tables_A2.bin`). Closed for (7,4) and, re-run, for
every family r ≤ 10 (`logs/fam_tight_A2_r10.log`). Some κ* minimizers lose glue relative to A2
((5,2) 38 → 26, (7,1) 76 → 68, (5,4) 68 → 60), so the A1 constants are not A2 constants.

**Consequence to check first.** The corrected strategy needs the allowed-only 3×7 LP to be 1/2; with
A1 it is, but the full LP's ≥ 45/89 uses these 5 classes. Running: allowed-only 3×7, 3×8 LP with
A2 (`CLASS=<36 classes> KMIN=7 p2_motif_thin.py 8`, `logs/p2_motif_thin_A2_k78.log`): **45/89 on 3×7
and on 3×8**, above 1/2. The (7,4) oscillator's windows suffice to build the fake solution without
glue, so 3×7 and 3×8 strips cannot carry the glue-free step with A2; the strip height must grow, or
the step must change.

**Still running.** Cores of (10,1), (9,2), (8,3), (6,5) (chain relative to A1; re-run `fam_tight`
with the A2 tables). **Done: vector 2·(3,1)** (`vper_shear 3 2`, `logs/vper_shear.log`): density ≤ 1/2
(2 017 716 561 words, Bellman–Ford converged after 24 passes, 85 782 s); its density-1/2 cycles use
131 window codes, all allowed. Engineering: `fam_core_fast.c` (per-test
bit tables instead of the 128 MB projection table; identical output on (5,4), 1.5× less CPU so far).
Pass 1 of the core build is mostly the partial-window enumeration, not the K-step searches.

**Overview page.** Interactive atlas of these constructions (pattern explorer with glue by allowed
set, family and column strips, κ*, closure table): https://claude.ai/artifact/QP987f1TUtacDKH4g4EA3e

## Assessment after the closure failure (2026-11-04, evening)

**What broke.** The 1 191-window allowed set is incomplete (details in the TODO below): a
period-2 oscillator of density exactly 1/2 on an 8 × 14 torus ((7,4), 56 cells) has 64 "glue"
windows, and the exact closure for vertical period 8 finds 31 glue classes on density-1/2
cycles, the three core motifs among them. With them allowed, the allowed windows alone give the
full 3×3 and 3×4 values (16/31, 88/171). So the fake solutions of the small windows are made of
windows that real density-1/2 oscillators contain, and the dangerous-configurations premise
("the excess is glue; real configurations pay for glue") fails as stated. κ*(7,4) = 0 for the
present definition; the falling record was partly an artefact of the incomplete list.

**What survives.**
- New exact results: every period-2 oscillator with vertical period ≤ 8 has density ≤ 1/2
  (`vper_tight.c`; 6, 7, 8 are new, ≤ 5 is in Lean); κ = 1/24, 1/44, 1/42, 1/32 for vertical
  periods 4–7 (old glue).
- The full 3 × k thin LP: 3×5 = 0.509158 exactly (symmetry reduction); 3×7 and 3×8 ≥ 45/89
  (the 15-class support), so no 3×7 or 3×8 thin-window proof; anatomy of the fake solution
  (dense period-8 stripe of density 17/32 with seams that agree on ≤ 8 rows).
- The Lean theorems (about the explicit 1 191-code set), the family computations as stated
  for that set, and the lineage ground-state results relative to it.

**Decision pending (user).** The article: keep with glue defined relative to small tori and the
correction stated (done for now), rewrite around what survives, or set aside. User: "record this
and continue".

**Enlarged allowed set A1 = 1 191 windows + the 31 classes.** Allowed-only thin LP: 16/31, 88/171,
0.508251, 0.506494, **1/2 at 3×7** (`logs/p2_motif_thin_A1*.log`). So a corrected strategy with
A1 as the allowed set and 3×7 strips is still possible on its first step; the full 3×7 LP
(≥ 45/89) must then use windows outside A1: five classes of the 3×7 irreducible set are outside
it (0x026b0, 0x0527c, 0x08dd3, 0x0cfe9, 0x28fcf). Restricted closure probe (`p2_vperiod_closure.py`
on 143 classes = the 130 + the 31): p = 9, 10 add nothing beyond A1 (p = 11 running).
Family constants relative to A1 (1 601 windows; `EXTRA_ALLOWED=logs/p2_allowed_A1_extra.npy
p2_kappa_family_cert.py`, `logs/p2_kappa_family_cert_A1.log`): (2,1) 1/10 (was 1/14), (3,1) 1/50
(1/50), (3,2) 1/22 (1/26), (4,1) 1/44 (1/48), (5,1) 1/36 (1/42), **(5,2) 1/38 (1/56)**, (4,3) 1/34
(1/42), (6,1) 1/26 (1/26). The (5,2) record was mostly glue that occurs at density 1/2; relative
to A1 the smallest constant up to |a| + |b| = 7 is (3,1)'s 1/50, whose crystal uses none of the
31 classes. r = 8–10 relative to A1 (`CORE=1`, `logs/p2_kappa_family_cert_A1_r810.log`): (7,1)
1/38 (1/38), (5,3) 1/36 (1/42), **(8,1) 1/58 (1/58)**, (7,2) 1/32 (1/40), (5,4) 1/34 (1/38),
(9,1) 1/56 (1/68), (7,3) 1/42 (1/56). **Record relative to A1: 1/50 (r = 4), 1/58 (r = 9), nothing
lower at r = 10** (old: 1/50, 1/56, 1/58, 1/68). The (8,1) and (3,1) crystals use none of the 31
classes; the (9,1) and (5,2) records did.
Potentials of the exact vertical-period certificates: max π = p for p = 4 … 8, attained by a single
fully live column, so no block of columns has more excess than one column (bounded discrepancy,
linear in the height); not a closed-form rule (π varies by up to p − 1 at fixed column counts).
`vper_sym.c`: potentials on classes of keys (rotations × phase swap × flip, order 4p) in a hash
table, quotient tight graph; reproduces p = 5, 6, 7, 8 exactly (now with dynamic scheduling).
**p = 9 (4.0·10¹⁰ words, 9·10⁷ key classes, 1.9 h on 11 threads; `logs/vper_sym_9.log`): density
≤ 1/2 for every period-2 oscillator with vertical period 9, and no glue window at all on its
density-1/2 cycles** (not even the 31 classes). So the exact closure over vertical periods ≤ 9 is
A1, and A1 is also closed for every family with |a| + |b| ≤ 10 (κ* > 0 relative to A1) and,
in the 143-class probe, for vertical periods ≤ 11. Vertical period 10 (~6·10¹¹ words, ~10⁹ key
classes) is out of reach with this code.

**Next.** (i) Does the closure keep growing with the period? Done for vertical periods ≤ 9 and
families r ≤ 10: it is A1 (period 8 only). The allowed-only thin LP for A1 reaches 1/2 at 3×7.
(ii) What are the density-1/2 period-8 oscillators that carry the 31 classes (the tight
cycles of `vper_tight`): one structure or many? **Answer** (`p2_vper_cycles.py 8 logs/vper8`,
`vper_tight` now also writes the cycle words): the 2 076 words on density-1/2 cycles form 49
components, and all 31 classes lie in **one component** of 544 nodes and 720 edges (688 with
glue), **growth rate 1.388 per column (entropy 0.328)**, with closed walks of lengths 14 (the
8 × 14 witness), 19, 20, 24, 28, …, and **no glue-free cycle** inside it. So the "glue" of the
old list occurs in a positive-entropy family of density-1/2 oscillators of vertical period 8, a
phase of its own made of glue, not a rare exception; the shortest glue cycle besides the witness
is 19 columns (80 glue windows of 152), checked by simulation.

## Article rewritten around A1 (2026-11-05)

`paper/dangerous/dangerous_configurations.tex` now uses A1 throughout (13 pages): A1 defined as the
list of 1 191 plus the closure over vertical periods ≤ 9; the incompleteness story with a new figure
of the 8 × 14 witness (`figures/witness.pdf`); discharging away from glue needs 3×7 strips (glue-free
strip LP 16/31, 88/171, 0.508251, 0.506494, 1/2, 1/2 for k = 3 … 8); the full strip LP (3×5 =
0.509158, ≥ 45/89 on 3×7, 3×8) and the anatomy of its fake solution; families relative to A1
(table, crystals, κ chart, G_max), vertical periods (new section; κ relative to A1 = 1/24, 1/40,
1/42, 1/32 for p = 4 … 7); tori (bounds proved for the list, valid for A1 a fortiori); Lean (families;
vertical periods 4, 5). Dropped as resting on the old list: the lineage ground-state paragraph,
the 3×4 line-defect section (one sentence left), the junction figure. Recomputed relative to A1
(`EXTRA_ALLOWED=logs/p2_allowed_A1_extra.npy`, now read by `p2_family_core.tables()`):
`logs/p2_kappa_family_cert_A1_full*.log`, `logs/p2_glue_capacity_A1.log` (G_max 12 … 138; every
minimizer has exactly d single-edge slips with ≤ 4 glue windows on them), `logs/p2_glue_tradeoff_A1.log`
(3×3 relaxation: 16/31 for φ ≤ 0.29, 0.4888 at φ = 1), `logs/p2_vperiod_A1.log`. Corrections found on
the way: the 41-cell torus orbit has 24 glue windows relative to A1 (not 38: the (5,2) minimizer
relative to A1 is another 41-cell orbit); the witness has 128 of 224 windows outside the list.
Figures: `extract_data.py` (`A1=1`), `make_charts.py`, `make_diagrams.py`, stacks re-rendered.

## Lean for vertical periods (2026-11-05)

User: "develop the proposed Lean for vertical periods 6–9". Pipeline: `search/vper_cert.py P OUTDIR R
FILES` (window = three columns of the cylinder × p rows × 2 generations, column-major, life +
lifeBack constraints modulo (0, p); transfers: horizontal = minus the Bellman–Ford potential of the
column graph, vertical = Σ (p−1−j)·middle cell, time = −p·centre; den = 2p, c = p; checked exactly
in Python through the emitted trees; penalty steps merged per row and generation),
`search/vper_lean.py P FILES` (theorem module `GolDensity/VPeriod<P>.lean`:
`period2_density_le_half_of_vperiod<P> : DensBound2 (0, P) (1/2)` and the transposed one),
`search/vper_lean_build.sh` (prefix modules a few at a time).
- **p = 4: verified** (standard axioms; 8 modules, ~15 CPU-min; redundant with Cylinder.lean but
  validates the pipeline).
- **p = 5: verified** (`period2_density_le_half_of_vperiod5`, `…hperiod5`; standard axioms; in
  `GolDensity.lean`, full `lake build` passes). New: (0, 5) for period 2 was not covered (|s|² = 25).
  2.8·10⁶ branch-and-bound nodes, 1.4 MB data; the prefix lemmas must be small because kernel memory
  grows with the nodes of one lemma (R = 8: 36 GB and climbing; R = 11, 2 048 lemmas, at most
  14 569 nodes each: ~5 GB per module), 32 modules, ~7 CPU-h on 4 parallel builds.
- **p = 6: not feasible on this machine with this encoding** (proved instead by bitsliced checks,
  see "Lean at scale" above). The certificate checks exactly in Python (1.17·10⁷
  patterns, 4.9 MB data, 3.7·10⁷ branch-and-bound nodes in column-major order, 2.6× fewer than
  row-major), but one prefix lemma of 4 096 grew to a **53 GB** footprint in the kernel (memory is
  not released within a declaration; the kernel annotates the 2·10⁵-leaf transfer tree and keeps
  every intermediate term), and at the measured ~190 nodes/s the whole check is ≥ 50 CPU-h.
- **p = 7, 8, 9: out of reach with this encoding** (nodes ×17 per period: ~8·10⁸, 10¹⁰, 2·10¹¹).
- What would make p = 6, 7 feasible: a specialized cylinder checker (pre-annotated trees checked
  once, words enumerated row by row from the 2^18 admissibility table, compact potentials) and
  symmetry reduction (rotations × phase × flip, ×4p) with its own soundness theorem; adaptive
  prefix splitting for the unbalanced first column. Days of Lean work for p ≤ 7; p ≥ 8 would
  still be out of reach. Vertical periods 6–9 remain exact computational results
  (`vper_tight.c`, `vper_sym.c`, two implementations that agree).

## TODO: unverified claims (2026-11-04)

Claims in `paper/dangerous/dangerous_configurations.tex` or below that still need a check:
- [x] **Closure: FALSE. The 1 191-window allowed set is incomplete (2026-11-04).** A period-2
  oscillator of density exactly 1/2 on an 8 × 14 torus (112 cells) contains 64 "glue" windows
  of 9 classes: 0x00ed9, 0x00ede, 0x017b2, 0x03d38 ((5,2), (5,4), (7,3)), 0x01bb9 (also (5,1),
  (9,1)), 0x057a8 ((5,3), (5,4)), 0x05aed ((5,4)), 0x09f69, 0x0dfe9 (no crystal). Found by
  `p2_vperiod.py` (vertical period 8, the 130 crystal + 3×5-support classes: κ = 0) and
  checked by direct simulation in `p2_vperiod_witness.py` (Life(X) = Y, Life(Y) = X,
  112/224 live; `logs/vperiod_witness_8.json`). It is invariant under (7,4): **κ*(7,4) = 0**
  for the present definition of glue, the first family past |a| + |b| = 10. The tori searched
  for the allowed set had ≤ 32 cells and the closure test 33–52, so it could not be seen.
  Consequences: (i) "glue = windows that occur in no density-1/2 oscillator" is false for these
  classes, and the record sequence 1/50, 1/56, 1/58, 1/68 was partly a sequence of crystals
  whose "glue" includes such windows (the (5,4) vocabulary contains 7 of the 9); (ii) with the
  9 classes added to the allowed set, the allowed-only window LP is **not** 1/2: 3×3 20/39,
  3×4 0.506198, 3×5 0.503759, 3×6 (thin) 1/2; so the article's "without glue, value exactly
  1/2 on 3×3, 3×4, 3×5" holds only for the incomplete set; (iii) the Lean theorems remain
  true as stated (they are about the explicit 1 191-code set) but no longer mean "glue that
  occurs in no density-1/2 oscillator". Vertical periods ≤ 6 with all glue: no glue at density
  1/2 (κ = 10, 10, 10, 1/24, 1/44, 1/42, 1/32 for p = 1 … 7).
  **Exact closure for vertical period ≤ 8** (`vper_tight.c`: Bellman–Ford with integer
  potentials over the cyclic 3 × p words, regenerated each pass; the density-1/2 cycles are the
  cycles of the tight subgraph; reproduces the old cylinder counts 90/100, 616/776, 120/146 for
  p = 4, 5, 6 of `p2_glue_36.log`): p = 7 (1.8·10⁸ words, 20 s): no glue on density-1/2
  cycles; **p = 8 (2.7·10⁹ words, 6 min): density ≤ 1/2 for every period-2 oscillator with
  vertical period 8, and 31 glue classes on density-1/2 cycles** (`logs/vper_tight_8.log`,
  `logs/vper_closure_8_classes.json`): the 9 of the witness and 22 more, among them **the three
  core motifs** 0x056e8, 0x05eec, 0x0ad13 and classes of the (2,1), (3,2), (4,1), (5,1),
  (9,1), (4,3), (7,2) crystals. With these 31 classes allowed, the allowed-only thin LP is
  **16/31 at 3×3 and 88/171 at 3×4, the full values**, 0.508251 at 3×5 (full 0.509158),
  0.506494 at 3×6 (`logs/p2_motif_thin_A1.log`). **So the fake solutions of the small windows
  are made entirely of windows that do occur in density-1/2 oscillators** (vertical period 8):
  the premise of the dangerous-configurations strategy ("the excess is glue, and real
  configurations pay for glue") fails, and with it the reading of findings 7–10 above (the
  "orphan" core motifs are orphans only without the other 28 classes). What survives: the
  thin-LP values and anatomy (they do not depend on the glue definition), the exact
  vertical-period results (density ≤ 1/2 for vertical period ≤ 8), and the Lean theorems (about
  the explicit 1 191-code set). Vertical period 9 needs 2^36 potentials (128 GB as int16): not
  feasible as is; the closure may keep growing with the period.
- [x] *(7,2) mirror image.* Checked (`logs/p2_crystals_r9.json`): the second component is the
  mirror image of the first and also the crystal with its phases exchanged. The check also found
  that the article's "equality never on a mixture" was false for (5,2) and (4,3); corrected.
- [x] *|a| + |b| = 10*: (9,1) 1/68, (7,3) 1/56 (`logs/p2_family_core_r10.log`). Article
  (Table 1, figures, text) being updated.
- [x] *(5,1) Lean*: built (16 branch-and-bound modules one at a time, 6 CPU-h, up to 39 GB each);
  `glueBound2_families` depends on propext, Classical.choice, Quot.sound; imported in
  `GolDensity.lean`, listed in `scripts/print_axioms.lean` and the README.

## Bold directions: what the glue crystals are (2026-11-04)

User request: instead of more enumeration, look for representations of the glue crystals that
could support a theory (automata, group theory, representation theory, knot theory, ...).
Scripts: `p2_crystal_structure.py` (lattice, symmetry group, Fourier), `p2_crystal_dump.py`
(every equality component as words, mixture test; `logs/p2_crystals_r9.json`),
`p2_glue_capacity.py` (slips, glue capacity; `logs/p2_glue_capacity.log`).

**Findings.**
1. *Rotors are neutral.* With D dead cells and S stators (live in both phases),
   density − 1/2 = (S − D)/(2N) exactly: the period-2 conjecture is freq(S) ≤ freq(D), and a
   crystal's deficit is D − S. The crystals come in two kinds: rotor-dominated, close to
   complementary ((3,1): 16 rotors of 25 cells; (2,1), (5,2), (6,1)), and still-life domains cut
   by walls of rotor cells ((7,1), (5,4), (8,1)).
2. *Group theory.* The torus of a crystal is Z²/Λ ≅ Z_P, and a space-time symmetry (g, τ, ε)
   acts as k ↦ mk + s with a time shift ε, so the symmetry group is a subgroup of
   Aff(Z_P) × Z_2. All 13 crystals have only the translations and the point reflection (in
   (7,2) only combined with a time shift); 9 of 13 have a glide, F(x) = x translated by an
   element of order 2 of Z²/Λ: the cheapest glue is usually self-similar in time. The groups are
   too small to single out a class; a glide at most halves a search.
3. *Representation theory.* The Fourier spectra on Z_P (wavevector ξ(b, −a)/P) have no common
   dominant wavevector, and the motifs change from family to family, so the crystals are not
   rational approximants of one modulated phase (a commensurate–incommensurate picture with
   one incommensurate glue phase is not supported).
4. *Integrality: slips and glue capacity (main finding).* With an integer potential h0 of the
   density bound, a cycle missing d cell-phases pays on at most d edges. Every minimizer has
   exactly d unit slips and carries all but ≤ 8 of its glue windows on the tight runs between
   them. Tight cycles carry no glue, so the glue on a tight path is at most some G_max, and
   **κ* ≥ 1/(G_max + 2)**, certified by q h0 − p c, where c is the most glue a tight path brings
   into the state (a counter between 0 and G_max). G_max = 12, 48, 32, 56, 78, 88, 66, 70, 86,
   96, 114, 70, 130 in the order of Table 1 (1/κ* = 14 … 58). Readings: glue is locally free
   (it sits on locally perfect stretches) and costs only through closure, a whole cell-phase per
   slip; the window LP fails because it is the fractional relaxation, which spreads one slip
   over many windows; and inside a family the automaton certificate is concrete, a counter of
   glue since the last slip. κ > 0 for all families at once would follow from a uniform bound
   on the glue of locally perfect stretches. G_max grows with the family, so the bound alone
   does not give it.
5. *Mixtures.* In (5,2) and (4,3) a crystal domain sits inside a density-1/2 history at zero
   junction cost (correction in the family log entry and in the article).
6. *Knot theory.* Period-2 histories have no motion, so there are no worldline braids; the only
   topological feature seen is the glide, which makes the space-time lattice a twisted 3-torus
   rather than (spatial torus) × (time circle). Set aside.

7. *Lineages and motif-restricted LPs (r = 10).* (9,1) shares 11 of its 16 glue classes with
   (5,1) and brings 1 new; (7,3) is the 41-cell orbit, all (5,2) motifs; the vocabulary goes
   123 → 124 → 124. So crystals come in lineages, and a longer arrangement of the same motifs
   lowers κ* ((5,1) 1/42 → (9,1) 1/68): a fixed point in motifs is not one in κ.
   `p2_motif_lp.py FAMILIES` restricts the 3×3 LP to the allowed windows plus the glue of those
   families' minimizers (`logs/p2_motif_lp.log`). Local certificates exist for some lineages:
   κ_LP = κ* exactly for (3,1) 1/50, (4,3) 1/42, (6,1) 1/26; (5,1) 1/44, (8,1) 1/74, (9,1)
   1/72, (5,1)+(9,1) 1/84 (so that lineage can never go below 1/84, periodic or not). κ_LP = 0
   for (2,1), (3,2), (4,1), (5,2), (7,1), (5,3), (5,4), (7,3); the (7,2) motifs alone give the
   fake 16/31, as do all 124 classes together. The dangerous configurations narrow to the
   motifs whose cost is not local plus cross-lineage combinations. Next: 3×4 restricted LPs for
   the κ_LP = 0 lineages (`ROWS=4`, `logs/p2_motif_lp34.log`, running), and the smallest motif
   sets whose union gives value > 1/2 (the cross-lineage interactions).

8. *3×4 motif LPs and the core dangerous motifs.* At 3×4 (`ROWS=4`, `logs/p2_motif_lp34.log`)
   the restricted LP proves the family value exactly for (2,1) 1/14, (3,2) 1/26, (4,1) 1/48,
   (7,1) 1/38, and 1/108 for the (5,2)/(7,3) lineage (κ* 1/56): **the record lineage cannot
   make glue free**. (5,3) and (5,4) still give 0; the (7,2) motifs give a fake 19/37, and so
   does the union of all 124 classes. Without the (7,2) classes the union has value 1/2 (κ_LP 0
   because of (5,3), (5,4); `logs/p2_motif_lp34_union.log`). `p2_motif_core.py` (drop classes
   while the value stays > 1/2): **three glue classes, 0x056e8, 0x05eec, 0x0ad13 (all in the
   (7,2) crystal, two also in (4,3)), with the allowed windows alone reach the full 3×3 optimum
   16/31**, and 19/37 at 3×4 (`logs/p2_motif_core_33.log`, `_34.log`). So the whole 3×3 excess
   is made of three motifs of a real crystal. `p2_motif_thin.py`: with few motifs the 3 × k
   patterns are words of rows whose consecutive triples are allowed or in M (on 3 columns this
   is exactly admissibility), so k can go far beyond the full LP; for the three core motifs the
   value is 16/31, 19/37, 0.508065, 0.506494 for k = 3 … 6 (the full 3×6 LP: 0.506704, so the
   three motifs carry nearly all of it) and **exactly 1/2 at k = 7** (287 412 patterns;
   `logs/p2_motif_thin_core3.log`; κ_LP at 3×7 running). And the 88 crystal classes outside
   the (7,2), (5,3), (5,4) crystals have, together, a 3×4 certificate with **κ_LP = 1/74**:
   glue made only of those motifs costs at least φ/74 in every configuration.

9. *Every crystal is the ground state of its own motifs (thin motif LPs).* `p2_motif_thin.py`
   (κ now from one LP: max μ with val + μ φ + A h ≤ 1/2) on 3 × k strips restricted to the
   allowed windows plus one lineage's glue classes (`logs/p2_motif_thin_*.log`) gives
   **κ_LP = κ* exactly** for every lineage, at a small window: 3×3 (3,1), (4,3), (6,1);
   3×4 (2,1), (3,2), (4,1), (7,1), (5,1) 1/42 and **(5,1)+(9,1) 1/68**; 3×5 **(5,2)+(7,3)
   1/56**, (8,1) 1/58; 3×6 (5,3) 1/42, (5,4) 1/38 (both 0 up to 3×5). So among *all*
   configurations, periodic or not, whose glue windows come from one crystal's vocabulary, that
   crystal is the cheapest, and a window of ≤ 3×6 cells proves it. Consequences: (i) each
   lineage has a floor equal to its present record: a longer arrangement of the (5,1)/(9,1)
   motifs can never go below 1/68, nor one of the (5,2)/(7,3) motifs below 1/56; the record can
   only fall through new motifs; (ii) the per-family fixed point asked about in the
   re-evaluation exists one level up, per vocabulary rather than per family. The three core
   (7,2) motifs at 3×7 hit the cap κ_LP = 10 (they cannot carry glue alone). The (7,2)
   vocabulary at 3×7 and 3×8, and the union of all 124 classes at 3×7, have value exactly 1/2
   but κ_LP = 0 (the (7,2) vocabulary; κ at 3×8 running): the one crystal not yet certified.

10. *The fake solutions are made of orphan motifs.* `p2_thin_support.py K` solves the full
   (unrestricted) 3 × K thin LP and lists the glue classes carrying mass in its optimal
   pseudo-measure (interior point: relative interior of the optimal face). At 3×4 (679 842
   words, value 88/171): **exactly 8 classes**, the three core motifs (75% of the glue mass),
   0x0dfe9, 0x08df6, 0x0cfe1, 0x03636 (in no crystal) and 0x0d929 (crystal); every other class
   has mass ~10⁻¹⁷. Restricted to these 8 the thin LP gives 88/171, 0.508065, 0.506494 and
   **1/2 at 3×7, where the largest glue frequency is exactly 0** (simplex, `p2_thin_maxphi.py`; also
   for the three core motifs alone, 0.104 at 3×6): the relaxation's optimum is built from
   patterns consistent on 4 rows that cannot occur at all, without other glue, on 7. In
   symbolic-dynamics terms the excess comes from locally admissible patterns outside the
   language of the shift. `p2_thin_enter.py` (add one class X to a base set, all 2 973 X):
   no single class raises the value of the 8-class set at 3×5 or 3×6.
   **But the 3×7 thin LP is not 1/2.** With the symmetry reduction of `p2_thin_support.py`
   (one row per orbit of mirror × phase swap × up-down flip, potentials odd or even
   accordingly; ×8 fewer rows, 3×4 in 6 s) the full 3×5 LP is exact: **0.509158** (GPU
   bound 0.509263), 1 277 797 orbit rows, 634 s. Its optimum uses **15 classes**: the core
   three (44% of the glue mass), five of the (5,2)/(5,4)/(7,3) vocabulary and 0x01bb9 (also
   (5,1), (9,1)), 0x28fcf ((7,1)), and six in no crystal (0x026b0, 0x09f69, 0x08dd3, 0x0cfe9,
   0x0527c, 0x0dfe9). So motifs enter in combination where single ones do not. Restricted to
   these 15: 0.509158, 0.506623 (3×6; GPU full ≤ 0.506704) and **0.505618 at 3×7**, a lower
   bound for the full 3×7 LP: **the 3×7 thin window cannot prove the period-2 bound** (excess
   ×0.85 from 3×6). The support moves with the window (the four non-core classes at 3×4 are
   gone at 3×5) and the 3×3 motifs that die are replaced by combinations of crystal and
   non-crystal motifs that do not. `p2_thin_core.py` (drop classes while the value stays
   > 1/2): **the irreducible dangerous set at 3×7 has 8 classes**, the core three, 0x28fcf
   ((7,1)) and four in no crystal (0x026b0, 0x0527c, 0x08dd3, 0x0cfe9): value 0.501650, and
   exactly 1/2 without any one of them. So the core motifs survive at 3×7 only with companions
   from another lineage and from no lineage. A motif set whose restricted thin LP stayed > 1/2
   for every k would contain a period-2 configuration of density > 1/2 (`prop:thin` applied to
   the restricted rule): the 8-class set at 3×8, 3×9 is a counterexample search in a tiny
   subshift (running). Also running: the exact full 3×6 LP (symmetric, ~1.9·10⁷ rows).
   **The 15-class value plateaus: 45/89 = 0.505618 at both 3×7 and 3×8.** Anatomy of the fake
   solution (`p2_thin_vertex.py`: interior point + crossover gives a vertex; `p2_thin_seams.py`):
   354 words of mass 1/356, a circulation that splits into 24 vertically periodic 3-column
   strips (16 of period 8, then 22, 22, 22, 22, 28, 28, 42, 42). 16 pairs fit side by side
   exactly (right two columns of one = left two of the next, as periodic sequences), forming
   two genuine patches 10 columns wide: a **dense stripe** of vertical period 8, mirror
   symmetric, phase 1 = phase 0 shifted by 4 rows (a time glide again), density **17/32** on
   its 8 inner columns, all of it glue. Its two edges are sewn to the sparse strips of
   periods 22, 28, 42 by **fake seams**: the weighted left and right 2-column windows agree up
   to 8 rows and first differ at 9, so this measure is feasible exactly for k ≤ 8. So the
   relaxation's dangerous configuration at this scale is a dense real stripe with a boundary
   that only short windows cannot tell from a real one (periodic sequences of different
   periods agree on short windows, as in Fine–Wilf). A real configuration must close the stripe
   at a cost; a family with vertical period 8 ((0,8), not among the computed families) would
   test whether it can do so cheaply. 3×9 for the 15 classes running.
   The (7,2) vocabulary still has κ_LP = 0 at 3×8 (value 1/2): it is the one lineage not
   certified, and since every family with |a| + |b| ≤ 10 has κ* > 0, a zero-cost use of its
   glue would have to be non-periodic or in a longer family (or the allowed set incomplete:
   see the closure TODO).
   Column generation over the full 3×7 LP (`p2_thin_colgen.py`, `thin_price.c`) does not
   work as is: words outside the restricted set almost all contain a key the restricted LP
   never saw (675 950 of 679 842 at 3×4), and their reduced cost is undefined (h = 0 there gives
   violations of size |h|; pricing only closed words finds nothing although the value is
   short of 88/171). Pricing would need new cycles of keys, i.e. a potential over the whole
   key graph.

**Program.**
- A. *2-D slips.* Extend the exact glue-free 3×3 certificate to glue windows by the λ = 1/4
  trade-off LP, and map the slack of every window of each crystal: is the positive slack
  concentrated at a few points per period, and how much glue debt lies between them? This is
  the 2-D version of finding 4, and decides whether a certificate that moves debt from glue to
  slips is plausible.
  **Result** (`p2_slack_map.py`, `logs/p2_slack_map.log`, `.json`): the 3×3 trade-off certificate
  has λ = 1/2 in cell-phase units (φ/4 in density). On every crystal the slack of the windows
  (x, F x) sums to the deficit, as it must; the allowed windows are all tight (any window of a
  density-1/2 orbit is tight in every valid certificate), so **the whole deficit sits on the glue
  windows**. They split into gainers (slack down to −0.45, 24–82 per period, the local gain the
  relaxation exploits) and payers (positive slack); gainers and payers nearly cancel, leaving the
  deficit (for (8,1): −13.1 + 17.1 = 2 per phase order). The balance is not local: summed over
  (2R + 1)² blocks, the slack still drops to −0.1 … −4.8 for R ≤ 3 in most crystals, and
  for (5,1), (5,3), (7,2) at R = 4. So in real crystals every gaining glue window is paid for
  by other glue windows, but 5–10 cells away; the fake LP solutions are gainers without payers.
  The dangerous list could be refined to the gainers, with the payers as the compensation, but
  the radius is again not small.
- B. *2-D capacity.* The most glue in a region where every window is tight (SAT on boxes or
  tori). Bounded: candidate theorem κ ≥ 1/(G + 2). Unbounded: build the region and test whether
  it can close cheaply (κ → 0).
- C. *Glide-restricted searches.* Crystals with F(x) = σ_v x are single-configuration problems
  (half the variables), so tori with 100–200 cells come into SAT range; target: deficit-1 orbits
  with more than 58 glue windows per missing cell-phase.

## Re-evaluation (2026-11-04): can the enumerations finish the proof?

Question (user, before Lean for the families with |a| + |b| = 7, 8): is there a fixed point that
makes the glue enumeration comprehensive, or can ever larger patterns appear as the families grow?

**Answer: no fixed point; the enumerations cannot finish the proof on their own.**
- *Inside one family there is a fixed point.* A configuration invariant under (a, b) is a word,
  its period-2 histories are walks in a finite de Bruijn graph, and a 1-D problem always has an
  exact finite certificate (the heaviest-walk potential, a Bellman–Ford fixed point: 24 iterations
  for (3,1), 118 for (5,1)). That is why every family closes exactly. The graph grows like
  2^(4r), r = |a| + |b|, and nothing acts across families.
- *Across families κ is an infimum over infinitely many graphs*, each of which can have a new
  cheapest cycle (glue crystal). It has happened: φ/50 held on every torus up to 40 cells and
  failed at 41 ((5,2), 1/56); the glue of the 20/39 vertex first appears on 40-cell tori. Values by
  r = 3 … 7: 1/14 | 1/50 | 1/26, 1/48 | 1/42 | 1/56, 1/42, 1/26: no trend, no bound. The glue
  *patterns* are a fixed finite list (43 728); what grows is the arrangement that places them most
  cheaply.
- *Families and tori cover only periodic configurations.* In 2-D the densest configurations of a
  local rule can all be aperiodic (an aperiodic tile set counted as density 1, next to the all-0
  configuration), so even all families at once would need a theorem that periodic oscillators
  approximate the others; none is known for Life.
- *The allowed set is finite and its closure stopped (1 191 windows)*, but "nothing new in anything
  searched" is not completeness: a window that occurs only in larger density-1/2 orbits gives
  κ = 0 there, and completeness is a statement about all configurations.
- *Locality.* Compensation checked within a fixed radius is a window LP (constraint in "Period 2:
  new ideas" below), and the LP stays above 1/2 on every solved window (excess ×0.93 per cell). If
  it does on every window, no local proof of any size exists: a proof must carry information an
  unbounded distance. The family certificates do, but only along the cylinder and with a window
  that grows with r (D = r), which is also why r = 7, 8 are expensive in Lean.
- *Weak evidence for a uniform κ.* On a torus of N cells with glue the deficit is a whole number of
  cells (given completeness), so κ ≥ 1/(2N) there; the danger is deficit 1 with glue proportional
  to N. Worst ratios found: 50 glue windows per missing cell (N = 25, the maximum 2N), 56 (N = 41),
  nothing worse for N ≤ 50. κ → 0 would not disprove the conjecture, only this form of the strategy.
- *All of this is period 2*; the conjecture covers every period (3 proved; 5, 7 not certifiable
  on 3×3).

**What could finish it** (new ideas, not more enumeration):
1. *A finite but non-local certificate*: transfers computed by a finite automaton reading along a
   line. The class contains the window certificates (no memory) and the family potentials, and
   can move charge an unbounded distance (along a wall). If the true transfer is regular there is
   a fixed point (the automaton's states stop growing). The ×0.93 decay is consistent with this
   but does not distinguish it from a transfer that needs infinitely many states. A basic pilot
   exists: `strip_lp.py` (3-column strips, vertical direction exact, automata on two-column rows:
   last-m-rows features, last-seen features) recovered little over the plain window (log entry
   "Thin windows" below). A useful test would need an automaton learned from the optimal thin
   pseudo-measures, not a hand-picked feature.
2. *A structural (Peierls-type) theorem*: every glue cluster is bounded, or a line defect whose
   cost per length is the family value of its direction, and junctions cost ≥ 0; then κ is a
   minimum over directions, plus a lemma bounding steep directions by shallow ones (human
   mathematics; the families supply the numbers). The naive lemma "κ*(a, b) ≥ the smallest κ* of
   the shorter families" is false: κ*(5,2) = 1/56 < 1/50, κ*(8,1) = 1/58 < 1/56.

**Decision.** Lean for r = 7, 8 is deferred: it would certify κ values already exact in Python,
and each family proof adds only its own period vector (r ≤ 6 was already covered by
`oscillator_density_le_half_of_short_period17` and `period2_density_le_half_of_period_sq26`).
Next: (i) exact κ* for r = 8, 9 with a builder that keeps only the states on bi-infinite walks
((5,2): 41 604 of 2^28 states), to test whether κ keeps falling; (ii) the automaton-transfer pilot.

**Update (r = 10):** (9,1) 1/68, (7,3) 1/56. The record now goes 1/50, 1/56, 1/58, **1/68**
(r = 4, 7, 9, 10); the (9,1) minimizer has period 126 (glide, one missing cell-phase per 63
cells, 136 glue windows). The fall is not slowing down.

**Result of (i) (same day; log entry "Families up to |a| + |b| = 9").** κ keeps falling, slowly.
Exact κ*: r = 8: (7,1) 1/38, (5,3) 1/42; r = 9: **(8,1) 1/58**, (7,2) 1/40, (5,4) 1/38. The
record goes 1/50 (r = 4), 1/56 (r = 7), 1/58 (r = 9); each record holder is one cell short per
25, 29 and 57 cells, with 50, 56 and 58 glue windows ((5,2) and (8,1): phase 1 is phase 0
translated by half the period, as in 9 of the 13 minimizers; the deficit is 1 per half). The minimizers' glue windows do not reach a fixed point either: 123
classes up to symmetry after r = 9, and each new family brings 2–12 new ones. So the "weak
evidence for a uniform κ" above is weaker: the cheapest glue is not a bounded motif, and whether
the record tends to 0 or to about 1/60 cannot be read off. The 3×3 relaxation's own bound for
pure glue (density ≤ 0.4906 when every window is glue, i.e. κ ≥ 1/106 at φ = 1) is the only
rigorous floor, and it does not cover partial glue.

## Re-evaluation (2026-10-31): where the method stands

**Done.** M0–M3 and M5 of OBJECTIVES.md; M4 (the full conjecture) is open. Every direction on
the list below with a feasible Lean target has been carried out except incremental extensions
(longer period vectors, k = 3 space-time vectors, a slightly better all-period constant).

**The kernel frontier.** The largest certificates checked so far have ≈ 10⁷ admissible patterns
(period 3: 8.5·10⁶ patterns, 21 CPU-h; its activity version 25 CPU-h; ≈ 13 GB per process).
Kernel evaluation costs about 7–9 ms per admissible pattern (0.51123: 6.8 ms; period 3: 8.9
ms), so ≈ 10⁸ patterns (≈ 200 CPU-h) is the practical ceiling on this machine.

**Period 2 is beyond that frontier.** For each fixed period p, the period-p LP values converge to
the true maximal density of period-p oscillators (no aperiodic gap; paper, remark after
`thm:limit`). So the period-2 case is provable by a certificate exactly when some finite window
attains 1/2. On every window we can solve, it does not: 16/31 (3×3, 9 cells per layer), 88/171
(4×3), 0.5104 (4×4), 0.5074 (5×4, 1.7·10⁸ patterns), excess ×0.93 per cell. Geometric decay
never reaches 1/2 exactly, and even an excess below 10⁻³ would need about 48 cells per layer
(7×7, far beyond any enumeration) at this rate; the tight
structures of the optimal certificates grow with the window (walls 5 → 6 cells thick, largest
tileable box 8×8 → 9×9). Odd periods 5, 7 imitate period 2 on 3×3 blocks (0.5068, 0.5128), and a
period-5 certificate on 4×3 blocks would have ≈ 10¹² patterns. Fourier (Delsarte) constraints add
nothing at feasible sizes, and the degeneracy of the density-1/2 still lifes makes them slack at
the optimum in any case.

**Consequence.** A proof of the conjecture, or even of the period-2 case, needs either a
non-local argument (a new idea, for example a Hales-style split of the stator from the rotor in
which the rotor is handled globally) or a checker whose cost does not grow with the number of
patterns (structured tables verified by variable elimination, E4; cost exponential in the
treewidth, ≈ 4m bits for m-row windows, so also limited to m ≤ 4 in the kernel). Neither is in
reach of incremental work.

**Remaining options, by cost.**
| Option | Gain | Cost |
|---|---|---|
| Period-3 activity constant 1/400 → ≈ 1/25 | stronger constant for a niche theorem | new exact solve + ≈ 25 CPU-h kernel |
| Period-2-only bound 0.5104 (4×4 pair window) | period 2 only, −0.0008 | ≈ 1.0·10⁷ patterns, ≈ 30 CPU-h (superseded: 0.50825 verified with a thin window) |
| All-period bound ≈ 0.5108 (lower 5×4, upper 3×3, 29 cells) | headline −0.0004 | ≈ 8·10⁶ patterns, LP + ≈ 20 CPU-h |
| Period vectors of length ≤ 5 ((4,1), (3,3), (4,2), (5,0), (4,3)) | family | windows of 26–36 cells, up to ≈ 100 CPU-h each |
| k = 3 space-time vectors | family | 27-cell windows, ≈ 21 CPU-h each, 9 classes up to symmetry |
| Period 5 on 4×3 blocks (LP only) | tests whether odd periods escape period 2 at the next scale | new 4096-state log-space solver, many GPU-hours; no Lean proof possible |
| Clean-checkout build test | acceptance criterion | ≈ 19 h wall (`LEAN_NUM_THREADS=3 lake build`) |

## Period 2: new ideas (2026-10-31, night; repository tagged v0.1.0 before this work)

**What makes period 2 different (facts).**
* Reformulation: for period 2, density ≤ 1/2 ⟺ |S| ≤ |D| (S = live in both phases, D = dead in
  both); the rotor drops out.
* The extremal set is *fat*. The double stripes (rows 1100, period 4) are a period-2 oscillator
  whose next generation is its complement; every configuration with F(A) = ¬A has density exactly
  1/2 (live cells have 5 live and 3 dead neighbours, dead cells 3 live: count live–dead pairs).
  The 576 density-1/2 period-2 cycles on tori ≤ 32 cells have rotor fractions 0, 1/7, 1/5, 7/25,
  1/3, 3/8, 2/5, 3/7, 1/2, 1. A period-2 certificate of value 1/2 must be tight on all of them;
  the period-3 certificate is tight only on still-life pieces.
* **Verified:** `period2_no_activity_bound` (`GolDensity/Period2Sharp.lean`, standard axioms): no
  bound density + κ·activity ≤ 1/2 with κ > 0 holds for period 2. Contrast with
  `oscillator_density_add_activity_period3`.
* Thin infinite windows are exact: windows 3 columns wide and infinitely tall, with equal
  left/right two-column processes, glue (Markov in the horizontal direction) to genuine invariant
  measures, so that relaxation has value c*₂. The finite-window excess comes from column processes
  that agree on short stretches only.

**Idea tested and refuted: split the rotor for Elkies' degree theorem.** If R = X₁ ⊔ X₂ with
max degree(S ∪ Xᵢ) ≤ 3, then `elkies_density` twice gives density ≤ 1/2. Any local rule for the
split would be a period-2 certificate on a (3+2ρ)² window (so not for ρ ≤ 1); a global split was
tested by SAT (`search/p2_split.py`): five of the nine types of density-1/2 period-2 cycles split
(double stripes → two families of single stripes), four do not, also on doubled tori; for
⟨(14,0),(4,2)⟩ the largest X ⊆ R with deg(S ∪ X) ≤ 3 and the torus period has 0.881·|R|/2 cells.
Variants not yet tested: replace "max degree ≤ 3" by membership in the window class of a chosen
1/2-certificate (larger than degree 3; for density-1/2 oscillators both parts would have to be
tight everywhere).

**Ideas considered, not pursued (with reasons).**
* Reflection positivity / chessboard estimates: would reduce c* to reflection-periodic
  configurations, but Life's constraints span three columns, and reflecting through a column or a
  pair of columns does not preserve validity.
* Transfers computed by finite automata along a whole column (the dual of the exact thin-window
  relaxation): sound and cheap to check (max-mean cycle on a product graph), but the excess
  structures grow with the window (walls with longer horizontal periods), so a fixed automaton
  is unlikely to catch them. Untested; the natural next experiment if this line is reopened.
* Auxiliary witnesses whose existence is global (height functions from closed local 1-forms,
  matchings via Hall's theorem): the general shape of a non-local proof (local certificate on
  (oscillator, witness) windows); no candidate closed form or matching condition found.
* Structured tables on big windows (E4): 3×3-support transfers at any offsets or with large
  context stay at 16/31, so factorized tables do not help; large non-factorized tables are the
  enumeration problem again.

**Thin windows (2026-11-01).** lim_k c₂(3×k) = c*₂ (extend each pseudo-measure vertically to a
strip process, take a weak limit, glue strips by a Markov chain in x; paper `prop:thin`, now with
a complete proof, checked by an independent referee pass: the sketch lacked monotonicity and the
vertical invariance of the glued measure, both now proved. The same proof gives c_p(3×k) → c*_p for
every period p, but not c* (time unwrapped is a second unbounded direction). Limit points of the
optimal thin pseudo-measures are 3-column marginals of maximizing period-2 measures).
GPU values (`ext/p2big.py 3 k`): 3×3 16/31, 3×4 88/171, **3×5 ≤ 0.509263 (1.0·10⁷ patterns)**,
**3×6 ≤ 0.506704 (1.5·10⁸)**, versus 4×4 0.510391 (1.0·10⁷) and 5×4 0.5074 (1.7·10⁸): the best
period-2 values per pattern. The excess drops by ×0.72 from 3×5 to 3×6; whether it tends to 0
cannot be read off (GPU bounds are loose by up to ~4·10⁻⁴: 24-cell all-periods window GPU 0.512620
vs exact 0.512261). Coarse
outer rows (`ext/p2thin.py`, 3×5, horizontal transfer exact on rows 1–3): none 0.5163, rotor bits
0.5145, stator bits 0.5142, phase-0 bits 0.5124, "anything live" 0.5158; so the transfer needs the
exact distant rows, and automaton transfers with few states (`strip_lp.py`, validated: trivial
automaton 16/31, two-row memory 88/171) recover little. General (all-period) 3×5×2 window:
7.4·10⁷ patterns; the GPU run stalled (memory), value unknown.
Phases of different shapes (`ext/p2shape_gpu.py`, phase 0 on 3×h0, phase 1 on 3×h1): 6/3 0.508396
(5.5·10⁶ patterns), 6/4 0.508054 (1.0·10⁷), 7/3 0.506780 (4.4·10⁷), 7/4 0.506246, 7/5 0.506152
(1.6·10⁸), **8/3 0.505939 (3.5·10⁸, best period-2 value)**; with h1 = 3 fixed the excess factors are
0.81, 0.88 (such windows need not converge to c*₂). **All-period thin shapes** (`ext/st_shape_gpu.py`,
lower 3×h0 / upper 3×h1): 5/3 0.512620 (GPU; exact 0.512261 = 5×3/3×3 transposed), **6/3 ≤ 0.509147
(1.07·10⁷ patterns, 27 cells)**, **6/4 ≤ 0.507951 (3.7·10⁷)**, both below 4×4×2 (0.510392, 1.4·10⁸).
So 6/3 is a candidate for an all-periods Lean bound ≈ 0.5092 (vs 0.51123), about twice the
period-2 certificate (est. 8–10 CPU-h, data maybe ~10 MB: borderline). Not started.
**VERIFIED (2026-11-01):** `oscillator_density_period2_le` (`GolDensity/Period2Thin.lean`, standard
axioms): every period-2 oscillator has density ≤ 2033/4000 = 0.50825 (6/3 window, 27 cells,
5 477 408 patterns; `p2cert.py`: GPU, trust region, rounding to 10⁻⁶, slack-aware tree compression
547K → 235K leaves, data 5.6 MB; 64 modules, ≈ 4 CPU-h, ≈ 7 GB each). The first attempt (equal 3×5
blocks, uncompressed 36 MB data) was too large for Lean. Next candidate: 7/3 (0.5068), but its tables
have ≈ 3.4·10⁶ used entries (≈ 35 MB of data), so it needs smaller supports or better compression.

**Assessment.** The evidence (geometric decay of the LP excess, extremal structures that grow with
the window, a fat extremal set) is consistent with c*₂ = 1/2 and *no* finite certificate for period 2
(in lattice-gas language, no m-potential). A proof would then need a genuinely non-local argument;
none of the candidates above survives. Next cheapest probes: the certificate-class variant of the
rotor split; automaton transfers on 3-column strips.

## Characterizing the period-2 obstruction (2026-11-01, after v0.3.0)

User question: rather than push the thin-window certificates further, characterize the obstruction
for period 2; would graph theory help?

**Framing (graph theory that helps).**
* *Max-mean cycles and circulations.* By `prop:thin`, c*₂ is a max-mean problem on a graph Γ whose
  vertices are two-column strips (infinite height, both phases) and whose edges are admissible
  three-column strips; certificates are potentials (LP / Karp duality). For vertical period w
  (cylinders) Γ_w is finite, its maximal cycle mean is exactly 1/2 (w ≤ 7), and the density-1/2
  orbits of vertical period w are exactly the walks in the *critical graph* (max-plus algebra). The
  thin LP of height k is the same problem on a quotient that identifies strips with equal height-k
  statistics; its excess is a circulation on the quotient that does not lift. A finite certificate
  needs a potential that is local and additive in the height. Cylinder potentials always exist
  but may depend on the whole column: this is a failure of a *local* coboundary (Livšic) theorem in
  2D.
* *Cohomology of pattern graphs.* Tightness on genuine extremal orbits is a linear system. With
  one transfer it is a potential problem on a graph (consistent iff every cycle has zero charge);
  with two it is the same question on a 2-complex. An inconsistency would rigorously prove
  c(W) > 1/2 on windows far beyond LP reach.
* *Perfect colourings.* F(A) = ¬A means that (A, ¬A) is a perfect 2-colouring of the king graph
  with closed-neighbourhood matrix [[6,3],[3,6]], det 27 ≠ 0. So by Herva–Kari (Theory Comput.
  Syst. 2023, Cor. 22) every complementary oscillator is doubly periodic.

**Graph theory that does not help (much).** Spectral / Hoffman-type ratio bounds are weak: for sets
of maximal degree 3 in the king graph (still lifes, and the stator S) the bound is
(3+4)/(8+4) = 7/12. Delsarte / positive-definite cuts were already tested and add nothing. Hall /
matching (inject S into D) is equivalent to the statement; local certificates are exactly local
fractional transports, so it gives no new leverage.

**Experiments.**
* `search/p2_critical.py w`: critical graphs of the cylinder problem. w=4: 90 states, largest
  component growth rate 1.659; w=5: 616 states, 1.463; w=6: 120 states, 1.554. These are
  infinite extremal families with positive entropy.
* `search/p2_coboundary.py COLS ROWS` (with `CYL=2,3,4,5`): the tightness system for all 24 684
  density-1/2 cycles of period 1 or 2 on tori ≤ 32 cells plus the cylinder orbits is **consistent**
  on every pair window up to 5×5 and 3×8. Caveat: unknowns outnumber equations, so the test is weak.
  So the known extremal orbits do not conflict. (Rerun 2026-11-02 after a fix to
  `p2_critical.cyl_patterns`, which had dropped the transposed orientations of square windows:
  still consistent on 3×3, 4×4 and 5×5, `logs/p2_coboundary_*_cyl5.log`.)
* Extremal patterns are rare: 884 of 44 919 admissible 3×3 pair patterns occur in a known
  density-1/2 orbit.
* `search/p2_genuine_mass.py 3 3`: the optimal pseudo-measure of maximal support (16/31, 185
  patterns) splits as follows.
  - Genuine extremal patterns carry 82% of the mass: 19% still-life pieces at density exactly 1/2,
    0% complementary pieces, and 62% mixed rotor/stator pieces at density 0.569.
  - Glue carries 18%: mixed patterns of density 0.352 that occur in no known extremal orbit,
    including the cylinders of w = 6 (unchanged after the `cyl_patterns` fix: 956 genuine 3×3
    patterns with cylinders w ≤ 6, `logs/p2_genuine_mass_33_cyl6.log`).
  - The glue is near-genuine: of the 68 glue patterns, 16 are 1 flip from a genuine pattern (always
    an edge cell), 8 are 2 flips away and 44 are 3. It is rotor-rich: rotor fraction 0.44 against
    0.30 in the genuine part.
* `p2_genuine_mass.py 3 4` (88/171; 1 436 of 679 842 admissible patterns are genuine): genuine
  77%, of which static 14% at 0.542 (no longer exactly 1/2) and mixed 63% at 0.533; complementary
  0%; glue 23%, all mixed, at 0.450.
* **Reading:** the obstruction is not a conflict among extremal orbits. The relaxation
  over-represents the dense parts of genuine pieces, mostly mixed rotor/stator ones (on 3×4 also
  dense static ones), and replaces their sparse surroundings by slightly corrupted copies that
  always contain rotor cells. Complementary pieces never appear (and are rigid). A proof has to
  control how dense pieces sit next to rotor activity.

**Priorities (user, 2026-11-01, after v0.4.0).** First: understand and control the glue itself, toward
a "dangerous configurations" strategy (discharge away from a finite list of configurations, then
show that each listed configuration is compensated nearby). Kept on the roadmap, not now:
refining and proving stability theorems (glue-frequency version: density ≤ 1/2 + K·(fraction of
windows outside an explicit allowed list; 951 patterns on 3×3, 6 914 candidates on 3×5) and
two-parameter bounds 1/2 + a·φ_osc + b·φ_glue).

*Constraint on the strategy.* If the compensation step is checked within a fixed radius R, it is a
discharging rule on a window enlarged by R, and by LP duality it is no stronger than the LP on that
window, whose values seem never to reach 1/2. So controlling the glue must use information the
window LPs do not have:
  (a) extendability: whether a glue pattern occurs in any period-2 history on a box much larger
      than LP windows (SAT). Patterns that do not extend can be removed from the LP for free, a
      valid strengthening (a cheap approximation of an LP on the large box);
  (b) propagation: whether a glue pattern forces a defect that continues indefinitely (cost
      growing with the box), which a non-local argument (charge transported along the defect)
      could exploit, or a localized defect of finite cost (then the problem is how glue
      occurrences cluster).
Experiments, in order:
  G1. Seams: do glue windows split into genuine pieces stacked vertically (an interface between
      genuine slabs)? Cheap, uses the saved primals.
  G2. Extendability: for the patterns of the 3×3 (and 3×4) optimal pseudo-measures, the largest
      box to which they extend; re-solve the LP with non-extendable patterns removed and iterate.
  G3. Cost: the largest density with a glue pattern fixed at the centre of a growing box, minus
      the largest density with it free: bounded (localized defect) or growing (propagating)?

**Status of the glue line (2026-11-04; details in the G entries of the log below).**
1. *Discharging side, done on windows.* Without glue the LP value is exactly 1/2 (3×3, 3×4, 3×5,
   exact certificates). With glue the relaxation gives density ≤ 1/2 + λ*·φ_glue, λ* = 1/4 (3×3),
   3/40 (3×4). Lean has the oscillator-window analogues (+10φ on 3×3, +19φ on 4×3), not yet the
   glue version.
2. *Compensation side, evidence only (Lean for small families).* Real configurations pay for
   glue: exactly in the eight translation families with |a| + |b| ≤ 7 (density ≤ 1/2 − κφ,
   κ = 1/56 … 1/14, and density-1/2 histories have no glue; a Lean theorem for |a| + |b| ≤ 6); on tori a glue window costs 1–2 cells (G3); the glue of the 20/39 fake vertex costs
   ≥ 1 cell per occurrence without clustering (N ≤ 52, deficit ≤ 6); the glue of the 3×4 fake
   solutions costs ≥ 1/8 cell per window and lines oscillating domain walls in the stripe still
   life (1/4 cell per window along a wall); on cylinders of width ≤ 6 the costs are exact
   (3×4 fake glue: κ* = 1/8; 3×3 glue: κ* ≥ 1/50 once the allowed set is closed under the κ*
   minimizers, whose cheapest glue is in periodic glue crystals one cell short per period). Walls
   between ground states cost O(1), not per length, so glue windows are the right currency. On
   every torus with at most 40 cells every period-2 orbit has density ≤ 1/2 − φ_glue/50, with
   equality only for the (3,1) crystal on 25 cells, and on every torus with at most 50 cells
   ≤ 1/2 − φ_glue/56, with equality for a (5,2) orbit on 41 cells; glue clusters, but never more
   cheaply than the cheapest family crystal. Over the families with |a| + |b| ≤ 7 the exact κ*
   ranges from 1/14 to 1/56 with no trend to 0 yet, so κ is a constant of order 1/60 at best.
   3×4 glue behaves alike (closed set: κ ≥ 1/70 on cylinders w ≤ 6 and on tori ≤ 40 cells).
   Against: glue can be locally optimal in a sparse environment (G4), so the cost is not always
   paid inside a small ball; and every κ* depends on knowing all density-1/2 windows (a missing
   one gives κ* = 0), which needed tori beyond the exhaustive enumeration (36 cells; complete
   through 50 cells now).
3. *How fake solutions are made.* Genuine pieces (87% from (5,1)-family windows for the 20/39
   vertex) joined by glue that the relaxation spreads thinly at no cost; reality charges per
   occurrence.
4. *Missing.* A valid inequality for real configurations that charges each glue occurrence. By
   the constraint above it cannot be checked inside a fixed window; candidates are global
   arguments within a symmetry class (de Bruijn potentials, which settle the families) or deficit
   transported along a defect. The 3×4 walls make the second concrete: the cost of a wall is
   proportional to its length, so a charge sent along the wall (cylinder transfer across it) is
   the natural target.

**Next ideas, in order of value per effort.**
1. *Glue across heights:* the glue grew from 18% (3×3) to 23% (3×4). Repeat on 3×5 or 3×6 from the GPU
   softmax primal. Does the glue fraction shrink, and do the dense mixed pieces stay the same? A
   stable family of dense mixed pieces would be the concrete target for a structural (Hales-style)
   argument.
2. *Mixed-region structure:* classify the density-1/2 orbits whose windows are mixed (rotor and
   stator together). They form the walls of the 16/31 and 88/171 tight patterns. Find out whether
   maximizing measures can contain such regions with positive frequency or only as thin
   interfaces between still-life and rotor phases.
3. *Overdetermined tightness test:* larger extremal families (w = 7 cylinders; tori N ≤ 36;
   still-life tile families; walls stacked at all spacings). An inconsistency would be a rigorous,
   LP-free proof that c(W) > 1/2 on big windows, and its witness would show the obstruction.
4. *Lifting test:* decompose optimal thin pseudo-measures into vertically periodic strips (cycles
   of the de Bruijn graph) and locate the face matchings that do not lift.

## Status and priorities (re-evaluated 2026-10-30, evening)

| Direction | State |
|---|---|
| A (Elkies Q2, Q3) | **done**: 8/15 exact; 22/29 > 3/4 |
| B (disproof) | stopping rule met: stationary and moving defects in 329 backgrounds, strips p ≤ 2, w ≤ 7, all empty |
| C (verified bound) | 0.51123 (25 cells); next windows have 10⁷–10⁸ patterns: diminishing returns |
| D (proof) | open |
| E1 (stability) | **done**: density ≤ 1/2 + activity/20 |
| E2 (period vectors) | **done and verified**: every period vector s ≠ 0 of length ≤ 4 (`oscillator_density_le_half_of_short_period`, \|s\|² ≤ 16, standard axioms); next: (4, ±1), (1, ±4) (one LP plus symmetries), (3, ±3) |
| E7 (space-time vectors) | **done and verified**: `oscillator_density_le_half_of_translate` (k ≤ 2, \|a\|, \|b\| ≤ k, every vector except the pure period-2 (0, 0, 2); 33 certificates, 8 re-keyed; standard axioms); sharp unless (a, b) = (±1, ±1) |
| E3 (period-2 dominance) | lower half proved: no number of layers beats the period-2 value (observation below) |
| E8 (fixed periods) | **period 3 done and verified**: `oscillator_density_period3` (`GolDensity/Period3.lean`, 4096 prefix lemmas, 21 CPU-h, standard axioms); period-3 activity version (density + activity/400 ≤ 1/2) building; periods 5, 7 not certifiable on 3×3 (0.5068, 0.5128) |
| E5 (Fourier / packing) | PD alone and PD + sign condition (true Delsarte analogue) add nothing on 3×3 (see log); density-1/2 still lifes look highly degenerate (entropy ≈ 0.07 per cell on cylinders w ≤ 10) |
| E4, E6 | not started |

**Observation (layers do not help beyond period 2).** A period-2 pseudo-orbit on a two-layer
window B × {0, 1} (the LP with the time transfer wrapping modulo (0, 0, 2)) extends to any number
of layers by copying layer 0 into layer 2, and the copy is a feasible point of the general LP
on B × {0, …, T}. So the general LP on B × {0, …, T} is at least the period-2 LP on B × {0, 1}
for every T, and adding time layers can never push a window below its period-2 value. Together
with E7 (every primitive space-time vector (s, k), k ≤ 2, s ≠ 0, gives ≤ 1/2 on tiny windows,
while (0, 0, 2) gives 16/31) this points to **period-2 structure as the obstruction** for local
certificates.

**Priorities, in order.**

1. *Finish the families in flight* (cheap, new theorems): build and integrate the twisted,
   cylinder (4, 0)/(0, 4) and space-time certificates; `ShortPeriod.lean`
   (|s|² ≤ 13) and `oscillator_density_le_half_of_st_period`.
2. *E8. Periods without period-2 sub-orbits.* **Period 3: the LP on 3×3×3 is exactly 1/2**, and
   an exact certificate is exported (checked in Python on all 8.5·10⁶ patterns); the Lean
   build is queued. If it builds, the conjecture holds **for all period-3 oscillators**. Next:
   period 5 needs 45-cell windows, so it needs the incremental enumeration and trust-region
   machinery at a larger scale; periods 4 and 6 contain period 2 and cannot be certified on
   3×3 blocks.
3. *E3/E4 on pair windows.* If period 2 is the obstruction, the certificate question becomes two
   dimensional: pairs (x, F(x)) with F²(x) = x. Push the period-2 LP to large spatial windows
   with row generation and a dynamic-programming oracle over strips, and decide whether its
   value reaches 1/2 at a finite size.
4. *B3 for period 2.* Test whether the support of the optimal period-2 pseudo-measures can be
   realized by genuine period-2 orbits (LP-guided SAT on tori); a positive answer would be a
   counterexample, a negative one shows where the LP is loose.

Deprioritized: more general-window certificates (C), more defect searches (B), E5.

## A. Elkies' single-phase questions (cheap; a definitive answer is possible)

Elkies (1998, §5) asks two questions besides the main conjecture:

* **Q2.** Does each phase of a period-2 oscillator have density ≤ 1/2? Our verified bound is
  2679/5000 ≈ 0.5358, and the 4×3 pair-window LP gives 8/15.
* **Q3.** How dense can a single phase of any oscillator be? Can it exceed 3/4 (his period-6
  "Venetian blinds" analogue reaches 3/4)?

A phase that beats either bound on a torus would be a finite, checkable witness. It could be
stated and proved in Lean with `decide`, like `life_stripes`.

1. Extend `search/torus/cycles.c` to record single-phase maxima (overall, for period 2, and per
   period) on every torus with N ≤ 32 cells.
2. SAT on larger tori: period 2 with one phase above 1/2; any period with one phase above 3/4.
3. If witnesses are found, formalize them. If not, push the per-phase LP (4×4 pair window, GPU)
   to tighten the upper bound for Q2.

## B. Disproof side of the main conjecture (moderate cost)

By Proposition 5.4 a positive-excess defect in **any** density-1/2 spatially periodic
background is a counterexample. So far we tried only two backgrounds.

1. Collect every density-1/2 cycle from the torus enumeration, up to symmetry, as backgrounds.
2. Run SAT defect searches (8×8 regions, periods dividing small multiples of the background
   period) in each one.
3. LP-guided search: restrict torus SAT instances to the patterns in the support of the optimal
   LP pseudo-measures, to test whether the LP excess comes from real orbits.
4. **Moving defects.** A disturbance that travels through a density-1/2 agar with velocity w
   (shift w every q generations) and leaves the background unchanged behind it. Copies placed on
   a sparse sublattice that contains w move in parallel and never meet, so a positive-excess
   moving defect is a counterexample, just as a stationary one is (Prop. 5.4). The stationary
   search does not cover this. First step: rewrite `defect_sat.py` in a frame that moves with
   the defect (the region R shifts by w every q steps; the background is enforced outside it),
   for small velocities (|w| ≤ 2 per q ≤ 4 steps), M = 8, in the 329 backgrounds.
5. **Line defects (walls).** A boundary between two density-1/2 phases with positive excess per
   unit length. Walls stacked at a fixed spacing give a counterexample. The strip transfer
   matrices already exclude walls of vertical period w ≤ 6 with p ≤ 2 (and smaller ranges for
   p = 3, 4); extend them to w = 7, 8 and p = 3, 4 with a sparser state encoding.
6. Stopping rule for B: if moving and line defects are excluded at these sizes, the evidence
   that no local positive-excess structure exists becomes strong. The remaining effort should
   then go to C and D.

### How aperiodic behaviour fits in

Certificates bound c*, the largest density over *all* bi-infinite orbits, periodic or not
(Theorem 5.5). An aperiodic orbit of density above 1/2 would therefore not disprove the
conjecture, but it would prove that local certificates cannot reach 1/2. Finite searches
cannot show this, because a dense finite space-time box need not extend to an infinite history
(extendability is undecidable for general 2D tilings of this kind). It would need a structural
construction, for example a hierarchical or substitution pattern. Aperiodic structures become
genuine oscillators when they are bounded in space (stationary or moving), repeat in time up to
a shift, and glue cleanly to a periodic background: the cases B1, B4 and B5. A dense region
that is chaotic gives no such guarantee, since closing it on a torus can send it into a sparse
cycle.

## C. A better verified bound (engineering)

1. Survey window shapes (3×3×3, 5×3×2, crosses, windows with corners removed) for the best LP
   value per admissible pattern. The aim is a window well below 16/31 that the Lean kernel can
   still check.
2. Compact certificate encoding (packed arrays instead of decision trees), and a checker with
   constraint propagation, so that the DFS leaf count tracks the number of admissible patterns
   rather than 2^|W|.
3. Certify the best feasible window in Lean (target: 4×3×2 ≈ 0.5147, or better).

## D. Toward a proof (long term)

* For period 2, the average density is ≤ 1/2 exactly when the always-live cells are no denser
  than the always-dead cells. Look for a discharging argument for this reformulation, guided by
  the dual LP solutions.
* Analyse the optimal pseudo-measures: which local patterns carry the excess, and why do they
  fail to assemble into orbits?
* Decide whether c* = 1/2. Theorem 5.5 shows that certificates can succeed only in that case.
  A lower bound c* > 1/2 needs an explicit infinite orbit, either periodic (B) or an aperiodic
  construction; a finite search cannot provide one (see "How aperiodic behaviour fits in").

## E. New directions (2026-10-30, after the user asked for innovative rather than incremental ideas)

Quick probes for E1 and E2 came back positive. Each direction lists what is new, the first step, and
what success would give.

* **E1. Stability theorems: excess density costs activity.** Penalise state changes: maximise
  density − κ·activity, where activity is the fraction of cell-steps that flip. Probe
  (`search/stability_lp.py`): on the 3×3×2 window the value is 16/31 − (10/31)κ, and it is exactly
  1/2 from κ = 1/20 on. The 21-cell window also reaches 1/2 at κ = 1/20. Hence every oscillator
  should satisfy **density ≤ min(16/31, 1/2 + activity/20)**: a quantitative, stability form of
  the conjecture that contains the still-life case (activity 0). Next: an exact certificate, a
  Lean soundness theorem with a general objective table (the current `Cert` hard-codes den·P(0)),
  and a figure of all torus cycles in the density–activity plane against this line. Variants use
  other resources: rotor fraction, births per cell, distance from the nearest density-1/2
  background.
* **E2. Dimension reduction: proving the conjecture for infinite families.** Oscillators with a
  period vector (a, 0) live on a cylinder of circumference a. For a = 1 (rows constant) Life is
  elementary rule 22. Probe (`search/cyl_lp.py`, `search/eca_lp.py`): the certificate LP on a window
  of 3 rows × 2 generations around the whole cylinder gives **exactly 1/2 for a = 1, 2, 3** (a = 4
  is running; 2-row windows fail for a ≥ 3). If certified, the conjecture holds for every
  oscillator with a horizontal or vertical period at most 3, for every time period, and even for
  bi-infinite non-periodic histories in those families. The strip tests only reached time period
  4. Next: a cylinder soundness theorem in Lean (configurations invariant under one translation),
  exact certificates for a = 1..3, then push a (smarter enumeration) and twisted period vectors
  (a, b).
* **E3. The period-2 dominance conjecture.** On every window where both were computed, the
  general space-time LP equals the period-2 LP: 3×3×2 (16/31); 4×3×2 and the 21-cell window
  (both 88/171); 4×4×2 (to 10⁻⁶). If this holds for all windows, the reach of certificates is
  decided by bi-infinite period-2 orbits: a two-dimensional problem (pairs of configurations) that
  admits much larger windows and 2D methods (transfer matrices, tropical tensor networks). Next:
  test 3-layer windows; look for a symmetrisation proof (general pseudo-measure → period-2 one).
* **E4. Structured certificates beyond enumeration.** Write transfer tables as sums of small
  local tables placed at many offsets in a large window (e.g. 6×6×2). Solve the LP by cutting
  planes, with an ILP/MaxSAT oracle finding the most violated pattern. Check the certificate by
  variable elimination along a low-treewidth order instead of enumerating 2^|W| patterns
  (`ECert` already exists).
* **E5. Long-range (Delsarte / Cohn–Elkies-type) constraints.** Add positive-definiteness of the
  stationary two-point correlation function (a Fourier condition) to the local LP. It brings in
  long-range information at polynomial cost, as LP bounds do for sphere packing. Since Life's rule
  involves 10 cells, the right objects are correlations between local *patterns*, not single
  cells. **First test (cheap):** take the optimal pseudo-measure of the period-2 LP (3×3, 4×3, or
  the GPU softmax for 4×4/5×4), compute the pattern correlations it fixes on the window's
  difference set, and solve the SDP "do they extend to a positive-definite function on a large
  box (block-Toeplitz PSD with free entries outside the difference set)?". Infeasible ⇒ a combined
  local + Fourier relaxation is strictly stronger (as Lovász theta / three-point bounds
  strengthen Delsarte). Formal verification would need Fourier analysis on boxes in Lean.
* **E9. Hales-style separation of tight configurations (stator / rotor).** In Hales' proof of the
  Kepler conjecture the local configurations of the densest packings are treated separately.
  Here the tight patterns of the period-3 certificate are exactly still-life pieces, the extremal
  pseudo-measures of the general LP sit on still-life and period-2 fragments, and E1 says excess
  density needs activity. Program: bound the stator (cells constant over the period) by an
  Elkies-type argument and the rotor by a slack argument, with a certificate whose objective
  splits into the two parts. For period 2 this is the reformulation |always live| ≤ |always dead|
  of D.
* **E6. Constructive side.** SAT large-neighbourhood search on large tori, starting from the
  densest cycles of period ≥ 3 (41/84 on tori ≤ 28 cells) and from density-1/2 backgrounds. On
  the theory side, try hierarchical (substitution) constructions of dense aperiodic orbits to
  test c* > 1/2.

* **E7. Space-time period vectors.** An oscillator may reappear *translated* before it
  reappears: life^[k] x is x moved by s. Its space-time lift is invariant under S = (s, k), and a
  window of k layers whose references wrap modulo S carries the whole constraint system (a
  constraint in layer k − 1 has its target in layer 0). k = 1, s = 0 are the still lifes; s = 0,
  k = 2 is all of period 2 (LP 16/31, excluded by primitivity). Probe (`search/st_twist.py`):
  every primitive (a, b, k) with k ≤ 2 and |a|, |b| ≤ k has LP value ≤ 1/2 on k layers of 3×3
  (diagonal light speed: 12/31 on 3×3, 1/3 on 4×4). The non-primitive (2, 0, 2), (2, 2, 2), …
  also give 1/2, but only with a wrapping time transfer that no window order preserves (the
  branch-and-bound checker needs sorted table scopes). k = 3 needs 27-cell windows (18 cells give
  5/8–2/3).

Suggested order: E2 and E1 (new theorem types; the probes are positive; the certificates are
small), then E3 (a structural reduction), then E4.

## Log

* 2026-10-30: roadmap written; started A1.
* 2026-10-30, **A1 done; Q2 and Q3 answered** (`GolDensity/PhaseCounterexample.lean`, standard
  axioms only):
  * Q2 is false: `period2_phase_density_not_le` proves that no bound below 8/15 holds for single
    phases of period-2 oscillators. Witness: a period-2 oscillator on the twisted torus
    ⟨(5,0),(1,3)⟩, with phases of density 8/15 and 6/15 (it also has periods (5,0) and
    (0,15)). With `period2_phase_density_le`, the true supremum lies in
    [8/15, 2679/5000] = [0.5333, 0.5358]. 8/15 is the largest single phase of any period-2
    cycle on tori with at most 30 cells, and it equals the 4×3 pair-window LP value.
  * Q3, exceeding 3/4: yes. `oscillator_phase_density_not_le` proves that no bound below 22/29
    ≈ 0.7586 holds for single phases of oscillators. Witness: a configuration with uniform rows
    (Life acts on its rows as rule 22) with period 72 and 29 rows. Random sampling of rule 22 on
    48 rows finds 37/48 ≈ 0.771 (period 8,496). Whether single phases can approach 1 is open.
* A2 next: exact 8/15. Removing corners from the 4×3 window, or shrinking the transfer supports
  to 12 cells, falls back to 0.5358, so the certificate needs the full 4×3 window. Plan: a
  branch-and-bound DFS checker (prune when Σ max ≤ c, soundness via eval ≤ max) plus a compact
  table encoding.
* A2: the 21-cell window with x on 4×3 and life x on the central 3×3 has LP value exactly 8/15.
  Its IPM solution has only 64 tight rows, so the exact reconstruction (`exact_lp.py`) gives a
  certificate with c = 8/15 and denominator 1.5·10⁷. New checker `GolDensity/BnB.lean`
  (branch and bound over annotated trees; 2–5× faster than the DFS on M5). Certificate:
  `CertP2*`; theorem `period2_phase_density_sup` in `BoundP2Exact.lean` (256 prefix lemmas,
  ~12 s each).
* **A2 done (verified):** `period2_phase_density_sup` builds (256 prefix lemmas, 41 CPU-min of
  kernel time; standard axioms). The largest density of a single phase of a period-2 oscillator
  is exactly 8/15.
* C1: for all periods, the 21-cell window with lower layer 4×3 and upper layer 3×3 has LP value
  88/171 ≈ 0.514620 (below 16/31). Exact certificate: 256 tight rows, denominator 1.71·10⁷,
  verified exactly over 354,468 patterns (`st_exact.py`). Lean: `CertG*`, theorem
  `oscillator_density_le_88_171` in `BoundG.lean` (256 branch-and-bound prefix lemmas). It also
  follows that the LP value of the 4×3×2 box is exactly 88/171 (sub-window bound plus the
  period-2 lower bound).
* **C1 done (verified):** `oscillator_density_le_88_171` builds (256 prefix lemmas, 36 CPU-min of
  kernel time; standard axioms). The verified bound for all periods is now 88/171 ≈ 0.514620.
* Next for C: try lower 5×3 / upper 3×3 and lower 4×4 / upper 3×3 (`st_shapes.py`). The 4×4×2
  value is ≈ 0.5104; if a 25-cell window gets close, certify a rounded-up constant from a GPU
  solution with the same pipeline.
* B1 done: density-1/2 backgrounds from tori with N ≤ 30 (first reported as 306; the corrected
  dedup gives 251: 240 still lifes, 11 of period 2); SAT defect search with M = 8 and p ∈ {pA, 2pA}: all 612 instances UNSAT (~20 min).
* Single-phase enumeration completed for N ≤ 32: the densest period-2 phase is 8/15 and the
  densest phase of any period is 22/29; no cycle has average density above 1/2.
* C2: GPU estimate for the 25-cell window (lower 4×4, upper 3×3): ≤ 0.51156 (1.49M patterns,
  101k table entries). Exact pipeline running (`SHAPE="lower 4x4 / upper 3x3" st_exact.py`, with
  the LP value recognised as a small rational); exporter `CERT_KIND=st44` (512 prefix lemmas).
* B1 extended to N ≤ 32: 800 instances, all UNSAT (`bg_defects_M8_N32.log`). **Dedup fix:** the
  first invariant compared raw window counts, which scale with the torus size, so one infinite
  pattern on several tori counted several times ("400"). With frequencies there are **329**
  distinct backgrounds (315 still lifes, 14 of period 2). The old invariant was finer, so every
  distinct background was still searched; the conclusions stand.
* B4 and B5 added after discussion with the user (aperiodic and dense structures, and when they
  can be made periodic).
* C2: exact LP values (HiGHS IPM), all periods: lower 5×3 / upper 3×3 (24 cells) 0.512261;
  **lower 4×4 / upper 3×3 (25 cells) 0.5112272**; cross-shaped lower layer 16/31 (no gain). The
  25-cell value is not a recognisable small rational and has 12,651 tight rows, so exact
  reconstruction is impractical. Instead (`st_round.py`): round the IPM tables to 1/10⁷, compute
  the maximum exactly, and certify c = 51123/100000 or the next grid value. Then export with
  `CERT_KIND=st44` (512 prefix lemmas); expect ~3–6 CPU-h and ~15+ GB per Lean process (run 3
  at a time).
* B4 first pass done: 1,896 moving-defect instances (M = 8, |w|∞ ≤ 2, q ≤ 4) in the 329
  backgrounds (with repetitions), all UNSAT. Wider pass running (q ≤ 8, |w|∞ ≤ 3; 7,780 instances).
* B5: strip test w = 7, p = 2 running (`strip/strip_7_2.log`).
* B4 wider pass done: 7,780 moving-defect instances (M = 8, q ≤ 8 a multiple of the background
  period, |w|∞ ≤ min(3, q)), all UNSAT (~20 CPU-h, mostly q = 8). B5: strip w = 7, p = 2: no
  orbit above 1/2 (268M column pairs, 405M edges, 94 min, 38 GB). Strip coverage is now p ≤ 2
  with w ≤ 7, p = 3 with w ≤ 4, and p = 4 with w ≤ 3.
* C2: rounded certificate for the 25-cell window: largest left-hand side 0.5112274, certified
  c = 51123/100000 (`st_round.py`; 3.2 MB of Lean data; 512 prefix lemmas at ~19 s and ~10 GB
  each). Theorem `oscillator_density_le_51123` in `BoundG2.lean`; build running.
* **C2 done (verified):** `oscillator_density_le_51123` builds (512 prefix lemmas, 2.8 CPU-h of
  kernel time at 5 in parallel; standard axioms). The verified bound for all periods is now
  0.51123 (excess 0.0112, against 0.0635 for 1176/2087). Next windows (5×4 or 4×4 upper parts)
  have 10⁷–10⁸ patterns and need a more compact encoding than decision trees.
* **E1 done (verified):** `oscillator_density_le_half_add_activity`: density ≤ 1/2 + activity/20
  for every oscillator (3×3×2 window plus the extra factor −K[P(0) ≠ P(0−e₃)]; den 6·10⁷,
  K/den = 1/20). Framework: `GolDensity/General.lean` (`GCert`: period vector and extra objective
  factors; `GCert.sound`, `oscillator_density_le_periodic`, `oscillator_density_le_activity`).
* **E2 done for a ≤ 3 (verified):** `oscillator_density_le_half_of_period_{h,v}{1,2,3}` (windows of
  3 rows × 2 generations wrapping around the cylinder; certificates of 6, 12 and 18 cells, exact
  c = 1/2). a = 4 (24 cells): the LP is 1/2; exact export and build running. Next: twisted
  period vectors (a, b); larger a needs incremental enumeration (2^{6a} patterns).
* **E2, twisted vectors (verified):** `GolDensity/Twisted.lean`. Classes of ℤ²/⟨s⟩ represented
  by d·e + m·s′ (`search/twist.py`); wrap-around generalized to multiples k·s with |k| ≤ 8
  (`perEq`). (1, ±2) and (2, ±1): density ≤ 1/2. **Diagonal (1, 1): maximal density exactly 3/8**
  (`diagonal_oscillator_density_sup`; certificate value 3/8, period-4 diagonal-stripe witness;
  tori containing (1, 1) also max out at 3/8). (1, −1): ≤ 3/8. Queued: (1, ±3), (3, ±1),
  (2, ±2), (2, ±3), (3, ±2) (`logs/twist_batch.sh`).
* **E2 continued:** (1, ±3), (3, ±1), (2, ±2), (2, ±3), (3, ±2) exported with exact value 1/2
  (windows of 20–22 cells); (3, ±3) needs more than 18 cells (D = 1 gives 2/3; probes running).
  Cylinder (4, 0) exported (24 cells, 625k patterns, exact 1/2 after a 48 min IPM).
* **E7 (space-time period vectors):** `GolDensity/SpaceTime.lean` (`SCert`, references modulo a
  space-time vector, `lift_stPeriod`, `SCert.oscillator_density_le`) and `search/st_export.py`;
  the k = 1 certificates (9 cells) build in seconds. Target theorem
  `oscillator_density_le_half_of_st_period` over all 25 primitive (a, b, k), k ≤ 2, |a|, |b| ≤ k.

* **E8 (periods without period-2 sub-orbits): period 3 looks certifiable.** Period-k LP on k
  layers of 3×3 with the last layer's constraints wrapping to layer 0 (`search/ext/pk_gpu.py`,
  objective averaged over the origin column, transfers e1, e2): k = 2 gives 16/31 (same as the
  full time transfer), **k = 3 gives ≤ 0.500107 (GPU) with dual estimate 0.49997**, and ≥ 1/2
  since density-1/2 still lifes are feasible. 3×2 blocks give 2/3 for every k. Period 4 cannot
  be certified on 3×3 (period-2 pseudo-orbits repeat to period 4, so its value is ≥ 16/31);
  period 5 would need 45-cell windows. The averaged objective is den·P(0) plus a 2-cell time
  transfer h(a, b) = (2a + b)/3 that never wraps, so it fits `SCert` with S = (0, 0, 3).
  Exact export by row generation running (`search/pk_export.py`, 8.5·10⁶ patterns; Lean file
  from `search/make_pk_lean.py`). For the non-primitive k = 2 vectors the averaged objective is
  much weaker (0.6, 0.6875): there the wrapping time transfer is essential.
* **E8: exact period-3 certificate.** `search/pk_export.py 3`: the saved GPU solution, mapped to
  the export layout, plus a trust region (δ = 0.005: only the 10,362 rows within 6δ of 1/2 enter
  the IPM, the rest cannot become violated) gives LP value exactly 1/2 at once; 144 tight rows,
  rank 83, exact reconstruction with den = 10⁶, **exact check on all 8,488,123 admissible
  patterns: max = c = 1/2**. Lean data 8.4 MB, 512 prefix lemmas in 16 files; build queued after
  the twisted/cylinder batch (`scratch/build3.sh`), then `python3 search/make_pk_lean.py 3` and
  `GolDensity/Period3.lean` (`oscillator_density_period3`). Not yet claimed: the kernel check is
  the proof.
* **E8, structure of the period-3 certificate.** All 144 tight patterns are constant in time
  (still-life patterns); every non-static pattern has slack ≥ 0.0051, and every pattern in which
  the origin flips between t = 0 and t = 1 has slack ≥ 0.0105. So the same tables certify
  P(0) + [P(0) ≠ P(0 + e₃)]/100 ≤ 1/2, i.e. **density ≤ 1/2 − activity/100 for period 3**:
  for period 3, unlike in general (E1), activity *lowers* the density bound. Follow-up: an extra
  objective factor in `SCert` (as in `GCert`) and a second 512-lemma build.
* **E8: enumeration-free period-k LP; period 3 is special.** Admissible patterns of k layers of
  3×3 (last wrapping to first) are exactly the closed walks of length k in the *layer graph* (512
  nodes, 94,592 edges). With time-structured tables (the e1/e2 table is a sum over t of one
  4096-entry table on two consecutive layers minus a column/row) a walk's value is a sum of edge
  weights, so the smoothed dual is (1/β) log trace(E^k) (log-space products on the GPU,
  `search/pk_smooth.py`) and the exact maximum over walks is a max-plus power
  (`search/pk_maxplus.py`). The structured tables lose nothing for k = 3 (0.500112 vs 0.500107
  with full 2^18-entry tables). Upper bounds on 3×3: k = 2: 0.516211 (≈ 16/31), **k = 3:
  0.500112 (exact value 1/2)**, k = 5: 0.506773, k = 7: 0.512767; k = 4, 6 are ≥ 16/31. So
  period 3 is not the first of a family: longer odd periods are not certifiable on 3×3 blocks,
  presumably because a closed walk can imitate period 2 for several steps (P, Q, P, Q, P, P)
  while the window cannot see far enough. 4×3 blocks have a 4096-node layer graph; the products
  cost 64× more (feasible offline, not interactively).
* **E8: making the period-3 kernel check feasible.** The first certificate (two 2^18-entry
  tables, window ordered (i, j, t), 512 prefix lemmas) needs 200 s and **47 GB per lemma**: four
  in parallel thrashed the machine (40 GB swap). Fixes: (1) time-split tables, six 12-cell slice
  terms instead of two 18-cell tables (`search/pk_export_struct.py`; same LP value 1/2, exact
  check on all patterns, den 3·10⁶, data 8.4 MB → 0.6 MB); (2) window ordered generation by
  generation, so every Life constraint is complete once the next generation is assigned;
  (3) R = 12 (4096 prefix lemmas in 64 files): ~17 s and ≤ 13 GB per lemma, ~19 CPU-hours in all.
  Pipeline `scratch/build_all.sh`: space-time certificates, (0, 4), period 3, period-3 activity.
  With the time-split tables the flip patterns have slack ≥ 0.00277 (not 0.0105 as with the big
  tables), so the formal activity bound is density + activity/400 ≤ 1/2.
* **E4, first instance (time direction).** `pk_smooth.py` / `pk_maxplus.py` are structured
  certificates without enumeration: tables that are sums of one local table over time turn the
  LP into a statement about closed walks in a transfer graph, solved by log-space matrix powers
  (smoothed dual) and max-plus powers (exact maximum). Natural extension, the real E4 target:
  structure the *spatial* transfers the same way (an e1 table that is a sum over column positions
  of one table on two adjacent columns), so that the period-2 LP on wide pair windows
  (k rows × l columns, l large) becomes a walk problem in a column graph with 2^{2k} nodes. By
  the layer observation, the period-2 value on spatial windows is what decides whether local
  certificates can ever reach 1/2 for all periods; today it is known only up to 5×4 (≤ 0.507397).
* **E7 verified (2026-10-30, 23:45).** All 25 space-time certificates build; the umbrella theorem
  `oscillator_density_le_half_of_st_period` uses only the standard axioms (lesson: inside `first`,
  term-level `by` blocks log errors instead of failing, and `norm_num` can leave `False` as a
  goal; use tactic blocks ending in `done`).
* **E5 first test: negative so far.** `search/pd_test.py` (joint SDP) and `search/pd_cuts.py`
  (cutting planes: HiGHS LP over pseudo-measures + small SCS completion SDP, cut from the PSD dual).
  The LP-optimal period-2 pseudo-measure on the 3×3 pair window has correlations with a positive
  semidefinite block-Toeplitz completion on 4×4, 6×6 and 8×8 boxes (site features 1, x0, x1, x0x1)
  and on a 5×5 box with domino features (16 monomials): no cut, value stays 16/31. Since that μ is
  feasible for the joint SDP, positive-definiteness at this order adds nothing on 3×3. Running:
  4×3 window (88/171), site features, 6×6 box.

* **B3/D: tight patterns do not tile (new diagnostic).** `search/tight_tiling.py`: exact period-2
  certificate on 3×3 (value 16/31, 162 tight patterns); SAT on regions where every 3×3 window is
  tight. Tileable: horizontal strips of height ≤ 5 of any length (periodically, period 6 for
  heights 4, 5); height 6: ≤ 13 long; heights 7, 8: ≤ 9 long; **no 9×9 box, no torus**. So the
  optimal pseudo-measure is a locally consistent mixture of *wall* pieces at most 5 cells high
  that cannot be stacked (the walls themselves are not dense: the centre rows of a height-5 wall
  have density 4/9, the rest is carried by transfer terms at the strip edges; phase 1 is phase 0
  reflected, the middle row is a stator); every 9×9 box of a genuine period-2 oscillator contains a
  window with positive slack. With the smallest
  positive slack δ = 193/775000 a finite non-tiling proof gives period-2 density ≤ 16/31 − δ/49
  (negligible gain, general mechanism). Connects to B5 (walls): the right object for the period-2
  problem is the interaction between parallel walls. Running: the same for the 4×3 certificate
  (88/171). Next: interaction LP for walls (strip transfer matrices with height ≥ 6).
* **E5, 4×3 window: also negative.** The LP-optimal period-2 pseudo-measure on the 4×3 pair
  window (88/171) has correlations (site features) with a PSD block-Toeplitz completion on a 6×6
  box: no cut (LP over 679,842 patterns by HiGHS IPM, 15 min). Positive-definiteness of low-order
  correlations appears to follow from local consistency at these sizes; the obstruction found by
  the tiling test (walls that cannot be stacked) is of higher order. Running: domino features on
  4×3, 5×5 box.
* **E5 conclusion at feasible sizes: negative.** Domino features on the 4×3 window (5×5 box) also
  complete (no cut, value 88/171). Positive-definiteness of site/domino correlations is implied by
  local consistency on 3×3 and 4×3; the wall obstruction is higher order. Recorded in the paper's
  Directions. A stronger version would use features as large as the walls (≥ 6 cells across), i.e.
  windows of ~9×9, out of reach for explicit pseudo-measures.
* **E2: length ≤ 4 verified.** (0, 4) by transposition of (4, 0), rebuilt with R = 10 (the R = 6
  prefix lemmas needed ~20 GB each and thrashed at four in parallel; R = 10: 7 GB, 8 s each).
  `oscillator_density_le_half_of_short_period` now covers every s ≠ 0 with |s|² ≤ 16.

* **E2 sharp (verified).** `short_period_density_sup` (`GolDensity/ShortPeriodSharp.lean`): for
  every s ≠ 0 with |s|² ≤ 16 other than (±1, ±1) the maximal density of oscillators invariant
  under s is exactly 1/2 (vertical stripes if s.1 even, horizontal stripes if s.2 even, and for
  (±1, ±3), (±3, ±1) the stripes of ℤ²/⟨(2, 0), (1, 3)⟩ shifted by one column every three rows,
  reflected and transposed). With `diagonal_period_density_sup` (3/8 for (±1, ±1); reflected
  witness for (1, −1)) this classifies the maximal density for **all** period vectors of length
  ≤ 4: 3/8 for (±1, ±1), 1/2 otherwise.
* **B3/D, 4×3 certificate (88/171).** 258 tight patterns; they tile strips of thickness ≤ 6 of
  any length in both orientations (thickness 7: ≤ 13 long; 9–11: ≤ 8–11), boxes up to 9×9, **no
  10×10 box, no torus**; smallest positive slack 9.8·10⁻⁵ (per phase). Compared with 3×3 (walls
  ≤ 5 thick, boxes ≤ 8×8) the extremal structures grow by one cell with the window: the excess of
  each relaxation is carried by structures of the window's own size, consistent with the slow
  decrease of the LP values, and no fixed dense structure appears behind them. A cheap
  quantitative probe of the period-2 problem: track the largest tileable box and the wall
  thickness as the window grows (5×4 needs the GPU solution plus a trust region for exactness).

* **E7 sharp (verified).** `st_period_density_sup` (`GolDensity/SpaceTimeSharp.lean`): for every
  vector of `oscillator_density_le_half_of_st_period` with (a, b) ≠ (±1, ±1) the bound 1/2 is
  attained (a still life invariant under (a, b) is in the family for every k; stripes, since such
  (a, b) has an even coordinate). Open: the exact value for (±1, ±1, 1) (LP 1/3 on 4×4) and
  (±1, ±1, 2) (LP 0.4536 on 3×3×2).
* **E7: diagonal light speed is exactly 1/3 (verified).** `diagonal_light_speed_density_sup`
  (`GolDensity/DiagonalSpeed.lean`): if life x is x moved by (±1, ±1), density ≤ 1/3 (4×4 space-time
  certificates, exact value 1/3; the 3×3 block gives 12/31), and 1/3 is attained by a still life
  found by SAT on ℤ²/6ℤ²: two of every six diagonals live (i − j ≡ 1, 3 mod 6), invariant under
  (1, 1). So for k = 1 the maximal density is now known for every (a, b), |a|, |b| ≤ 1: 1/2, except
  1/3 diagonally. Open: (±1, ±1, 2) (LP 0.4536 on 3×3×2).
* **E7, (±1, ±1, 2) bracketed.** Diagonal motion at half the speed of light (life² x = x moved by
  (1, 1)): 3/7 ≤ max ≤ 0.444392 (lower: SAT on a 1×7 torus, a row-uniform pattern; upper: LP on the
  4×3×2 window with time-averaged objective; 3×3×2 gives 0.4536 with the wrapping time transfer,
  0.4585 averaged). A SAT search over n×m tori (n ≤ m ≤ 8, in increasing order) found nothing denser than 3/7
  before its 40-minute limit (not exhaustive). An exact
  value needs a matching witness and a ≥ 24-cell certificate.
* **E8: THE CONJECTURE FOR PERIOD 3 IS VERIFIED (2026-10-31).** `oscillator_density_period3`
  (every x with life^[3] x = x has phase-averaged density ≤ 1/2 + ε on large boxes) and
  `oscillator_density_le_half_of_period_dvd_3` (any p, when life^[3] x = x), in
  `GolDensity/Period3.lean` (generated by `search/make_pk_lean.py 3`). All 64 prefix modules
  (4096 lemmas, R = 12) built without error: 21.4 CPU-h of kernel time, ≈ 13 GB per process, three
  in parallel. Axioms: propext, Classical.choice, Quot.sound. Integrated in `GolDensity.lean`,
  `scripts/print_axioms.lean`, README, `Main.lean` and the paper (`sec:period3`, abstract,
  contributions, tables, Discussion). The activity version (`Period3Act.lean`) is building.
* **E7, non-primitive vectors (in progress).** (2, 0, 2), (2, 2, 2) and their images have LP value
  exactly 1/2 on 3×3×2, but only with the wrapping time transfer (split / no-wrap: 0.50716 and
  16/31); a SAT search over all window orders (scratchpad `order_sat.py`) shows that no order of
  the 18 cells is kept by all three transfers (the classes modulo S have torsion: (1, 0, 1) has
  order 2). New `GolDensity/SpaceTimeR.lean`: `rekey` sorts a factor's cells and rebuilds its table
  (`VTree.ofFun`), `SCert.soundR` gives the unchanged `SCert.Sound`. `st_export.py` now accepts
  non-primitive S (generation-major order, re-keyed factors); `search/make_st_even_lean.py` writes
  `GolDensity/SpaceTimeEven.lean` with `oscillator_density_le_half_of_translate` (every (a, b, k),
  k ≤ 2, |a|, |b| ≤ k, except (0, 0, 2)) and `st_translate_density_sup`. Building: 8 certificates ×
  4 prefix modules (`scratch/nonprim.sh`, ≈ 3 min and 8 GB each).
* **E5 revisited: the true Delsarte analogue (negative on 3×3).** The first E5 test imposed only
  positive definiteness, with free long-range blocks. Delsarte's LP (codes) and Cohn–Elkies
  (packings) also impose a sign condition: the distance distribution is nonnegative / the
  auxiliary function is ≤ 0 beyond the exclusion radius. Analogue: every long-range block must be
  the moment matrix of a genuine joint distribution of two sites' states (known one-site
  marginals, nonnegative joint probabilities). `search/pd_delsarte.py` (cutting planes; the cut
  comes from the dual of the completion problem, including the marginal constraints): the optimal
  3×3 period-2 pseudo-measure still completes on a 6×6 box (site features): no cut, 16/31.
* **Packing analogy: how degenerate is the optimum?** Fourier bounds are sharp where the optimum
  is unique (E8, Leech) and not sharp in dimension 3, where FCC/HCP stackings give subextensive
  degeneracy (Hales needed local case analysis). `search/sl_degeneracy.py`: density-1/2 still
  lifes on the cylinder ℤ/w × ℤ are the cycles of the tight subgraph of the row-pair transfer
  graph; their number grows like ρ_w^L with ρ_w = φ, 1, φ, √3, φ, √3, 1.881, 1.795, 2.131 for
  w = 2..10, log ρ_w / w ≈ 0.08, 0.078, 0.079, 0.065, 0.076 for w = 6..10. If this persists, the
  density-1/2 still lifes have positive entropy per cell — far more degenerate than the Kepler
  optimum — and any sharp two-point Fourier bound would need its auxiliary function to vanish on
  the spectral supports of all of them. Local (Hales-type) certificates are the natural tool,
  and they are sharp here (Elkies 3×3, period 3, period vectors).

* **Packing / Fourier exploration (2026-10-31, user request).** Findings:
  1. *Delsarte analogue does not replace window size.* PD + sign condition (genuine long-range pair
     distributions, `search/pd_delsarte.py`, `search/pd_delsarte_still.py`) gives no cut for the
     period-2 3×3 pseudo-measure (site features, 6×6 box) and none for still lifes on 3×2 / 4×2
     windows (LP 2/3; site features on 6×6, domino features on 5×5), although 3×3 gives 1/2.
     Reason: Delsarte-type bounds bite when the exclusion rule is a pair condition (packing);
     Life's rule is a 10-cell condition invisible to low-order pair statistics.
  2. *The densest still lifes have positive entropy (proved).* Tiles A = `.o.oo.o/.o..o.o/.oo.o.o/
     .o..o.o`, B = `.o.oo.o/.o.o..o/.o.o.oo/.o.o..o` (4×7, density 1/2, found by SAT,
     `search/sl_tiles.py`): every arrangement is a still life (all 16 arrangements of a 2×2 block on
     the 8×14 torus checked; 200 random arrangements re-checked). Entropy ≥ ln 2 / 28 ≈ 0.0248 per
     cell. Cylinder transfer matrices (`search/sl_degeneracy.py`) give ρ_w = φ, 1, φ, √3, φ, √3,
     1.881, 1.795, 2.131, 2.121 (w = 2..11), (ln ρ_w)/w ≈ 0.065–0.08 for w = 6..11. Paper:
     `prop:entropy`, `fig:tiles` (`paper/figures/make_tiles_fig.py`).
  3. *Consequence: Fourier positivity is slack at the optimum.* Random A/B arrangements have an
     absolutely continuous spectral part with density |D̂(ξ)|²/112 > 0 a.e. (D = A − B), so for
     every nonzero summable PD kernel K, Σ K(v)C(v) − K̂(0)m² > 0 on configurations of density 1/2:
     no exact (value-1/2) proof for any family containing the still lifes can use spatial
     positive-definiteness essentially. Local certificates are tight on all of them (Elkies 3×3).
     Contrast: E8/Leech unique optimum (Cohn–Elkies sharp); Kepler stacking degeneracy
     (subextensive; Cohn–Elkies not sharp, Hales local); Life: positive entropy.
  4. *Temporal Fourier is compatible with sharpness.* The optimizers are static (temporal spectrum
     at 0); activity = ∫ 2(1 − cos 2πω) dS(ω); period p ⇔ temporal spectrum in (1/p)ℤ. E1 and the
     period-3 activity theorem are temporal-spectrum penalties; period 2 is the question of the
     weight at ω = 1/2. Next idea: a "temporal Delsarte" family — certify density ≤ 1/2 + Σ_ω κ(ω)
     S(ω) for oscillators whose temporal spectrum avoids a neighbourhood of 1/2 (odd periods
     p with windows growing like p).
* **Temporal Delsarte bounds for odd periods (2026-10-31, user request; LP level, not Lean).**
  `search/pk_delsarte.py`: smallest λ with density ≤ 1/2 + λ·(temporal penalty) for period-p
  oscillators, certified (floating point, smoothing error ≈ 1.5·10⁻⁴) by the time-structured
  period-p LP on 3×3 blocks; penalties: activity (weight 2(1 − cos 2πω), all frequencies), S_near
  (spectral mass at ±(p−1)/(2p), the frequencies nearest 1/2; layer graph augmented by the
  origin's last (p−3)/2 states), S_1 (±1/p, farthest from 1/2). `search/pk_spectrum.py`: expected
  temporal spectrum of the optimal (entropy-regularized) pseudo-orbits.
  - p = 3: density + activity/25 ≤ 1/2 (λ_act ≈ −0.040; the Lean certificate in progress has 1/400:
    a dedicated exact solve could improve it ~10–16×, but the GPU objective is the time-averaged
    flip and `SCertX` uses a single-time flip — follow-up).
  - Activity coefficient λ_act: p = 3: −0.040; p = 5: 0.0217; p = 7: 0.0385; p = 9: 0.0463
    (bracket [0.0459, 0.0467]); all periods (E1): 1/20. Odd periods approach the period-2 value.
  - p = 5, single frequencies: S_near (±2/5) needs λ ≈ 0.080–0.085 (activity charges 0.0785 there
    plus 0.030 at ±1/5); S_1 (±1/5) needs λ ≈ 0.50–0.525, about six times more. The bound lives at
    the frequency nearest 1/2. In the paper: `sec:period3`, paragraph "Temporal spectra".
  - Optimal pseudo-orbits: p = 3 static (activity 0); p = 5: 80.5% of the non-zero temporal
    spectral mass at ±2/5; p = 7: 76.3% at ±3/7. The excess sits at the frequency nearest 1/2.
  - Number theory: a 0/1 sequence of prime period p with one vanishing non-zero Fourier coefficient
    is constant (Φ_p irreducible: vanishing 0/1 sums of p-th roots of unity are empty or complete),
    so for prime p any single-frequency penalty reduces to still lifes at large λ; for p = 3^a a
    coefficient coprime to p vanishes only for period p/3 per cell (de Bruijn, Lam–Leung), so the
    near-1/2 penalty reduces p = 9 to period 3 (certified on 3×3); for p = 15 it does not exclude
    period 5 (frequencies 3k/15), so composite periods need weights at the near-1/2 frequency of
    every uncertified divisor. On 3×3 blocks the certified periods are 1 and 3.
  - E5 domino-feature Delsarte test on the 3×3 period-2 window: timed out (SCS, 16 monomials,
    5×5 box) before the first round — incomplete.
* **E7 complete for k ≤ 2 (verified).** All 8 non-primitive certificates built (32 prefix modules,
  ≈ 3 min and 8 GB each); `GolDensity/SpaceTimeEven.lean`: `oscillator_density_le_half_of_translate`
  and `st_translate_density_sup`, standard axioms. Integrated (imports, print_axioms, Main, README,
  paper `thm:spacetime`, abstract, Lean table).
* **E8: period-3 activity verified (2026-10-31).** `oscillator_density_add_activity_period3`
  (`GolDensity/Period3Act.lean`, 64 modules, ≈ 25 CPU-h): for period 3, density + activity/400 ≤ 1/2.
  Integrated (GolDensity.lean, print_axioms, README, Main, paper). Full `lake build GolDensity`
  passes; all 55 audited theorems depend only on propext, Classical.choice, Quot.sound.
* **Build:** `LEAN_NUM_THREADS=k lake build` caps lake at k concurrent Lean processes (tested), so a
  clean build fits in 64 GB with k = 3 (≈ 56 CPU-h, ≈ 19 h wall). README and paper updated; the
  old "7 min" figure predated the large certificates.
* **Fixed periods have no gap (paper remark).** The period-p LP values converge to the maximal
  density of period-p oscillators itself, by the ergodic decomposition and the pointwise ergodic
  theorem; the period-p case is certifiable iff some finite window attains 1/2.
* **Repository (2026-10-31).** `git init`, initial commit, annotated tag `v0.1.0` (state before the
  period-2 work below). `.gitignore` excludes `.lake/`, `scratch/`, `background/` (third-party
  PDF), compiled search binaries, large `.npy` LP solutions and LaTeX build products.
* **Period 2, new ideas (2026-10-31).** See the section "Period 2: new ideas". Verified
  `period2_no_activity_bound` (`GolDensity/Period2Sharp.lean`, standard axioms; integrated in
  GolDensity.lean, print_axioms, Main, README, paper `sec:period2`, abstract, Lean table). Rotor
  split for Elkies' degree theorem refuted by SAT (`search/p2_split.py`, `search/torus/p2dump.c`).
* **Thin-window proof completed (2026-11-01).** `prop:thin` now has a full proof in the paper
  (monotonicity, vertical Markov extension, weak limit, gluing, vertical invariance of the glued
  measure, time symmetrization), refereed independently. Remarks: the proof works for every
  period p; it does not give c*; limit points of optimal thin pseudo-measures are marginals of
  maximizing measures. New GPU values: period 2, 3×8/3×3 ≤ 0.505939 and 3×7/3×4 ≤ 0.506246; all
  periods, thin 3×6/3×3 ≤ 0.509147 and 3×6/3×4 ≤ 0.507951 (this corrects the earlier note that
  all-period thin shapes are weaker). The paper's "×0.73 per row" claim is replaced by the data and
  a caveat on GPU looseness. The Lean theorem table is now an `xltabular` (it overflowed its page).
* **Thin-window theorem verified in Lean (2026-11-01).** `GolDensity/ThinWindow.lean` (1179 lines,
  standard axioms): `Thin.c2thin_antitone`, `Thin.cstar2_le_c2thin`, `Thin.tendsto_c2thin`
  (`c2thin n → cstar2`). `c2thin n` is the LP on the 3 × (n+1) pair window without partial
  constraints, with the objective at the bottom cell of the middle column. `cstar2` is the sup of
  `∫ (A 0 + B 0)/2` over shift-invariant probability measures on pairs with life A = B, life B = A.
  The proof avoids Kolmogorov extension and disintegration (Krylov–Bogolyubov):
  - glue near-optimal 3-column laws into (L+2)² boxes by a finite column Markov chain;
  - average over the L² interior translations (finite sums of Dirac masses);
  - take a cluster point via Mathlib's `CompactSpace (ProbabilityMeasure Ω)` (Prokhorov file);
  - invariance follows from the O(1/L) estimate plus `ext_of_forall_integral_eq_of_IsFiniteMeasure`;
  - support on period-2 orbits follows from a continuous rule-violation indicator.
* **All-periods bound 0.5089 (in progress).** The thin window lower 3×6 / upper 3×3 (27 cells,
  10 668 776 patterns) was solved by the CPU torch solver (`DEVICE=cpu ext/st_shape_gpu.py 6 3`,
  0.509133 in 9 min; the GPU run was killed by macOS "Impacting Interactivity").
  `search/stthin_cert.py`: trust-region interior point gives LP 0.5088827, rounding to 10⁻⁶ gives
  an exact max of 0.508885. Certified value 508900/10⁶ = 0.5089, with slack-aware compression
  811K → 506K leaves; the 11.4 MB of data is split into 5 chained modules of 2.5 MB (85 s and
  10.7 GB each). There are 64 prefix modules, each about 20 CPU-min and 11.4 GB, so about
  21 CPU-h in total. `GolDensity/BoundG3.lean`: `oscillator_density_le_5089`. Lean build running.
* **Glue across heights** (`search/p2_glue_gpu.py`, softmax of the smoothed dual at β = 10⁴;
  calibrated on 4×3, where it reproduces the exact 3×4 split):
  - 3×5: genuine 49% (static 14% at 0.538, mixed 35% at 0.384), glue 51% (mixed, 0.586);
  - the roles flip relative to 3×3 and 3×4, where the glue is sparse;
  - caveat: the known genuine set covers only 0.02% of 3×5 patterns. But `search/p2_extend_sat.py`
    finds none of the 60 heaviest glue patterns (16% of the mass, mostly with a live centre in both
    phases) in any period-2 orbit of density exactly 1/2 on a twisted torus with N ≤ 48 cells (no
    timeouts; the same encoding finds genuine patterns at N = 24–32), so the glue is real. The 24
    heaviest (8.6% of the mass) also occur in none on tori with 49 ≤ N ≤ 64 (no timeouts; about
    5 minutes per pattern; `NMIN=49 NMAX=64 TOPN=24`, `search/logs/p2_extend_35_64.log`).
* 3×6 (softmax, less reliable: E_π density 0.506866 exceeds max v 0.506704, so π is only roughly
  consistent; the known genuine set covers 3 122 of 1.5·10⁸ patterns): genuine 7%, glue 93% at
  0.507, no static windows. The genuine share falls with the height: 82% → 77% → 49% → 7%.
* **Which oscillators supply the fake solutions** (`search/p2_pieces.py`, `p2_pieces_gpu.py`).
  - 3×3: 32% from the oscillator on ⟨(5,0),(2,4)⟩ (N = 20, rotor 2/5) and 30% from the one on
    ⟨(5,0),(2,5)⟩ (N = 25, rotor 7/25).
  - 4×3: the N = 25 oscillator carries 35%, the N = 20 one 12%, plus ⟨(12,0),(5,2)⟩ 9%,
    ⟨(14,0),(4,2)⟩ 5% (the non-splittable one) and ⟨(16,0),(7,2)⟩ 2%.
  - 3×5: the N = 25 oscillator carries 15%, the others 3–4% each.
  - So the obstruction is organised around a handful of small oscillators that mix rotor and
    stator. A structural argument could start from the N = 25 oscillator: what must surround its
    dense windows?
* **The 3×3 obstruction is exactly two oscillators** (`search/p2_forbid.py`). Forbid the 328 mixed
  3×3 window patterns of the oscillators on ⟨(5,0),(2,5)⟩ (N = 25) and ⟨(5,0),(2,4)⟩ (N = 20), out
  of 44 919 admissible: the 3×3 period-2 LP value drops from 16/31 to exactly 1/2 (exact rational
  certificate, `EXACT=1`, `logs/p2_forbid_33_exact.pkl`, exact integer check). Forbidding one of
  them alone gives 0.5025 or 0.5017. This is not a relaxation (these are genuine density-1/2
  orbits), but it proves a theorem of a new kind: every period-2 oscillator whose 3×3 windows avoid
  these 328 patterns has density ≤ 1/2. A Lean version would need a "forbidden pattern" constraint
  kind in the checker. Proof strategy suggested: discharging plus "dangerous configurations"
  (as in the four-colour theorem) — certify 1/2 away from windows of a finite list of small
  oscillators, and analyse the neighbourhoods of those windows separately on larger windows.
* **VERIFIED: `period2_density_le_half_of_avoid` (`GolDensity/Period2Forbid.lean`, standard axioms).**
  A period-2 oscillator none of whose 3×3 pair windows (`p2win x v t`) is in `p2forbidden` (the
  328 mixed windows of the oscillators on ⟨(5,0),(2,5)⟩ and ⟨(5,0),(2,4)⟩) has density ≤ 1/2.
  - The certificate (`search/p2forbid_cert.py`) is a GCert on the 18-cell pair window: the exact
    rational tables (den 1.2·10⁹), a time transfer for the phase average, and an extra factor of
    −M on the forbidden patterns (M = 9.79·den).
  - New general lemma `GCert.period2_density_le_of_extra`: a GCert with life/lifeBack constraints
    and nonnegative extra terms bounds period-2 densities.
  - `VTree.mem_nzPaths`: a nonzero tree value means the window is a listed path.
  - Kernel cost: 2 prefix modules, about 5 CPU-min.
* **4×3 obstruction: five oscillators** (`p2_forbid.py 4 3`). Forbidding the mixed 4×3 windows of
  orbits 212 + 92 (450 patterns) gives 0.500832 (from 88/171). Adding 164, 384 and 436 (634 of
  679 842 patterns) gives 0.500000 (IPM). So at each window size a short list of small oscillators
  carries the whole excess, and the list grows with the window. 3×5 is being tested with the
  smoothed solver (`p2_forbid_gpu.py`).
* **3×5: the oscillator list no longer suffices** (`p2_forbid_gpu.py`, smoothed dual on the CPU,
  upper bounds; unrestricted 0.509263):
  - forbidding orbits 212, 92, 164, 384, 436 (740 patterns) gives 0.505436;
  - adding 366 and 80 gives 0.504527;
  - forbidding the mixed windows of all 575 period-2 cycles on tori ≤ 32 cells still gives 0.504341.

  So from 3×5 on, the excess can apparently be built from still-life pieces and glue alone
  (consistent with the dense glue). The finite-list picture holds at 3×3 (proved) and 4×3, not
  beyond. Next: what is the 3×5 glue made of (rotor-rich, live centre)? Do glue patterns cluster into
  a few "fake oscillators", i.e. cycles of the 3×5 de Bruijn graph that are not genuine strips?
* 3×5 glue structure: the heaviest glue pattern is a full-height window of the height-5 wall of the
  16/31 tight patterns (paper fig:wall; phase 2 = phase 1 reflected, middle row constant). But the
  300 heaviest glue patterns fall into 45 classes up to symmetry, and windows of that wall carry
  only 3.5% of the mass, so the glue is varied.
* **VERIFIED, stronger form: `period2_density_le_half_add_forbidden`.** Every period-2 oscillator has
  density ≤ 1/2 + 10·φ, where φ is the fraction of its 3×3 pair windows (both phase orders) that lie
  in `p2forbidden`. The penalty is M = 10·den (9.79·den is needed). New general lemma
  `GCert.period2_density_le_add_bad`. The avoid theorem is the case φ = 0. This is a stability
  theorem like the activity one: excess density needs windows of the two oscillators, in proportion.
* **VERIFIED: `period2_density_le_half_add_forbidden43` (`GolDensity/Period2Forbid43.lean`, standard
  axioms).** The 4×3 analogue: every period-2 oscillator has density ≤ 1/2 + 19·φ₄₃, where φ₄₃ is
  the fraction of its 4×3 pair windows among the 634 mixed windows of the oscillators 212, 92, 164,
  384 and 436 (tori ⟨(5,0),(2,5)⟩, ⟨(5,0),(2,4)⟩, ⟨(12,0),(5,2)⟩, ⟨(14,0),(4,2)⟩, ⟨(16,0),(7,2)⟩).
  Generated by `search/p2forbid_cert.py ../GolDensity/Certs 9 16 4 3 212,92,164,384,436` (exact
  certificate, data trees split into 581 subtree definitions) and `search/make_p2forbid_lean.py
  4 3 19 ...`. Kernel cost: 16 prefix modules, ≈ 3.6 CPU-h at ≈ 15–16 GB each.
* **The excess needs glue** (`search/p2_genuine_only.py`, `EXACT=1`). Restrict the period-2 LP to
  static windows, complementary windows and windows that occur in a density-1/2 orbit on a torus
  with ≤ 32 cells (i.e. remove the non-genuine mixed windows): the value is exactly 1/2 on 3×3
  (951 patterns), 3×4 (2 138) and 3×5 (6 914; only the candidates are enumerated, since 2^30
  patterns do not fit in memory), each with an exact rational certificate
  (`logs/p2_noglue_{33,34,35}_exact.pkl`; the 3×5 one is 214 MB and not committed). Genuine pieces
  alone never beat 1/2. On 3×3 this survives adding the windows of every density-1/2 orbit on the
  cylinders of width ≤ 6 (1 095 allowed patterns, value 1/2 by IPM; `CYL=2,3,4,5,6`,
  `logs/p2_genuine_only_33_cyl6.log`). With the forbidden-window results: on 3×3 and 4×3 the excess needs both
  glue and the mixed windows of a few oscillators; on 3×5 static pieces plus glue suffice (0.5043
  with all 575 orbits' mixed windows removed). A Lean version would be a stability theorem
  "density ≤ 1/2 + K·(fraction of windows outside an explicit list)", with the allowed list
  (951 patterns on 3×3) in the extra tree instead of the forbidden one.
* **G2 extendability: no effect on 3×3** (`search/p2_extend_prune.py 3 3 5`). Of the 44 919 admissible
  3×3 pair patterns, 39 457 extend to radius 1 (5×5 box), 37 473 to radius 2, and 37 393 to radius
  4 and 5 (13×13 box). The LP value stays exactly 16/31 at every radius: every pattern the fake
  solutions use, glue included, occurs in real period-2 histories on 13×13 boxes. So the glue is
  not "impossible"; it is real local structure that occurs in no density-1/2 orbit.
* **Glue seeds do not carry the excess** (`search/p2_seed_lp.py 3 3 3x1,2x2,3x2`). The known
  density-1/2 orbits use only 52 of the 64 admissible 3×1 pair patterns, 146 of 256 2×2 ones and
  474 of 2 993 3×2 ones. Removing every 3×3 pattern that contains a non-genuine 3×1 or 2×2
  sub-pattern leaves the LP at exactly 16/31; removing those with a non-genuine 3×2 (or 2×3) one
  leaves 0.512821. So fake solutions can look genuine on every smaller sub-rectangle and fail only
  at the full window: the optimal face is large (the maximal-support optimum has 82% of its glue
  mass on depth-1 patterns, but other optima avoid them), and the dangerous configurations are not
  tiny seeds.
* **G1 seams: glue is not mainly a seam** (`search/p2_glue_depth.py`). Depth of a glue pattern = the
  largest h such that all its slices of h consecutive rows are genuine. Glue mass by depth: 3×3
  (exact optimum) 82% depth 1, 18% depth 2; 3×4 (exact) 43% / 32% / 25% at depths 1/2/3; 3×5 (top
  300, 43% of the glue) 29% / 21% / 21% / 29% at depths 1–4. Seams between two genuine slabs
  (depth l−1) carry only a quarter of the glue; the rest is non-genuine already on thinner slices,
  at every height and evenly spread over the vertical positions.
* **G3 cost: glue is a localized defect of small, bounded cost.**
  - Boxes (`search/p2_glue_cost.py 3 3 4`, stopped at r = 3): with a free boundary the box optimum
    has density 0.64–0.67, so every fixed centre pattern costs cells. The mean cost (cells, both
    phases) of genuine vs glue patterns was 2.68 / 2.82 (r = 1), 4.26 / 4.94 (r = 2) and
    3.26 / 5.53 (r = 3); glue never below 4 cells at r ≥ 2, some genuine patterns at 0. The
    boundary confounds this measure.
  - Tori, the clean measure (`search/p2_glue_torus.py 3 3 36`): deficit = N − (largest number of
    live cells, both phases, of a period-2 orbit on a torus with N cells containing the pattern).
    Genuine patterns reach 0. Of the 68 glue patterns of the 3×3 optimum, 32 reach deficit 1
    (N = 25, 33, 35: density 0.48–0.49) and 20 reach 2; 16 have no orbit within deficit 6 on tori
    up to 36 cells. The deficit does not grow with N. So a single glue window costs about one live
    cell: glue is a localized defect, not a propagating one, and the dangerous-configurations
    problem is how glue windows cluster (the fake solutions use them at 18% of all windows).
  - Next (G4): is glue *locally improvable*? If, for every boundary, the best filling of a ball
    around a glue window is strictly denser without it, then a density-maximizing invariant
    measure (one exists by compactness) gives glue frequency 0, and the glue-free certificate
    (value exactly 1/2) bounds it: a non-LP route to the period-2 conjecture, because
    "every boundary has a better filling" is a ∀∃ statement that window LPs cannot express.
    First test: in the densest torus orbits containing each glue pattern, unfolded to the plane,
    can one occurrence's ball be refilled with more live cells, everything else fixed?
* **G4 local improvement: the simple surgery lemma fails** (`search/p2_glue_improve.py 3 3 30 3`).
  For the 52 glue patterns with an orbit of deficit ≤ 6 on tori with ≤ 30 cells, take the densest
  such orbit, unfold it, and refill the ball around the glue occurrence (interior 5×5, 7×7, 9×9;
  two rings fixed, so every refill is a valid surgery). Strictly improvable: 8, 12, 12 of 52; in
  the other 40 the occurrence is locally optimal even in the 9×9 ball (e.g. the deficit-1 orbits on
  the 5×5 torus ⟨(5,0),(0,5)⟩, density 0.48), and every best refill keeps a glue window at the
  origin. So "glue is strictly suboptimal for every boundary" is false up to radius 3: in a
  slightly sparse environment glue is locally optimal. A surgery argument would have to use the
  density of the environment (only boundaries of dense configurations matter for a counterexample),
  and local optimality alone does not exclude glue from maximizing measures.
* **G6: glue in the translation families is exact, and it always costs density**
  (`search/p2_glue_family.py A,B`, logs `p2_glue_family_*.log`). For a primitive (a, b) a
  configuration invariant under (a, b) is a word along d = b i − a j, Life acts on it as a 1-D rule
  with neighbours at b di − a dj (with multiplicity: for (2, 1) two neighbours coincide), and every
  3×3 pair window, in either phase order, is a function of one de Bruijn edge. So density and glue
  frequency of periodic histories are cycle means, and the real-side trade-off is an exact
  max-mean / min-ratio cycle problem (Bellman–Ford positive cycles + Dinkelbach; no LP, no torus
  bound). Edges whose window breaks a partial constraint lie on no cycle and are dropped.

  | family | max density | glue at density 1/2 | densest all-glue history | κ* (density ≤ 1/2 − κ* φ_glue) |
  |---|---|---|---|---|
  | (2, 1) | 1/2 | none | 3/7 (period 14) | 1/14 |
  | (3, 1) | 1/2 | none | 12/25 (period 25) | 1/50 |
  | (4, 1) | 1/2 | none | 6/13 (period 39) | 1/56 (cycle of length 58, glue 28/29) |
  | (3, 2) | 1/2 | none | 11/24 (period 24) | 1/26 |
  | (5, 1) | 1/2 | none | 5/11 (period 22) | 1/44 (cycle of length 112, glue 11/14) |
  | (1, 1) | 1/3 (period 2) | no glue on any cycle | — | — |

  In every family the density-1/2 histories (of any period) use only allowed windows, so the
  genuine set from tori ≤ 32 is complete there, and glue costs density *linearly*: the upper
  envelope of (glue frequency, density) runs straight from (0, 1/2) to a nearly pure glue phase,
  so mixing glue into genuine structure never pays. This is the opposite of the 3×3 relaxation,
  where glue gains up to φ/4 through the glue/genuine interface. The (3, 1) all-glue history of
  period 25 (one live cell short over 50 windows) is the deficit-1 glue orbit on N = 25 of G3.
* **The cheapest fake solution's glue: absent from families and small tori, costs 2 cells later**
  (`p2_vertex_in_families.log`, `p2_glue_torus_33_vertex*.log`, `p2_vertex_glue_real*.log`). Of the
  150 patterns of the 20/39 vertex, 130 of the 142 non-glue patterns (87% of the mass) occur in
  (5, 1)-family histories; none of its 8 glue windows (mass 2/39) occurs in any family history
  (which use about 9 300 other glue windows), and none occurs in any period-2 orbit on a torus with
  ≤ 36 cells at any density, although each extends to the centre of a 23×23 pair window obeying
  Life in both phases. All 8 first occur at N = 40 (deficit 4); the smallest deficit is 3 at
  N = 45, 47, 49, 51 and 2 at N = 48, 50, 52 (`p2_glue_torus.py 3 3 52` with `VERTEX=1`). So they
  are real but need tori of ≥ 40 cells, and cost about 2 live cells per occurrence (ordinary glue:
  1–2 cells from N ≈ 25). The fake structure = real (5, 1)-type genuine pieces + glue windows that
  are locally consistent but cost bounded density in every completion found. The densest N = 48
  orbits containing one (on ⟨(8,0),(4,6)⟩ and ⟨(12,0),(6,4)⟩) are a 4-cell rotor in a still-life
  background.
* **Fake glue does not cluster: each occurrence costs at least one live cell**
  (`p2_glue_cluster.py 3 3 52` with `FAKE=1 NS=40,...,52 DMAX=6`, `logs/p2_glue_cluster_33_fake.log`;
  all 998 tori with 40 ≤ N ≤ 52, every count exact). For each deficit d ≤ 6, the largest number of
  windows equal to one of the 8 glue patterns of the 20/39 vertex in a period-2 orbit. The 8
  patterns are closed under the phase swap, so fake windows come in pairs (one occurrence = one
  position, both phase orders).
  - One occurrence: smallest deficit 2 (N = 48, 50, 52), 3 (N = 45, 47, 49, 51), 4 (N = 40, 46);
    none within deficit 6 for N = 41–44.
  - Two occurrences: deficit 4 (N = 40, ⟨(5,0),(0,8)⟩), 6 (N = 48, 50 on several lattices), and 2
    on the 5×10 torus (N = 50). That orbit is invariant under the glide reflection
    (i, j) ↦ (3 − i, j + 5), which exchanges the two occurrences: on the quotient Klein bottle
    (25 cells, not among the tori searched) it is one occurrence at deficit 1. Its two phases are
    mirror images, x_t(i, −j) = x_{t+1}(i, j).
  - Never more than two occurrences up to deficit 6, and always m ≤ 2d fake windows at deficit d.
  So the costs add up (superadditively on most lattices): every orbit found has density
  ≤ 1/2 − φ_fake/2, while the 3×3 relaxation credits the same windows with +φ/4. The vertex is
  fake because it spreads its glue at frequency 2/39 for free; in real orbits every occurrence
  costs a cell. Solver note: anchor one counted window at the origin (translations and the time
  shift act transitively on the 2N windows); plain existence at deficit ≤ d is the max-density
  problem on the torus and much harder for SAT.
* **3×4: the cheapest fake solutions glue the five 4×3 oscillators; their glue is real and lines
  domain walls** (`p2_glue_vertex.py 3 4 0.07`, `p2_glue_torus.py 3 4 52` with `VERTEX=1`,
  `p2_glue_cluster.py 3 4 52` with `FAKE=1 NMIN=30`; logs `p2_glue_vertex_34.log`,
  `p2_glue_torus_34_vertex.log`, `p2_glue_cluster_34_fake.log`).
  - Fake solutions: on the last linear piece below λ* = 3/40 (IPM at λ = 0.07, maximal support)
    every optimum has density 58/113 and glue frequency 20/113 (210 patterns). Mass: genuine mixed
    windows 65%, all from the five oscillators of `period2_density_le_half_add_forbidden43` (212:
    32%, 164: 12%, 92: 11%, 384: 7%, 436: 4%); static 17%; glue 18% on 40 windows of weight 1/226
    each (5 classes of 8 under the phase swap and the two mirrors).
  - All 40 glue windows are real and cheaper than the 3×3 ones: first on N = 30; smallest deficit
    1 (16 windows, N = 33, 37), 2, 3 and 4 (8 each).
  - They cluster (all tori 30 ≤ N ≤ 52, deficit ≤ 6, exact): deficit 1 allows 8 fake windows
    (N = 33, 37) and deficit 2 allows 16 on ⟨(6,0),(3,7)⟩ (N = 42). The smallest cost found is
    1/8 cell per fake window.
  - The mechanism is a domain wall (`logs/p2_glue_cluster_34_fake_walls.log`, `AS=6`). On
    ⟨(6,0),(s,b)⟩ with b = 7, …, 14 (N ≤ 84) deficit 2 allows 8 fake windows for every s (exact for
    b ≤ 13, a lower bound on four lattices with b = 14; 16 on ⟨(6,0),(3,7)⟩), and deficit 4 allows
    16 (two walls) on ⟨(6,0),(1,12)⟩ and ⟨(6,0),(5,12)⟩. The orbit is
    the vertical-stripe still life with one horizontal wall, two rows thick, that oscillates with
    period 2 (phase 1 = phase 0 mirrored); per 6 columns the wall costs 2 cells and carries 8 fake
    windows. Walls b rows apart give density 1/2 − φ_fake/4 for every b.
  So glue still costs density in every orbit found, but less per occurrence as the window grows
  (3×3: at least a cell; 3×4: 1/4 cell along a wall, 1/8 on special small tori), and occurrences
  share the cost along 1-D defects. The dangerous configurations on 3×4 are walls between stripe
  domains, line defects whose cost is proportional to their length. A charging argument has to
  transport the deficit along the wall (non-local in one direction only). Walls invariant under
  (6, 0) live on the width-6 cylinder, where the transfer method of `p2_critical.py` applies.
* **Cylinders: the exact cost of glue for vertical period w ≤ 6** (`search/p2_glue_cylinder.py`,
  logs `p2_glue_cylinder_*.log`). A period-2 history of vertical period w is a walk in the
  column-pair graph of `strip/strip2.py` (24 million edges for w = 6); each step adds one column, so
  density and glue frequency are cycle means and, as in G6, the trade-off is exact (Bellman–Ford +
  Dinkelbach, integer arithmetic; edges outside strongly connected components dropped).
  - 3×4 fake glue (the 40 windows above), wall orientation (4-cell side along the walk, steps =
    pairs of edges): none on w = 4; **κ* = 1/8 for w = 5 and w = 6**, attained by cycles of length
    14 (w = 6: the N = 42 orbit ⟨(6,0),(3,7)⟩, density 10/21, glue 4/21). Other orientation: 3/4
    (w = 5), 1/4 (w = 6). So every history on a cylinder of width ≤ 6 has density
    ≤ 1/2 − φ_fake/8, exactly, and no fake glue at density 1/2.
  - 3×3 glue: with the torus-only allowed set, w = 5 has density-1/2 histories with glue frequency
    2/5 (κ* = 0): the w = 5 critical graph has positive entropy, and some of its edges lie only on
    cycles too long for tori ≤ 32. With the windows of all density-1/2 cylinder orbits w ≤ 6 added
    (1 095 allowed): **κ* = 1/24, 1/58, 1/42 for w = 4, 5, 6**, attained by nearly pure glue
    histories (glue frequency 1, 29/35, 1), as in the families.
  - Bug found on the way: `p2_critical.cyl_patterns` decided whether to transpose by comparing
    window shapes, so square windows got only 4 of their 8 orientations (closure 764 against 532
    codes for w = 5). Fixed; every earlier conclusion that used it was rerun and stands
    (coboundary consistency on 3×3, 4×4, 5×5; the 3×3 glue mass split).
* **Walls between ground states have no surface tension; the currency is the glue window**
  (`search/p2_walls.py cyl 4 5 6`, `fam 2,1 3,1 3,2 4,1 5,1`; `logs/p2_walls_{cyl,fam}.log`). With
  the heaviest-walk potential h, reduced costs r = m − wt − h(u) + h(v) ≥ 0 (m = w on the cylinder,
  1 in a family) vanish exactly on tight edges; the components of the critical graph are the
  ground states (density-1/2 histories), and a wall from C to C′ costs at least the shortest path
  in r (reverse Dijkstra from each component; the potential terms cancel on every cycle).
  - Many transitions are free one way (D(C, C′) = 0): a history can pass from a positive-entropy
    component into a periodic one at no cost and pays only on the way back.
  - The cheapest pair of walls costs **1 cell-phase in every family** ((2,1), (3,1), (3,2), (4,1),
    (5,1)) and 2, 1, 2 on the cylinders w = 4, 5, 6, whatever the wall length: per unit length
    1/(2|(a, b)|) and 1/(2w)–1/w, falling with the period. So walls are not costly in proportion to
    their length; a free interface carries only windows of density-1/2 histories, and the cost
    sits at a few points. The 3×4 fake walls are costly per unit length only because their fake
    windows repeat along them. A Peierls-type argument has to charge glue windows, not wall length,
    i.e. it is the stability bound density ≤ 1/2 − κ φ_glue itself.
* **The κ* minimizers are glue crystals** (`search/p2_kappa_glue.py`, `logs/p2_kappa_glue_33.log`).
  With the allowed set extended by all density-1/2 cylinder windows (w ≤ 6) the family values are
  unchanged and the cylinder values are 1/24, 1/58, 1/42. Every minimizer is a periodic ordered
  phase made almost entirely of glue windows and short of density 1/2 by one or two cell-phases
  per period: (2,1) period 14, density 3/7, all glue; (3,1) period 25, 12/25 (the deficit-1 glue
  orbit on 25 cells of G3); (3,2) period 34, 8/17; (4,1) period 58, 14/29, glue on 28/29;
  (5,1) period 112, 27/56; cylinder w = 5 period 70, 17/35, glue 29/35. 440 distinct glue windows
  in all (`logs/p2_kappa_glue_33.npy`). Smallest deficit of a period-2 orbit containing each, on
  all tori with N ≤ 52 (`p2_glue_torus.py 3 3 52` with `PATS=`, `logs/p2_kappa_glue_33_torus.log`,
  1 h on 10 cores): 0 for 28 windows (all on 36-cell tori, just beyond the exhaustive enumeration),
  1 for 196, 2 for 200, 4 for 4, more than 6 for 12. So 28 of them were genuine after all, and the
  allowed set has to be closed (next entry).
* **Closing the allowed set under the κ* minimizers** (`search/p2_genuine_closure.py 52`,
  `logs/p2_genuine_closure_33.log`, 2 h on 11 cores). Iterate: κ* minimizers of the five families
  and the cylinders w ≤ 6 → look for density-1/2 orbits containing their glue windows on the tori
  with 33 ≤ N ≤ 52 (smallest first) → add every window of every orbit found, closed under the 16
  symmetries. Iteration 1: the 28 windows above, from orbits on 36-cell tori, bring 96 new allowed
  windows (1 095 → 1 191; `logs/p2_extra_allowed_33.npy`). Iteration 2: κ* rises for (4,1)
  1/56 → 1/48, (5,1) 1/44 → 1/42 and w = 5 1/58 → 1/44, and none of the 446 glue windows of the
  new minimizers occurs in a density-1/2 orbit on those tori: **fixed point**. Final κ*:
  (2,1) 1/14, (3,1) 1/50, (3,2) 1/26, (4,1) 1/48, (5,1) 1/42; cylinders w = 4, 5, 6: 1/24, 1/44,
  1/42. The smallest is the (3,1) glue crystal (the deficit-1 orbit on 25 cells). The glue-free 3×3
  LP with the 1 191 allowed windows is still 1/2 (IPM, `EXTRA=`,
  `logs/p2_genuine_only_33_closure.log`). So, relative to tori ≤ 52, real glue costs at least 1/50
  of a cell per window in every family and cylinder computed, and the genuine set closed so far
  never combines into a fake solution on 3×3.
* **The glue-free 3×4 LP stays at 1/2 with the cylinder windows** (`CYL=2,3,4,5,6`,
  `logs/p2_genuine_only_34_cyl6.log`): genuine 3×4 windows 1 186 → 1 436, allowed 2 138 → 2 372,
  value 0.500000. With the 3×3 result, the necessary condition of the glue strategy (the LP
  restricted to all windows of density-1/2 orbits is 1/2) survives every enlargement so far.
* **κ ≥ 1/50 on every torus with at most 40 cells, not only in families**
  (`search/p2_kappa_tori.py`, `logs/p2_kappa_tori.log`; 3×3, closed allowed set of 1 191 windows).
  Three sources, per class of tori up to the grid symmetries. (i) An orbit on a torus whose lattice
  contains v is a history of the v-invariant system, so the exact family/cylinder κ* bounds it:
  every lattice with a primitive vector of |a| + |b| ≤ 6 or a vector (w, 0) with w ≤ 6 is covered
  ((1,0), (1,1) and the cylinders w ≤ 3 carry no glue at all); this covers all tori with N ≤ 13 and
  300 of the 409 classes with 9 ≤ N ≤ 40. (ii) `p2_glue_cluster.py 3 3 40` with `CYL=2,3,4,5,6
  EXTRA=logs/p2_extra_allowed_33.npy DMAX=3 TLIM=120` (`logs/p2_glue_cluster_33_closed.log`, 1.7 h
  on 11 cores): the largest number m of glue windows (of 2N) in an orbit with deficit ≤ d, every
  torus 9 ≤ N ≤ 40, exact for N ≤ 25 and for d ≤ 1 up to N = 27. Deficit 0: m = 0. Deficit 1:
  m = 0 on even N; on odd N = 13 … 27 at most 18, 18, 26, 24, 28, 20, **50**, 24, the 50 being the
  (3,1) crystal on ⟨(25,0),(3,1)⟩ with every window glue. Deficit 2, 3: up to 2N (all-glue orbits
  on 22, 24, 26, 30, 34 cells). Since m ≤ 2N, d ≥ m/50 is automatic for d ≥ 2 when N ≤ 50, so the
  bound needs only d = 0 ⇒ m = 0 and d = 1 ⇒ m ≤ 50. (iii) `KAPPA=50` asks exactly these two
  questions on the 55 classes still open (`TORI=`, `TLIM=600`, `logs/p2_glue_cluster_33_kappa50.log`,
  1.3 h): no counterexample, all decided through N = 36; the 13 classes on 37–40 cells that time
  out are decided with `TLIM=2400` (`logs/p2_glue_cluster_33_kappa50_long.log`, 1.4 h) except
  the d = 0 question on ⟨(39,0),(7,1)⟩ and ⟨(8,0),(4,5)⟩, decided in 33 min each with d = 0 alone
  (`logs/p2_glue_cluster_33_kappa50_d0.log`). So **every period-2 orbit on a torus with N ≤ 40
  has density ≤ 1/2 − φ_glue/50**, with equality only for the crystal: the
  family κ* is the torus κ. Glue does cluster (one missing cell can carry 50 glue windows), but no
  cluster is cheaper than the crystal. By-product: the closed allowed set contains every window of
  every density-1/2 orbit on tori with N ≤ 40 (the exhaustive enumeration stopped at 32).
  **It fails on 41 cells.** `KAPPA=50` on the 109 uncovered classes with 41 ≤ N ≤ 50
  (`logs/p2_glue_cluster_33_kappa50_n50.log`, stopped after 20): ⟨(41,0),(16,1)⟩ has an orbit
  with deficit 1 and 56 glue windows of 82 (the maximum, exact), so d/m = 1/56. Its shortest
  period vector is (−2,5): it is a history of the (5,2) family, whose exact κ* is 1/56 (next
  entry). None of its 56 glue windows occurs in a density-1/2 orbit on a torus with 41 to 52
  cells (`p2_glue_torus.py 3 3 52`, `NMIN=41 DMAX=0 PATS=`), so this glue is real relative to
  those tori. The torus κ is therefore at most 1/56, and the 1/50 above is the value for N ≤ 40.
  **κ ≥ 1/56 on every torus with at most 50 cells** (`p2_kappa_tori.py 3 3 56 50`,
  `logs/p2_kappa_tori_33_56.log`). With (5,2) among the covering families, 136 of the 215 classes
  with 41 ≤ N ≤ 50 are covered; `KAPPA=56` decides the other 79. Run plainly (`TLIM=1200`,
  `logs/p2_glue_cluster_33_kappa56.log`, 8.4 h on 5 cores) it decides only 15; the rest time out,
  mostly on d = 0. **`CUBE=1`** splits each question by the glue pattern at the anchor window
  (43 728 patterns for 3×3, 677 342 for 3×4; one incremental solve each, a few ms):
  ⟨(41,0),(9,1)⟩, open after 20 min, takes 7 min; validated on ⟨(41,0),(16,1)⟩ (yes at K = 50,
  no at K = 56). With `TLIM=3600` (`_cube.log`, 13 h on 6 cores), then `TLIM=10800` and `DMIN=` for
  the questions left (`_cube_d0*.log`, `_cube_d1*.log`, 3.5 h): all decided, no counterexample.
  So **every period-2 orbit on a torus with N ≤ 50 has density ≤ 1/2 − φ_glue/56**, with equality
  for the (5,2) orbit on 41 cells: no cluster is cheaper than the cheapest family crystal that
  fits. By-product: the closed allowed set is complete for density-1/2 orbits on tori with N ≤ 50.
* **Family certificates and equality cases** (`search/p2_kappa_family_cert.py A,B ...`,
  `logs/p2_kappa_family_cert.log`, `logs/p2_kappa_family_cert_r7.log`; the de Bruijn builder of
  `p2_glue_family.py` now works in chunks, so |a| + |b| = 7 fits, at about 25 GB). With the closed
  3×3 set: κ* = 1/14 (2,1), 1/50 (3,1), 1/26 (3,2), 1/48 (4,1), 1/42 (5,1), **1/56 (5,2)**, 1/42
  (4,3), 1/26 (6,1). Each comes with an integer potential h on the de Bruijn states with
  q(1 − wt) − p g + h(u) − h(v) ≥ 0 on every edge (κ* = p/q; checked edge by edge; (3,1): 432
  states, 490 edges, h ∈ [0, 200]). Every minimizer is a glue crystal: (3,1) period 25, all 50
  windows glue; (5,2) period 58, deficit 2, 112 of 116 glue; (6,1) period 26, all glue; (4,3)
  period 37, 42 of 74. Equality (the tight edges' strongly connected components) holds only on
  the crystal (and its mirror image) and on glue-free density-1/2 histories, never on a mixture.
  **Correction (2026-11-04, `p2_crystal_dump.py`):** false for (5,2) and (4,3), where the
  crystal's tight component also contains a glue-free density-1/2 cycle, so alternating walks
  (crystal domains inside a density-1/2 history at zero junction cost) attain κ* too; the
  "mirror image" components of (3,1), (3,2), (4,3) are the crystal with its phases exchanged
  (only the four crystals without a glide have such a second component; in (7,2) it is also the
  mirror image). The article is corrected.
  Junctions (shortest reduced-cost paths, a crystal domain in a density-1/2 history and back):
  6/26 of a cell-phase in (3,2) (in for free, out for 6/26), about 2 cell-phases in (4,1) and
  (5,1), 7 in (2,1); in (3,1) the crystal is not connected to any density-1/2 history at all.
  So the extremal glue is a phase of its own, not a defect inside a density-1/2 phase. The closure
  with all eight families and the cylinders (`FAMILIES=... SEED=`, `logs/p2_genuine_closure_33_r7.log`,
  1 h): none of the 560 minimizer glue windows occurs in a density-1/2 orbit on tori with 33 to 52
  cells, so the 1 191-window set is still closed and the values above stand. For |a| + |b| = 8 the
  brute-force pairing is too large (an edge fixes only 9 of the 17 word positions per phase: about
  10^9 candidate edges, trimmed to some 10^4 states); a builder that extends constrained word pairs
  one symbol at a time would be needed. SAT on periodic histories instead (`p2_family_crystals.py`:
  period P along the word = the P-cell torus {u : b u_x − a u_y ≡ 0 mod P}) reproduces (3,1) at
  P = 25 and (5,2) at P = 41, but for (7,1) with P = 51 … 53 it finds at most 15 glue windows at
  deficit 1 in 10 min each (`logs/p2_family_crystals_71.log`): no substitute beyond 50 cells.
  Periods P ≤ 50 of every family are covered by the torus test above.
* **Families up to |a| + |b| = 9** (`fam_core.c`, `fam_core_dfs.c`, `p2_family_core.py`,
  `p2_kappa_family_cert.py` with `CORE=1`, `p2_glue_vocab.py`; logs `p2_family_core_r8.log`,
  `_r9.log`, `p2_kappa_family_cert_r89.log`, `p2_glue_vocab.log`). Periodic histories only use
  states with a live predecessor and successor, so `fam_core` keeps one bit per de Bruijn state
  (2^(4r) bits: 512 MB for r = 8, 8 GB for r = 9) and removes states without both, in place on
  10 threads, until nothing changes; the edges among the survivors go to the old κ* code.
  Reproduces all eight families r ≤ 7 exactly (states, edges, κ*) in seconds instead of ≈ 25 GB.
  `fam_core_dfs` needs no table (for r = 10, 2^40 states): it builds states position by position,
  pruning by projections of the admissible pair windows, keeps those with K = 16 valid steps both
  ways, then trims the sorted survivors (identical cores for (5,2), (6,1), (7,1), (8,1)). Cores
  (states on bi-infinite walks): (7,1) 239 671, (5,3) 102 153, (8,1) 2 743 299, (7,2) 645 828,
  (5,4) 299 849; 20 s per family for r = 8, 5–6 min for r = 9. Exact κ* with checked integer
  potentials: **(7,1) 1/38, (5,3) 1/42, (8,1) 1/58, (7,2) 1/40, (5,4) 1/38**. The (8,1) minimizer:
  period 114, phase 1 = phase 0 shifted by 57, deficit 2, 116 glue windows of 228, in bands; it
  lies on 114-cell tori, far beyond the torus searches (≤ 50 cells). Glue vocabulary of the
  minimizers (tight strongly connected components with glue, windows up to the 16 symmetries;
  the closed set is invariant under them): 4, 17, 29, 41, 57, 69, 78, 84, 91, 99, 109, 121, 123
  classes after the families in order of r, 2–16 new per family: no fixed point.
  **r = 10** (`fam_core_dfs` K = 16, 10 threads: (9,1) 97 min, 1.6·10⁸ states after pass 1,
  core 16 472 414 states / 18 546 441 edges; (7,3) 29 min, core 2 041 144 / 2 343 707;
  `logs/p2_family_core_r10.log`, `p2_kappa_family_cert_r10.log`): **(9,1) κ* = 1/68** (period 126,
  deficit 2, glue 136 of 252), (7,3) κ* = 1/56 (the 41-cell orbit of the torus search, which is
  invariant under (7,3) too).
* **3×4 glue: closure and cylinder κ*** (`p2_genuine_closure.py 3 4 44`,
  `logs/p2_genuine_closure_34.log`, 1 h on 3 cores; `p2_glue_cylinder.py 34|34x`). The 3×4
  allowed set (tori ≤ 32, cylinders w ≤ 6: 2 372 windows) closed under the κ* minimizers of the
  cylinders w = 4, 5, 6 in both orientations (the family graphs are too short for a 4-cell
  window): iteration 1 finds 38 minimizer windows in density-1/2 orbits on 36-cell tori (+120
  windows), iteration 2 another 8 (+8), iteration 3 none: fixed point at 2 500 windows
  (`logs/p2_extra_allowed_34.npy`). κ*: w = 4: 1/28 (4-cell side along the period), 1/24
  (across); w = 5: 1/60, 1/70; w = 6: 1/44, 1/48. The smallest is again an all-glue crystal
  (w = 5, density 17/35, all 140 windows glue). The glue-free 3×4 LP with the 2 500 windows is
  still 1/2 (`logs/p2_genuine_only_34_closure.log`). Before the closure the 3×4 cylinder values
  were w = 5: 1/70, 1/70 (`logs/p2_glue_cylinder_34_cyl6.log`, `_34x_cyl6.log`).
  **On every torus with at most 40 cells, deficit ≥ (3×4 glue windows)/70** (`p2_kappa_tori.py 3 4
  70 40`, `logs/p2_kappa_tori_34_70.log`; classes up to the two reflections). N ≤ 35 needs only
  d = 0, which holds by construction for N ≤ 32; cylinders w ≤ 6 cover 75 of the 270 classes with
  33 ≤ N ≤ 40, and `KAPPA=70` decides the other 195 (`logs/p2_glue_cluster_34_kappa70*.log`:
  plain, `TLIM=600`, 138 in 4.7 h; `CUBE=1`, `TLIM=3600`, 52 more in 6.7 h on 5 cores; the last 5
  with `TLIM=10800`): no counterexample.
* **Lean: glue costs density in the families with |a| + |b| ≤ 6** (`GolDensity/GlueFamily.lean`,
  `GlueFamily{2x1,3x1,3x2,4x1,5x1}.lean`, `GlueFamilies.lean`; `search/p2_glue_cert.py A B P/Q`).
  `GlueBound2 s κ`: every period-2 oscillator invariant under s has density ≤ 1/2 − κ·glueFreq + ε
  in large boxes, glueFreq = fraction of the 3×3 pair windows (`pairWin`, both phase orders)
  outside `glueAllowed` (the 1 191 codes, explicit; `glueAllowedT.nzPaths = glueAllowed` by
  kernel evaluation). `GCert.glueBound2` turns a GCert of value 1/2 valid modulo s with extra
  factors [2P, Y] into `GlueBound2 s (2P/den)`, given kernel-checked links: `idxOKS` for the
  representatives of the 18 window cells (codes A: generations −1, 0; B: 0, −1), and on each
  nonzero path of Y (≤ 2 382) that 2P + Y ≥ P·(glue count). The certificate is the family one on
  the twisted window (D = |a| + |b|): transfer table = heaviest-walk potential of ALL admissible
  window patterns with weights q(wt − 1) + p g (dead ends included: the checker sees every
  pattern), time table −q P(0,0,−1), den = 2q, c = q. Verified: (2,1) 1/14, (3,1) 1/50, (3,2)
  1/26, (4,1) 1/48 (4, 23 and 32 CPU-min); (5,1) 1/42 (2.2M patterns, 17 MB data, 21 GB to
  elaborate the data, 27–39 GB per branch-and-bound module, so one at a time; 6 CPU-h).
  **`glueBound2_families`** (`GolDensity/GlueFamilies.lean`) collects the five; in `GolDensity.lean`. Axioms:
  propext, Classical.choice, Quot.sound. **|a| + |b| = 7 does not fit**: (5,2) has 1.25·10⁷
  patterns and 77 MB of data (exact check passes in Python, `logs/p2_glue_cert.log`), but only
  48 397 patterns lie on bi-infinite walks; the rest die within 82 trimming rounds. Next: a
  window that sees k more positions per side (k = 4 leaves ~6·10⁵ center edges), with an
  interleaved cell order for the branch and bound, or a checker that trims the graph itself.
* **Article: "Glue costs density"** (`paper/dangerous/dangerous_configurations.tex`, 12 pages,
  figures and Blender renders in `paper/dangerous/figures/`, `make`): the dangerous-configurations
  strategy, the evidence above and the Lean theorem for the small families.
* **Side result: period vectors (s, ±1) for s = 4, 5 are settled computationally**
  (`search/p2_vector_maxmean.py S`). A configuration invariant under (s, 1) is determined by one
  row, and Life acts on it as a 1-D rule of radius s + 1; period-2 histories are walks in a de
  Bruijn graph (2^20 states for s = 4, 2^24 for s = 5), and the largest density is the maximal
  cycle mean. The max-plus Collatz–Wielandt bound max_i (v_{n+K} − v_n)/K (rigorous, integer
  arithmetic) gives **exactly ≤ 1/2** for s = 4 and s = 5 (n = 1200, K = 120), attained (stripes
  for s = 4; the estimate 1/2 + 2/n for s = 5). By symmetry this covers (±4, ±1), (±1, ±4),
  (±5, ±1), (±1, ±5), beyond `thm:shortperiod` (|s|² ≤ 16), for period 2 (not yet Lean; a Lean
  version would be a potential function on the de Bruijn states, i.e. a twisted-cylinder
  certificate). Found because the glue-saturated orbit on ⟨(19,0),(4,1)⟩ lies in this family.
* **Glue trade-off on the relaxation** (`search/p2_glue_tradeoff.py 3 3`). Largest density of a 3×3
  pseudo-measure with glue frequency φ (upper concave envelope, Lagrangian sweep): φ = 0: 1/2;
  φ = 2/39: 20/39; φ ∈ [0.13, 0.18]: 16/31 (the optimal face); φ = 0.77: 0.5084; 0.92: 0.5014;
  φ = 1 (glue only): 0.4906. So a pure glue phase is rigorously below 1/2 (≤ 0.4906, valid for real
  configurations too), genuine structure alone is ≤ 1/2, and the excess needs a *mixture* — an
  interface effect between glue and genuine regions that the relaxation over-credits. The
  threshold of the Lagrangian is exactly λ* = 1/4: **density ≤ 1/2 + φ_glue/4 on 3×3** (excess δ
  needs glue in ≥ 4δ of the windows), set by the vertex (2/39, 20/39); far stronger than the
  oscillator-window coefficient 10. Candidate stability theorem for Lean (later).
  On 3×4 the threshold is **λ* = 3/40** (`p2_glue_tradeoff.py 3 4 thresh`,
  `logs/p2_glue_threshold_34.log`: Newton on the convex piecewise-linear max(density − λφ), 3 LP
  solves, about 1 CPU-h; the value at λ = 0.075 is 1/2 to 1e-8; 4×3 is the transpose). So one more
  row cuts the relaxation's credit for glue by a factor 10/3, but λ* > 0 as long as the LP value
  exceeds 1/2, whereas in the families the real coefficient is negative (−1/56 … −1/14, G6).
* **VERIFIED: `period2_density_le_half_of_period_sq17`** (`GolDensity/TwistedP2.lean`, standard
  axioms). Every period-2 oscillator invariant under a translation s with s₁² + s₂² = 17, i.e.
  (±4, ±1) or (±1, ±4), has density ≤ 1/2 (sharp: vertical stripes). Ingredients:
  - `GCert.period2_density_le_periodic` (`GolDensity/TwistedP2Core.lean`): life + lifeBack
    constraints with neighbours taken modulo the period vector;
  - the period-2 twisted window (`search/twist.py a b D p2`): two generations of the
    representatives with |d| ≤ D, lifeBack constraints at every representative of generation 0.
    LP values for (4,1): 2/3 (D = 3), 4/7 (D = 4), exactly 1/2 (D = 5, 22 cells, 170 507
    admissible patterns); certificate by `gcert_export.py twist2 4 1 1/2 ... 5`, about 1 CPU-h of
    kernel checking (18 GB per prefix module, so at most 3 in parallel);
  - `GolDensity/Symmetry.lean`: Life commutes with (i, j) ↦ (i, −j) and (i, j) ↦ (j, i), which
    map boxes to boxes, so one certificate covers all eight vectors (`DensBound2.flipY`,
    `.swapXY`, `.neg`).
* **VERIFIED: `oscillator_density_le_half_of_short_period17`** and **`short_period_density_sup17`**
  (`GolDensity/ShortPeriod17.lean`, standard axioms; `thm:shortperiod` now states |s|² ≤ 17). For
  every time period, every oscillator invariant under a nonzero s with |s|² ≤ 17 has density
  ≤ 1/2, attained except for (±1, ±1). The plain twisted window (life constraints only) for (4, 1)
  with D = 5 (22 cells, 659 729 admissible patterns) gives exactly 1/2; with the transfer along e
  split into five tables on 6 consecutive representatives (`gcert_export.py twist 4 1 1/2 ... 5 6`)
  the certificate has 22 003 leaves (571 KB). Kernel: about 1.6 CPU-h of user time, but **31 GB per
  prefix module** (split tables weaken the branch-and-bound bound, so the DFS is wide). Lake built
  the four modules in parallel (about 90 GB) and the machine thrashed for nine hours at 10-17% CPU;
  pausing all but one (`kill -STOP`, resume when the previous exits) finished each in minutes.
  **Build such modules one at a time.** `DensBound.flipY`, `.swapXY` (all periods) carry the bound
  to the other seven vectors. The period-2 (4, 1) certificate above is now implied.
* **VERIFIED: `period2_density_le_half_of_period_sq26`, `period2_density_sup_sq26`**
  (`GolDensity/TwistedP2.lean`, `GolDensity/TwistedP2Sharp.lean`; 69 audited theorems, standard
  axioms). Every period-2 oscillator invariant under (±5, ±1) or (±1, ±5) has density ≤ 1/2, attained
  by the still life `w51` (the word 10000111 along i − 5j, the shortest cycle of tight edges).
  Kernel: 256 prefix lemmas in 16 modules, 2.6 CPU-h user time, ≤ 22 GB per module (3 in parallel;
  each prefix lemma ≈ 30 s regardless of its pattern count). The period-2 (4, 1) certificate was
  removed: `oscillator_density_le_half_of_short_period17` covers (4, 1) for every period.
  How the certificate was found:
  `search/p2_vector_potential.py 5`: with weights wt − 1 the heaviest-walk potential of the de
  Bruijn graph reaches a fixed point after 42 iterations (8 s), so wt − 1 + h(u) − h(v) ≤ 0 on all
  16 977 920 edges: an exact integer certificate, max density ≤ 1/2. The D = 6 twisted window with
  the *unsplit* transfer along e is exactly this structure (the transfer table is the de Bruijn state
  on d ∈ [−6, 5]), and the off-centre partial constraints cut it to 2 225 380 admissible patterns.
  `gcert_export.py twist2 S 1 1/2 ... S+1 pot` takes the transfer from the heaviest-walk potential
  of the window's own transfer graph (no LP): 340 646 leaves, 6.7 MB, 73 MB olean (for (4, 1): 31 843
  leaves against 146 694 for the LP certificate). Split LPs at D = 6 stay above 1/2 (k = 6:
  0.5213). Tables on a single shorter run of cells fail (quotient graphs have positive cycles).
