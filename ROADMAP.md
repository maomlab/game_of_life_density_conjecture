# Roadmap

Written 2026-12-27. It replaces the roadmap of 2026-12-09 to 2026-12-27, kept unchanged in
[`docs/archive/`](docs/archive/ROADMAP_2026-12-09_to_2026-12-27.md) (cited as [R9]; its links are relative to the
repository root). It merges that roadmap's all-period line with the guidance note

- **[AP]** [`paper/periodall_01_at_once_roadmap/`](paper/periodall_01_at_once_roadmap/): *every period at once*
  (2026-12-27, against `a454d7c`). Evaluated in section 4.

- **[SB]** [`paper/allperiod_02_strip_batches_roadmap/`](paper/allperiod_02_strip_batches_roadmap/): *mini-batches of strips*, stochastic
  optimization and memory (2026-12-29, against `c4c2c99`). Evaluated in section 4a.
- **[PC]** [`paper/allperiod_03_parallel_certs_roadmap/`](paper/allperiod_03_parallel_certs_roadmap/): *parallel certificates*, repair in time,
  storage, sketched ties (2026-12-29, against `7e4b67a`). Evaluated in section 4b.
- **[SC]** [`paper/allperiod_04_shard_contracts_roadmap/`](paper/allperiod_04_shard_contracts_roadmap/): *shards and contracts*, how to cut the marked programme so that it fits in memory
  (30 December 2026; evaluated in section 4d).
- **[CP]** [`paper/allperiod_05_code_potentials_roadmap/`](paper/allperiod_05_code_potentials_roadmap/): *code the potentials, not the rows*, what compression and learning can
  still do (31 December 2026, against `bc30e9a`; evaluated in section 4g).
- **[PR]** [`paper/allperiod_06_perioid_reductions_roadmap/`](paper/allperiod_06_perioid_reductions_roadmap/): *smaller tables*, which mathematics could shrink the table itself
  (31 December 2026, against `23179f1`; evaluated in section 4i).

The nine earlier notes ([OS], [CR], [SR], [ST], [BS], [WS], [CA], [SG], in `paper/period2_*_roadmap/`) and their
evaluations are in [R9]. Dated entries go to [`docs/RESEARCH_LOG.md`](docs/RESEARCH_LOG.md). This file states the current
strategy and is rewritten when the strategy changes.

**How to read it.** 1: the problem. 2: what is established. 3: where every period stands, in numbers. 4: what we take from
[AP] and what we change. 5: the strategy. 6: the plan with stop rules and status. 7: what the cluster is asked.
8: stopped lines. 9: software. A glossary is at the end.

## 1. The problem

**Conjecture (Elkies 1998).** Every oscillator of Conway's Game of Life has average density at most 1/2.

The target is `oscillator_density` of [`OBJECTIVES.md`](OBJECTIVES.md): every period p, density averaged over the p
generations, uniformly over large boxes, in Lean with the standard axioms.

Write y = F(x) for the next generation and z = F(y) for the one after. The **excess** of a cell is χ = x + y − 1; averaged
over the generations of an oscillator, density = 1/2 + mean(χ)/2. A certificate with constant η proves density ≤ 1/2 + η/2, and
**η = 0 on all 94 592 windows (x, F(x)) is the conjecture**.

## 2. What is established

| statement | status |
|---|---|
| still lifes, period 3, several families: density ≤ 1/2 | Lean |
| **every configuration of vertical period 3, 4, 5 or 6, oscillator or not: long-time density ≤ 1/2** | whole numbers, 2026-12-30 (`results/tie-cylinders`), two independent programs for 3 to 5, one for 6; not in Lean. For oscillators up to period 4 it was known (Lean, `GolDensity/Cylinder.lean`); new are periods 5 and 6 for every time period, and all that are not oscillators |
| **every oscillator: density ≤ 0.502217874** (`StripRegular.oscillator_density_Osc6`) | **Lean, 2026-12-30** (units `297`, `298a`–`298h`, `298`; standard axioms, `results/lean-all-Osc6`) |
| every oscillator: density ≤ 0.504732073 (`StripRegular.oscillator_density_Osc2`) | Lean, 2026-12-27 |
| **every configuration, periodic or not: long-time average density ≤ 0.502217874** (`StripRegular.longtime_density_Osc6`), from the same certificate as the bound for oscillators | **Lean, 2026-12-30** (`GolDensity/StripMarkedOrbit.lean`, `GolDensity/OrbitDensityMarked.lean`, `results/lean-all-Osc6/orbit.log`) |
| **every configuration, periodic or not: long-time average density ≤ 0.504732073** (`StripRegular.longtime_density_Osc2`: for ε > 0 there are T₀ and N, the same for all configurations, such that the density averaged over the first T ≥ T₀ generations is at most this plus ε in every box of side ≥ N). Every strip certificate gives this (`TabCert2W.orbit_timedW`, `orbit_of_step_bounds`), so η = 0 would prove more than the conjecture | Lean, 2026-12-29 (`GolDensity/StripOrbit.lean`, `GolDensity/OrbitDensity.lean`; [SB] Remark 4.4) |
| **every oscillator: density ≤ 0.501056828** (marked programme with the ties on four columns, round 35 of the growth loop) | exact, independent checker, 2026-12-29 (`results/strip-marked-all-r35-exact`); no Lean form |
| every oscillator: density ≤ 0.501394146 (round 33) | exact, independent checker, 2026-12-29 (`results/strip-marked-all-r33-exact`) |
| every oscillator: density ≤ 0.502217874 (round 20) | exact, independent checker, 2026-12-28 (`results/strip-marked-all-r20-exact`); in Lean since 2026-12-30, see above |
| every oscillator: density ≤ 0.502770961 (`Osc5`) | exact, independent checker; Lean form written, its sample (unit `293`) passed: 45 blocks, ≤ 27.3 GB each |
| period 2: density ≤ 0.501071453 (`StripRegular.period2_density_Bnd5`) | Lean, 2026-12-25 |
| **period 2: density ≤ 1/2** (`oscillator_density_period2`, from `StripRegular.period2_density_Half`) | **Lean, 2026-12-27** (unit `288`, 5 057 modules, standard axioms, `results/lean-all-Half`); the certificate: η = 0 on all 44 919 windows, 557 951 896 edge orbits |
| period 2, sector theorems (69 … 165 … 212 classes), outside bounds, ground states | Lean, see [R9] section 2 |
| period 2, 379 classes | exact, independent checker |
| all periods, 9 066 windows (`near90`) and 13 881 windows (`m99`): density ≤ 1/2 | exact at η = 0, independent checker (20 M and 529 M rows) |
| soundness of strip certificates for every period, tie in time on 3 × w blocks | Lean (`StripTimed`, `StripTimedWide`) |
| no density-1/2 cycle with a time defect on any lattice with ≤ 32 cells (290 lattices, 50 986 cycles with defects), and none above 1/2 | complete enumeration, 2026-12-29 (A.1, unit `301`) |

The complete list, with the statements of each Lean theorem, is in [R9] section 2, `README.md` and `docs/lean.md`.

## 3. Where every period stands

**The method.** Strips of three rows of (x, y), read by columns. φ (on the state of a row pair and its next letter) cancels
between neighbouring strips, h along each strip, c over the eight images of the configuration, and the **tie**
Θ(x block) − Θ(y block) over time, because the y of one generation is the x of the next.

| windows | tie | rows | value η |
|---|---|---|---|
| 9 066 (`near90`) | 3 × 5 | 1.4 M / 3.0 M / 5.4 M / 10.9 M | 0.0051–0.0052 / 0.0024–0.0025 / 0.0007–0.0008 / 0 |
| 13 881 (`m99`) | 3 × 5 | 103 M | 0.0029–0.0030 |
| 13 881 | 3 × 6 | 146 M / 225 M / 346 M / 529 M | 0.0010–0.0014 / 0.0005–0.0007 / 0.0001–0.0003 / **0 (exact)** |
| 18 899 (`m995`) | 3 × 6 | 455 M / 583 M | 0.0011–0.0013 / 0.0009–0.0011 |
| all 94 592 | 3 × 4 | 70 M | 0.0085 |
| all 94 592 | 3 × 5 | 407 M | 0.0055 (exact ≤ 0.005542) |
| all 94 592 | 3 × 6 | 1.99·10⁹ | not solved (unit `292`) |

**Why this formulation is not carried further as it is.**
1. *It proves period 2 again.* At 225 M rows on `m99` the value is 0.00049, and the period-2 windows alone give 0.00046.
2. *It pays for the memory where it is not needed.* In that table the period-2 windows account for 76.7 M of the 225.4 M rows. On all
   windows the same memory costs about eight times what period 2 costs. The rest are rows near places where F(F(x)) ≠ x, and
   nothing shows that they need the same memory.
3. *The tie disturbs what is solved.* Θ(x) − Θ(y) is not zero on period-2 strips.
4. *It may not converge to the truth.* With two generations on three rows the value converges to v₂ ≥ 0, not to 0 ([AP] thm 4.1).

Size of the full problem: 10¹⁰ rows if the growth flattens as it did for period 2, 5·10¹¹ if it does not ([AP] fig. 2). One 141 GB card
holds 0.7·10¹⁰ rows with today's solver.

### 3a. The marked programme (since 2026-12-27, 17:00)

**One LP on a graph known in advance.** The closed period-2 table is used wherever no mark (F(F(x)) ≠ x) is near. A run leaves it two letters
*before* a defect by a step that reads nothing, keeps three letters with their marks next to defects, and starts the table again behind them
(`search/marked_sea.py`, `drop_table`). The coupling acts on blocks (x, y, z), the tie is Θ(x, y) − Θ(y, z). Nothing has to grow, unless a dual
shows that three letters are too few somewhere.

| windows (of period 2 + others) | sea | rows | value (approximate solve; dual) |
|---|---|---|---|
| 9 066 (3 987 usable + 3 213) | closed table of the two-generation loop | 30.4 M (without the early step, 4 letters) | −0.000003 (0.000006) |
| 53 660 (3 987 + **all 49 673**) | the same | 30.9 M | **0 exactly**, checked independently (`results/strip-marked-nd90-exact`) and by the Lean kernel (`results/lean-marked-nd90`) |
| 55 952 (6 279 + all 49 673) | the closed period-2 table | 520 M | running |
| all 94 592 | period-2 table of round 21 (value 0.0029 in period 2) | 0.50·10⁹ | 0.0066 / 0.0071; a point of value 0.0113 is **exact and independently checked** (`results/strip-marked-all-r21-exact`): the whole path works on all windows |
| all 94 592 | round 9 (0.0094 in period 2) | 0.16·10⁹ | 0.0081 / 0.0097 (not converged); start of the loop P.6 |
| **94 592: the conjecture** | the closed period-2 table | **4.57·10⁹** (211 M vertices, about 85 GB on the card) | unit `295` |

The other values are floating-point solves, not certificates. What is certain so far: the graph and the telescoping (`tests/test_marked_strips.py`, real oscillators
on tori), and that the period-2 certificate carries over to the sea exactly (averaged over the exchange, its coupling sums to 0 over the eight images already).
Rows by kind on all windows: both pairs in the sea 2.34·10⁹, one pair 2.10·10⁹, none 0.13·10⁹. Without the early step the graph had 21.6·10⁹ rows.
`near90` and `m99` themselves are easier than they look for this programme: a period-2 window whose exchange is not in the set cannot occur in the sea
(3 987 of 5 853, 6 279 of 9 179). Sets with all other windows, as above, do not have that defect on the side that matters.

## 4. Evaluation of [AP]

| [AP] | our view |
|---|---|
| Third generation as one mark a cell: d = 1 where F(F(x)) ≠ x | **adopted, main line** (P). The marked-strip format fits: the mark of a cell is read one column late, because the strip's own window decides it |
| Only marks for which (y, z) is again an allowed window | **adopted, and it is needed**: without it the four guesses a row are free. In a sector theorem (y, z) must lie in the *sector* too, which prunes more |
| Ties on pairs Θ(x, y) − Θ(y, z), zero where there is no defect if Θ is symmetric | **adopted, with a general Θ**: a symmetric one is enough in the sea (a period-2 certificate averaged over the exchange needs no more), but the general one costs only columns and contains the present tie. The wide tie Θ(x) − Θ(y) on 3 × w blocks stays beside it |
| *Ours:* coupling on triples | with all nine marks of a block known, the coupling over the square's eight images can be asked of (x, y, z) blocks and not only of (x, y). Same cost: one table look-up a row carries χ, coupling and pair tie together |
| Definite tables have no separate sea | true and checked: `near90` L = 15, `m99` L = 31, the five-letter table L = 5 (`search/strip_definite.py`). **The closed period-2 table on all windows is not definite** (5.8 M rejected steps; 34 567 classes never merge). It cannot be carried over as it stands (A.3 → A.3′) |
| Price λ of a defect as the measure, memory only at defects | **adopted with an addition**: runs must also *forget* at defects. The ceiling of the gain is known from point 2 above: 3 times on `m99`, about 8 times on all windows |
| Peierls inequality in time (defects cost density) | supported: no counterexample up to 28 cells. Best ratio (2·density − 1)/(defect frequency) seen: **−1/6** (period 11 on 11 and 22 cells), so β ≤ 1/6 |
| Rows regenerated from vertices | **adopted** (Z). It decides what one card can hold, whatever becomes of P |
| Pressure (positive temperature), canonical dual | second line: for first solves and for merging (Z.4, J.1) |
| Order-preserving tables, two tiers, rotated blocks for every period | kept as cheap tests (J) |
| "Do not queue unit `292` as a way to zero" | agreed; it stays in section 7 as a measurement of the 3 × 6 tie |

### 4a. Evaluation of [SB] (2026-12-29)

[SB] asks whether stochastic optimization saves memory. It was written against round 30; rounds 33 and 35 and the ties on four columns came after it.

| [SB] | our view |
|---|---|
| Random batches of *rows* do not help (one row in 400 carries weight; a certificate needs every row) | **agreed**. The solve on nearly tight rows (P.7) is the good form of the idea |
| A certificate bounds the long-time average of *every orbit* (Remark 4.4) | **adopted, done in Lean** the same day: `longtime_density_Osc2`, section 2 |
| Values that *tend* to 0 are enough; more memory converges at rate 1/n; the value is at most 84 (1 + osc Θ) times the distance between the laws of upper and lower row pairs | **adopted as the frame**: a proof may come from Θ alone (conjecture 10.1), without a table. The constants are too large to be used on a computer |
| Batches of *strips* (Gibbs strips at temperature ε) to forecast the value at 10¹⁰ to 10¹² rows (G.4 to G.6) | **second**, after the ladder G.11. Its weak point is not only that walkers degenerate: at ε = 10⁻³ the pressure lies above the value by up to ε log D, about 0.003, and by at least ε times the entropy of the strips of density 1/2. That is as much as the value we want to forecast (0.0018). So it can only compare two tables at the same ε and then let ε fall, and G.5 must be passed first |
| *Pooled vertices*: h constant on groups of vertices (G.2, G.3) | measured, see G.2. It would help the check and Lean, not the card, so it can wait until there is a table worth exporting |
| Split by *gain* ε(√p⁺ − √p⁻)² and not by separated mass (G.7) | **adopted as a test**, `RANK=gain` in `search/marked_split.py` |
| *Sparse ties* from patterns (G.8) | **adopted**; it is `search/tie_real.py` (A.5) with ties restricted to a few features (`TIE=`) |
| *Stacked strips* as starts for the annealing (G.9) | adopted, after G.8: random starts are blind above 14 × 16 |
| Memory alone is a weak lever: ten times the rows halve the value | **agreed, with an addition**: what costs no rows is worth more. The two ties of P.10 took 0.0007 off at 0.6·10⁹ rows and 0.0006 at 4.8·10⁹. On 61 871 windows the value fell evenly in the *logarithm* of the rows and reached 0. If that holds on all windows, a constant gain moves the closing size by a constant factor: 0.0006 is worth about a factor of 2 |
| *Ours:* the **ladder** (G.11) | how many rows 0 needs on growing sets of windows (53 660, 61 871, 70 074, 78 282, all). It measures closing sizes, not values, on tables that exist, and it is the yardstick for every change of the method (ties, rankings, merging) |

### 4b. Evaluation of [PC] (2026-12-29)

[PC] asks how the problem can be cut into jobs that run side by side, stored in less room, or solved with fewer rows. It was written before the ladder's results with the ties.

| [PC] | our view |
|---|---|
| **R1: repair in time.** With h, φ and the wide ties fixed, the best f and Θ come from the largest value of every block and the largest cycle mean of a graph on the pair classes; the maxima can be taken by many workers | **adopted as a test** (H.1). The statement is right: f is free up to its mean over the eight images, so the rows bind Θ only through the mean of the maxima. The graph is tiny (6 772 classes on 53 660 windows). What must be seen is whether steps by turns (h, then f and Θ) get anywhere, as such descents can stop above the optimum |
| **Storage**: a target as its rank among the vertices with the same visible history | **measure first** (H.2). It shrinks the graph on the host (5 bytes a row). The loop's peak is 17 bytes a row, and on the card the limit is the working set, so the gain where it hurts is small |
| **Partition of the LP** between workers, by the coefficients they share | **measure first** (H.4). φ belongs to states, and every state meets very many partners |
| **Sketched ties**: a mirror tie that also reads z on the two middle columns, with hashed coefficients | **adopted, the next ingredient to build** (H.3; G.12 decided it). It costs no rows. We had measured this discrepancy (0.0070 after the present ties) and put it aside for its number of columns; hashing removes that objection. The certificate stays exact for any hash |
| **A fifth column as a token** of one or two bits at the vertex, not in the states; transport test T1 before building it | **adopted after H.3** (H.5). It is the cheap form of what costs 6.6 times the rows when every state has to know the column. T1 first: if the old solution can be lifted, the token cannot help |
| **Conjecture 2**: a tie on few columns suffices for real patterns; a rational mixture of patterns refutes a family (§13) | **the most important question**, and running (G.8, H.6). If a small tie survives, the conjecture becomes an inequality between one generation and the next |
| Rows sampled at random do not help; curves do not forecast; the ladder with 86 496 windows held back for a blind test | **agreed**; the order of G.11 is kept |

### 4c. What stands in the way, and four new ideas (2026-12-30)

**The bottlenecks.**

1. *Rows.* Two forecasts for 0 on all windows, and they differ:
   - along the ladder (0 at 20.7 M rows as the loop runs on 53 660 windows, 103 M on 61 871, 417 M on 70 074, about 2 to 5·10⁹ on 78 282, unit `302`, not settled): a factor of 4 to 6 a step, two steps to go, **4·10¹⁰ to 10¹¹**;
   - from the table of round 35 on all windows (0.0021 at 4.8·10⁹ rows): from 0.0022 to 0 took 1.8 times the rows on 53 660 windows (11.6 to 20.7 M), from 0.0013 to 0.0020 to 0 took 1.8 times on 61 871 (55.9 to 103 M), and from 0.0008 to 0 1.7 times on 70 074 (245 to 417 M). With 2 to 5 times:
     **1 to 2.5·10¹⁰**. This one starts from the problem itself, so it counts for more; but the value on all windows falls more slowly (rows^-0.27 in rounds 21 to 33) than on the small sets near 0.
     *Checked against the next round (2026-12-30):* 0.0018 at 4.8·10⁹ rows, about 0.0015 at 6.2·10⁹ (both with the ties, the second not settled): rows^-0.75, steeper than before. If it goes on evenly in the logarithm of the rows, 0 is at about 2·10¹⁰. Two points only.
   Unit `296` stops at 1.3·10¹⁰: it may reach 0 or end just short of it.
2. *Lean.* About 1.1 ms a letter (units `297`, `298`): 1 to 2.5·10¹⁰ rows are 3 000 to 8 000 core-hours and 150 to 400 GB of modules.
3. *Can the programme reach 0?* Open (A.5, H.6), with much better evidence since the afternoon of 2026-12-30: one symmetric Θ holds exactly for every configuration of vertical period 3, 4, 5 and 6, of any length (H.7). It was made with 3 to 5 only.

**The ideas, and what became of them the same day.**

| idea | result |
|---|---|
| **I.1 Two generations again**, with ties of ONE generation (θ(x) − θ(y) on 3 × 3 and 3 × 4 cells, mirror tie), memory from 3 letters on. If the tie on one 3 × 3 block holds on real patterns, two generations can reach 0 (v₂ = 0), and there are 94 592 windows in place of 18 M blocks | ☒ **no gain at size.** Far cheaper when small (0.0103 at 10 M rows on all windows, where the marked loop needs over 160 M), but it flattens: 0.0088 at 38 M, falling like rows^-0.1. The loops of 2026-12-26/27 (ties on 3 × 5 blocks) say the same: 0.0058 at 321 M, then stuck at 0.0056 at 407 M, where the marked loop goes on (0.0036 at 608 M with its ties) |
| **I.4 A sum of certificates**: J tables with different memory over one coarse table, linked by free functions g_j of the *rows* of the coarse graph with Σ g_j = 0; sizes add in place of multiplying | ☒ **refuted**, with the strongest link there is. All windows, two generations, coarse table 1.28 M rows, 0.0243: joint table 0.0182, one half of the splits alone 0.01953, the sum of both halves 0.01951: 1 to 2 % of what the joint table adds. U.3 (period 2, linked by window frequencies) had 2 %. A law of strips can be rerouted inside the coarse rows without changing them, so the parts do not add up |
| **I.2 Fine memory in the top pair, coarse memory in the bottom pair**: rows fine × coarse | ☒ not built: S.7 lost most of the value with asymmetric depths, and the link between the two is of the kind that failed in I.4 |
| **I.3 Many rows in one kernel step of Lean**: numbers of many fields, one field a row | ◐ **theorem proved 2026-12-31 (`StripLanes`, `StripBlocks`, `StripRepeat`; standard axioms), 3.7 to 5.4 times faster on real blocks, the exporter is next; see below**. The kernel takes 3.2 µs for an operation on 96 bytes, 4.7 µs on 960, 14 µs on 9 600 to 16 000 (about 1 GB/s after that), and 1 020 µs for a row of today's test: 260 for the tree walk to the target, 300 for the one to the tie Ψ, the rest some 100 small operations |
| **I.7 Windows that no best configuration has**: for a fixed Θ the sum of e is a function of one configuration x, so a best x is not improved by any local change, and windows found in no such x can be left out | ☒ measured on 24 × 24 tori: 80 318 of 94 592 windows occur where no single flip improves (1.7 M cells), 52 619 where no change of a 2 × 2 block does (0.23 M cells), both still growing. At equal samples 3 × 3 changes or slow annealing halve the number at best. A proof would need all surroundings of 13 × 13 cells |
| **I.6 Eliminating vertices** with one row in or one row out from the working set on the card (rows joined, exact) | ☒ measured on 3.4 M rows of a working set (53 660 windows): 57 % of the vertices are of that kind; six passes leave 45 % of the vertices and 87 % of the rows. A joined row needs more room than the two bytes and one number that a row takes now, so the card gains nothing. Whether the solver would settle sooner was not tested |
| **I.5 Half-steps**: the top state moves first, the bottom state after it, through a vertex in between (exact, the same value) | ☒ counted: 1.22 times the rows on 53 660 windows, 1.09 times on 61 871. A vertex has 4.1 to 5.5 letters of its top state against 8.2 to 10.3 letters, so half of the rows stay whatever is shared after that |

**A first step of I.3 that needs no proof (2026-12-30): 2.4 times faster.** The kernel evaluated the number of a chunk again on every level of the tree walk. The tables of a certificate now evaluate it first (`seqN` in `search/marked_lean_export.py`; only the definition of
the certificate changes, no theorem). On the certificate for 61 871 windows: 13.5 s to 5.6 s for the same 1 024 vertices (11 585 letters, 0.48 ms a letter); states 1.6 times faster, windows and ties as before. Unit `304` uses it. Passing on every value inside the test of a vertex in the same way gives nothing more.
So bottleneck 2 is now 1 300 to 3 500 core-hours for 1 to 2.5·10¹⁰ rows. What is left of a letter: 0.055 ms for the loop and the letter, 0.06 for the target, 0.05 for the entries of the states, 0.17 for the sums, the rest for the vertex.

**I.3 as it is built (2026-12-31).** All sources whose two states have the same last three letters and kinds pay the same for a letter, and their targets for a letter have the same last letters too. Such a block of sources is one number with a
lane of 64 bits for each. For a letter the kernel forms the pair of states every lane goes to and the room every lane has, and then takes the distinct *targets* one by one: one mask for the lanes that go to it, one for those where its potential fits. Every lane must be
hit. Silent steps go the same way. A pair of states may be stored more than once (the smallest potential counts), so the vertices can be numbered block by block: the targets of a block then lie close together, and the kernel walks to a chunk of 1 024 records only once a block.
**What it proves** is what the old test proves: `oscillator_density_of_blocks`, `longtime_of_blocks` (every configuration).
**Measured** (one core, a busy node, 53 660 windows, three real blocks with 154, 31 and 32 sources): 82, 73 and 62 µs a row against 307, 276 and 333. Fetching one record from the tree takes 230 to 340 µs, one more from the same chunk 80.
**It gains with the size of the table**, since a target is shared by more rows of a block: 1.3 rows a target on 53 660 windows, 2.0 on 61 871, 4 on 70 074, **10 on the 4.9·10⁹ rows of 78 282 windows** (samples; tiles of 128 × 128 states). From the measured
parts I expect 15 to 40 µs a row there, against 970 for all of unit `304`, so 20 to 55 core-hours in place of 1 300. That is a forecast: reading and writing the modules is not in it, and no whole certificate has been checked this way.
**The exporter is built** (`BLOCKS=1` in `search/marked_lean_export.py`, `csrc/marked_blocks.c`; the blocks read back hold exactly the rows of the old tables, `tests/test_marked_lean_blocks.py`). **Numbers no longer stand as text:** the time
Lean's parser takes for a numeral grows with the square of its length, so that 1 MB of data cost 8 s in the old chunks and 25 s in the new ones. `load_nats` and `load_blocks` (`GolDensity/LoadNats.lean`, `StripLoad.lean`) read them from a binary file next to the
module and add the same definitions, 0.25 s a MB; nothing is trusted, the kernel checks the definitions and the theorems as before. In unit `304` the shards as text took 15 of 128 core-hours.
**What it costs, on real modules of 70 074 windows** (one core, busy node): 4 ms a block and 0.35 ms a target; 7 313 blocks with 0.69 M rows in 108 s, 0.15 ms a row against 0.8 in unit `304`. From this some 20 core-hours for the rows of this certificate (105 before), and some 60 for the 4.9·10⁹ rows
of 78 282 windows (10 rows a target; 1 300 before). Tables of 10¹¹ rows would take about 1 000 to 1 500 core-hours, not 10⁵. All of these are forecasts until unit `309` has run. The worst case is a small table: on 53 660 windows a block has 1.5 sources, and 15.7 core-hours only become about 5.
**Memory:** Lean elaborates theorems asynchronously, each in a thread that keeps its memory until the end of the module. With `set_option Elab.async false` in the generated modules one of them holds 0.7 GB in place of 10 GB (besides 7.5 GB of mapped library files that all processes share). The older formats do not have it yet.
**Next:** unit `309`, the certificate for 70 074 windows again (`B70074`), whose cost can be compared with that of `304`.

### 4d. Evaluation of [SC] (2026-12-30)

[SC] (`paper/allperiod_04_shard_contracts_roadmap`, 30 December, written against `e6844e0`) asks how the marked programme can be cut so that it fits in memory. Its rule, "cut the rows, not the memory", agrees with I.4 and H.1. Its plan letters are K.

| [SC] | our view |
|---|---|
| **K.3, choose rows by detour, not by slack** (its §6.2) | **the same rule as G.14**, found here independently the same afternoon and built (`DETOUR=1`). It helps on 70 074 windows and **fails on 4.9·10⁹ rows** (G.14): the detour is measured from the core, and tight cycles that do not meet the core are missed. [SC]'s Theorem 6.1 asks for whole violated cycles as well, which the first version did not add. Its census, on the closed table of 70 074 windows (417 M rows): **1.0 % of the rows have a detour ≤ 0.01** (4.0 M), 2.8 % ≤ 0.05, 14 % ≤ 0.2; its test asked for less than 2 % at 0.01, so the first half of its conjecture 1 holds. But the rows with a multiplier at the *end* of a round are not all that near at its start: 51 % of them (73 % of the mass) within 0.01, 77 % (96 %) within 0.05, 97 % (all of the mass) within 0.2. So 1 % of the rows is not enough for one look, several looks may do |
| **K.4, core and shards with 5, 2, 1, 0.5 % of the rows on the card** | **adopted, the most informative test**, with a bound on the moves in place of the proximal term (`MOVES`, shrinking, with `OMEGA_MAX`): from the 52 M-row table to the one of 103 M rows on 61 871 windows (value 0). Two starts were void (one point was at 0 already, one belonged to another numbering of the states); the third is queued (2026-12-30, 18:20) |
| **K.1, pieces instead of rows** | ☒ **the pieces do not stay dense.** Counted (`csrc/marked_pieces.c`, half a minute for 4.9·10⁹ rows): on 70 074 windows 138 420 pieces, but half of the rows lie in pieces of at least 349 000, the largest has 12.6 M, and a row's piece has on average **6.3 %** of its pairs present; on 78 282 windows (4.9·10⁹ rows) **1.0 %**, largest piece 123 M rows. The 85 % of 61 871 windows were a property of small tables. Listing vertices would still take 1.1 to 1.4 bytes a row (20 bytes a vertex), but a target has to be looked up among all vertices, which is Z.1 |
| **K.5, rows read from files** | **not needed up to 2.5·10¹⁰ rows.** Measured on the 4.9·10⁹ rows of `302`: the solver's peak is 66 GB, **13.5 bytes a row** and not 17. By count of its arrays: 5 for the rows, 1 for the mask of kept rows, about 1.3 for the vertices, the rest the up to 8·10⁸ nearly tight rows (20 bytes each) with their copies. At 2.5·10¹⁰ rows about 340 GB, unit `306` asks for 600. Wanted only beyond that |
| **Two limits before 10¹¹ rows**: 31-bit vertex numbers, 20 bytes a vertex on the card in a look | **right**, and both bind beyond 3·10¹⁰ rows; not before `306` |
| **Contracts** (one copy of every number for each role; its Theorem 5.1), **frozen interface** (loss at most 10 δ) | correct, and what the Lean export by blocks does already with δ = 0. As a way to *find* the solution [SC] itself advises against it. Kept for K.7 if the independent check no longer fits in one memory |
| **K.2 keys, K.6 to K.8** (loop by shards, two cards in step) | later, only if `296` and `306` end above 0 with a value that still falls |

### 4e. The tie in time, and how to use the machines (2026-12-30)

**What the tie is.** For any function T of a finite pattern, T(x) − T(F(x)) sums to 0 over a period and stays bounded over any time. So the excess e = x + F(x) − 1 may be replaced by e + T(x) − T(F(x)) at no cost. It is the time term h₃ of the certificates in `OBJECTIVES.md`, the third coordinate of the "discharging" of our first certificates, and Θ (with Ψ on four columns) in the marked programme since its first day. It is not a height function: those of the period-2 notes cancel in space.

**What is new is not the tie but two uses of it.** (1) *A test without strips* (H.7): with the tie fixed, the worst configuration of vertical period n is a longest path. This says whether a tie can work at all, before any table is built. (2) *A very small tie may do*: 102 numbers of one 3 × 3 block, one step of Life, where the marked programme has Θ on pairs of generations and 1.06 million columns of Ψ.

**It does not replace the strips.** A tie moves excess in time, h and φ move it in space; a proof for all configurations needs both. Ways to join them: Θ in the rows (done, P.10); T held fixed in the marked programme (saves columns, no rows, so it does not touch the main bottleneck); five-row strips of x alone (H.8), dropped: 0.0135 at 34 M rows, where an earlier form with two generations, dropped as well because it flattened, had 0.0088 at 38 M (I.1).

**Machines.** The bottleneck is the number of rows, 3 to 5·10¹⁰ or more on all windows (2026-12-31; before: 1 to 2.5·10¹⁰). What a machine has to hold: about 14 bytes for a row in the working set on the card, 13.5 bytes for every row in main memory. In this order:

| idea | what it gives | state |
|---|---|---|
| **1. Settle with small moves** | a 16 GB card settles 4.9·10⁹ rows with 5.5 % of them on it: no row violated by more than 0.01, value within 5·10⁻⁵ of 0 | ☑ the rule for every solve that goes on near 0 on the same table, and every solve that ends near 0 unsettled goes on that way by itself (`near_zero`, `wants_tail` in `search/marked_rowgen.py`). The second was needed for `302`: its loop solves on only under `ETA_STOP`, 5·10⁻⁶ in its first jobs, which no solve reaches (now 5·10⁻⁵, as in `296` and `306`, from its next job on) |
| **2. Fewer rows on the card** (K.4) | if 2 % do, 1.3·10¹⁰ rows fit a V100, whose queue is the short one (our jobs waited seconds to 4 h; A100 slices are estimated for January) | ☒ 2 % are too few, 5 % by detours nearly settle (4f) |
| **3. Vertex data with the pieces** | keys and blocks (12 of about 20 bytes a vertex) go to the card with the rows that read them: looks at 7·10⁸ vertices would not fit 16 GB otherwise | ☑ from 4·10⁸ vertices on; tested against the old way |
| **4. Two or three cards in step** (K.8) | twice or three times the working set. V100 nodes have 2 or 3; the scheduler's estimate is the same for two cards as for one, two days later for three | build if K.4 says that 2 to 5 % are too few |
| **5. Rows from disk** (K.5) | main memory for the vertices only. Measured: 1.5 GB/s from scratch with 4 readers, so 2.5·10¹⁰ rows (125 GB) take about 85 s a pass; a look has up to 40 passes, so each portion must be settled while it is on the card. The node's own disk is a spinning one, too slow | build for more than 1.2·10¹⁰ rows on a V100 node (180 GB) or 3·10¹⁰ anywhere |
| **6. Shards as jobs of their own** (contracts) | right for whatever only reads the solution: integer check, independent check, Lean (done so already) | not for the solve: φ, u and Θ are shared by all shards, so no shard's answer counts before all agree |

### 4f. Native code and compression (2026-12-30)

Measured on unit `302` (78 282 windows, 4.9·10⁹ rows). **One round takes 105 minutes, and the iterations on the card are 18 of them.** Merge 27, split 28, build 8, load and start 5, iterations 18, the looks at all rows and their set-up 19. So the kernels are not what holds a round up; the steps around them are.

| part | before | what was wrong | now |
|---|---|---|---|
| **masses** (`csrc/marked_defect.c`, once in a merge, once in a split) | about 11 minutes a time | C already, but it mapped 25 GB of rows on scratch and a file of 4 bytes a row for 2·10⁷ multipliers, and waited for pages | ☑ **40 s**: the rows stream through in pieces, the multipliers come as two lists |
| **choice of the split** (`separate`) | about 13 minutes | numpy, one core, over arrays of 64 numbers for each of 7.9 M contexts, 48 times | ☑ C, state by state (`csrc/marked_separate.c`): on 61 871 windows 0.3 s instead of 98 s |
| **the looks at all rows** | 5 to 6 minutes each | picking the nearly tight rows with torch took 20 times as long as the pass itself | ☑ one kernel (`csrc/marked_near.cu`): 0.26 s instead of 2.03 s a pass on 417 M rows; on 6.2·10⁹ rows a pass takes 5.6 s, twice as fast a row as before |
| **build and prune**, twice a round | 8 minutes | two programs, about 90 passes over all rows, 25 GB to the disk and back | ☑ one program that counts (`csrc/marked_build.c`): on 70 074 windows 35 s instead of 82 s, same files |
| **carrying a point** to a new table, twice a round | 4 minutes | numpy, one core; files read page by page | ☑ C (`csrc/marked_carry.c`): half the time on 70 074 windows, same numbers |
| **set-up** of the rows for the card, three times a solve | 2 minutes each | images of blocks by shifts, sorting where a table does, a search in the long direction | ☑ 66 s on a table a quarter larger |
| transfer and kernel one after the other in a pass | – | they could overlap | ☒ no gain: 0.43 to 0.50 s a pass with, 0.49 without; the bus gives 12.3 GB/s |
| **settling h and choosing the rows** before every stretch | 4 to 6 minutes on 6.2·10⁹ rows, half of a solve | 40 to 60 passes over all rows, 31 GB each | ☑ **shortlists** (`csrc/marked_short.cu`, `SHORT=1`): φ, u and Θ stand still meanwhile, so one pass picks for every vertex the rows close to its worst one, all sweeps run over those on the card, a last pass checks: 3 passes. 417 M rows: 5.7 s instead of 35 s; a whole solve 140 s instead of 261 s, as good; on all windows they have no room, there the sweeps stay passes over all rows and the trimming is done on lists on the card (`csrc/marked_lists.cu`): 359 s to the first iteration instead of 616 s on 7.45·10⁹ rows |
| **the merged table** between merge and split | 6 to 9 minutes on 7·10⁹ rows | it was built in full, but the split reads only its vertices, the rows with a multiplier and what a split would cost | ☑ not built any more (`csrc/marked_quotient.c`, `SPARSE_MERGE=1`): 8 s instead of 47 on 417 M rows, the same split table |
| memory of a vertex in the passes over all rows | 19 bytes of the card | h in double precision, and numbers of the sources kept for all pieces at once | ☑ 10 (`slim_pass` in `csrc/marked_lists.cu`, `SLIM`): room for 10⁹ vertices on 16 GB, about 2.4·10¹⁰ rows |
| memory of a vertex on the card | 72 bytes | double precision where the numbers are made anew in every iteration | ☑ 48 (`COMPACT=1`): same values, iterations 10 % faster, 14 % less in all on 417 M rows |
| **memory of the iteration, second round** (2026-12-31) | 14 bytes a row, 48 a vertex, 3.7 GB besides (9.9·10⁹ rows) | the multipliers at the restart point were stored for every row, though 91 % of them are 0; every number of a column twice, once in double precision; six entries of 9 bytes for each block | ☑ about 10.7 a row (a bit, and a list of those that are not 0), 40 a vertex (the restart point and the difference to it, both in single precision, together as good as a double), three numbers a block; the averaged point has the room of another array while it is looked at. Same iterates as the double layout. 6.4 to 6.7·10⁸ rows on 16 GB instead of 4·10⁸ |

**What limits this node now** (100 GB, V100 with 16 GB; 2026-12-30). A table of n rows has n/24.5 vertices, and 1.18 n rows before trimming.

| | takes | room for |
|---|---|---|
| builder, normal | 5 bytes for each row before trimming, 32 a vertex | 1.2·10¹⁰ rows |
| builder, lean | 1 byte for each row before trimming, 32 a vertex | over 2·10¹⁰ |
| solver, main memory | 1 byte a row, 2 bits for its mark, about 40 a vertex, 16 for each near row in a list | 2·10¹⁰ (solved, 2026-12-31) |
| solver, passes over all rows | 10 bytes of the card a vertex | 2.4·10¹⁰ |
| solver, iterations | about 4·10⁸ rows on the card; 6.4 to 6.7·10⁸ in the layout of 2026-12-31 (measured on 1.29·10¹⁰ rows, 14.5 to 14.9 GB) | 5 % of 8·10⁹ rows; of 1.3·10¹⁰ in the new layout (K.4: 5 % nearly settled on a small table, 2 % did not) |

So the last line is what binds from about 10¹⁰ rows on: the table still grows, but its last solve, the one that has to settle, may need the 40 GB card of unit `296`.

**Compression.** The targets are 4 bytes a row, the letters 1. A sample of 73 M rows:

| | bytes a row (raw: 5) |
|---|---|
| LZ4 as it is | 1.52 |
| LZ4, targets as differences to the last row with the same letter, by byte planes | 1.21 |
| zstd −1, the same | 0.80 |

- **Main memory and files: worth it, 4 to 6 times smaller.** 2.5·10¹⁰ rows take 125 GB now and would take about 30, so a node with 180 GB could hold them. LZ4 is fast enough to be unpacked by the CPU while the card works. To be built when a run needs more than about 1.2·10¹⁰ rows on such a node; before that main memory is not what binds.
- **Better than any codec: the targets are not stored at all.** ☑ *(2026-12-30, `NODST=1`)* The target of a row is the table's entry for its source and letter, in one of two orientations, and the vertices are numbered in the order of their keys. So 4 of the 5 bytes follow from the other one. The card works them out as fast as the bus brings the stored ones (417 M rows: 0.24 s a pass against 0.26 s), and all programs of the loop give the same results without them. Main memory and files: 1 byte a row, 2·10¹⁰ rows in 20 GB where they took 100. The builder can do without them too (`LEAN_ROWS`), 1.4 times slower.
- **On the card: no general codec.** Every iteration reads every row in the working set, and nvCOMP's LZ4 unpacks at tens of GB/s on a V100 where the kernels read the memory at hundreds. What helps there is a tighter layout: a vertex takes 72 bytes, 4.5 rows of 14 bytes hang on it, and the numbers of φ take 4 GB. With single precision for what is made anew in every iteration and the history looked up by block, 72 become about 48: **about 40 % more rows on the same card**. ◐ to be built beside the old kernels, which running jobs use.
- **Assembly:** no. The loops that are left wait for memory, not for instructions; the compiler's AVX2 is enough.

**All windows on this node (2026-12-31).** Value of the tables (mean of both estimates; the solves settle on their near rows from 1.29·10¹⁰ rows on, rows outside stay violated, so these are no bounds):

| rows | states | value | falls like rows^−x, x = |
|---|---|---|---|
| 9.92·10⁹ | 1.19 M | 0.00118 (not settled) | |
| 1.295·10¹⁰ | 1.41 M | 0.00109 | |
| 1.636·10¹⁰ | 1.64 M | 0.00096 | 0.55 |
| 1.999·10¹⁰ | 1.87 M | 0.00084 | 0.70 |

A line through the last two reaches 0 at 4.4·10¹⁰ rows; on 61 871 windows the value 0.0008 came at 0.63 of the rows with which the loop first showed 0, which would be 3.2·10¹⁰ here. So `296` and `306` may grow to 5·10¹⁰ rows: no stored targets in any stage
**The forecast is worse than that (2026-12-31, 09:50).** Unit `296` has 0.000783 at 2.30·10¹⁰ rows and about 0.00072 at 2.47·10¹⁰ (still solving). Through the last four to six values a straight line in the rows reaches 0 at 4.7 to 6.2·10¹⁰, a line in the logarithm of the rows at 9 to 14·10¹⁰, and the slope as a power is
−0.55 to −0.65, no steeper than before. The same two lines, drawn at values between 0.0008 and 0.0018 on the sets that closed, came out too low: 53 660 windows closed at 1.15 times, 61 871 at 1.5 to 1.7 times what they said. So **5 to 15·10¹⁰ rows**, and the limit of `296` and `306`, 5·10¹⁰, is probably too small. What follows from it:
(1) a smaller table for the same value (N.6, G.12) is worth more than any storage; (2) beyond 5.5·10¹⁰ rows the 31-bit vertex numbers end, and N.7 and N.4 are then needed together; (3) Lean's time, proportional to the rows, makes N.9 and a faster test (I.3) part of the plan.
*Checked at 18:55 the same day:* the tables of 2.92 and 3.72·10¹⁰ rows gave 0.00061 and 0.00050 on their near rows. The logarithm had said 0.00050 for the last one, the fixed power 0.00059, and the slope as a power is now about 0.9 (0.5 up to 2.3·10¹⁰ rows). **That speaks for the logarithm, with 0 near 8 to 10·10¹⁰ rows**; it is no proof, because a power law with the new slope fits the last five tables just as well.
(`NODST=1`; the exact step too since 2026-12-31). The independent check counts a strip and the same strip upside down once where memory asks for it (`FOLD=1`, 2026-12-31; it first tests that every weight is the same upside down): 134 GB at 2·10¹⁰ rows, 321 at 5·10¹⁰, half of before, so `296` can check its own tables up to about 4.8·10¹⁰ rows.

**What merging may cost.** With value ~ rows^−x a merge that gives up the share c of the value for the share s of the rows pays if c < x·s. On 53 660 windows x is 6 to 8, and the loop settles at 0 with 17.1 M rows at the price 1.2, where the price 0.25 first showed 0 at
20.7 M. The loop now measures x and uses it as its price (`MERGE_MOST`). (Corrected 2026-12-31, 11:43: used too early, this stopped the growth of unit `296` at 2.3 to 2.5·10¹⁰ rows; now only from x = 1.5 on, measured over at least 15 % more rows.) On all windows x is still small, so the gain comes only near the end.

**How few rows on the card (K.4)**, 61 871 windows, 103 M rows, value 0, from the 52 M-row point, 31 000 iterations: 5 % by detours −0.00024 / −0.00018 with 9 rows violated by more than 0.01; 5 % by slack −0.0064 / −0.0059 with 23 M; **2 % by detours 0.0040 / 0.0009 with 29 495: too few.** So plan with 5 %: 1.3·10¹⁰ rows need about 24 GB on the card as it is, about 17 GB in the tighter layout.

### 4g. Evaluation of [CP] (2026-12-31)

[CP] (`paper/allperiod_05_code_potentials_roadmap`, 31 December, written against `bc30e9a`) asks whether better compression, neural codecs with bits-back coding included, or learning can push the size further. Its answer, "what is determined should be worked out, what only
has to be valid may be coded loosely", is right, and so is its main warning: **storage is no longer the first obstacle**. Its plan letters are N.

| [CP] | our view |
|---|---|
| **N.1, the check in one pass from given vertices, potentials and block weights** (its §8.1) | **adopted, and built the same morning.** Half of it was there: `search/marked_lean_close.py` gives the blocks that no oscillator has weights of their own, so that every allowed step needs its inequality and nothing is said about infinite paths. New in `csrc/marked_check.c`: `CLOSED=1` finds the potentials without keeping a step (17 bytes a vertex once the vertices are found), and a mode `list` reads vertices and potentials from two files and looks at every step once, in any number of parts. Tests: on 53 660 and 70 074 windows both say the same as the old check; 70 074 windows, 584 M steps from 35.9 M vertices: the pass takes **34 s and 2.1 GB**, half of that the table of the block weights, where the search with all steps kept took 617 s. On random weights one changed potential, a missing vertex, an unsorted list and the weights of a smaller η are refused. At 4.4·10¹⁰ rows about 30 GB in place of 290. The list of the blocks that no oscillator has, which its weights need, used to come from the check with all its steps kept; the pruning of the graph now writes it (`GRAPH.gone`, csrc/marked_build.c), and on 53 660 windows it is the same list, all 1 317 564 blocks in the same rounds. **So the check that needs 290 GB is no longer needed at any size.** It also gives Lean its input, so a certificate of 4·10¹⁰ rows needs these lists anyway |
| **N.2, N.3, how wide are the margins; potentials in 2 bytes** | **later, if at all.** Theorem 4.2 (anything within half the margin is valid) is correct and useful. But no program is short of room for potentials now: `296` has it up to 5·10¹⁰ rows, the one-pass check takes 16 bytes a vertex from a file, and what the Lean processes share (12 bytes a vertex, 21 GB at 4.4·10¹⁰ rows) is mapped once a node. It becomes useful for a V100 or beyond 5·10¹⁰ rows, as N.7 |
| **N.4, 16-bit corrections, multipliers only where not 0, short targets on the card** | **the reserve, as [CP] says.** Measured in unit `296` today: 1.92·10⁹ working rows, 7.8 % of its 2.47·10¹⁰, at 36 GB of the card. The same number is 4.4 % of 4.4·10¹⁰ rows, and 5 % nearly settled in K.4 where 2 % did not. So the card should be enough until about the forecast size, and may not be beyond it. A warning from our own mistake: `COMPACT` was estimated at 40 % and gave 14 % of the card. Short targets first, since they change no number of the iteration |
| **N.5, learned choice of the working rows** | only together with N.4, if the card binds. Its test is cheap and honest (99.9 % of the mass with two thirds of the rows that slack needs) |
| **N.6, learned memory** (its §7.2) | **the most interesting part, since only this makes the table smaller**, and a table of 13.2 M rows is known to exist where the loop needs 17.1 M (G.12). First a **census that needs no training** (2026-12-31): the multipliers of a solved table as a chain, and for every state how well upper and lower readings are told apart. The raw numbers flatter a longer look: with 1, 2, 3 letters of the past two classes a state separate 1, 2.5 and 4.0 times as much, but most of that is what earlier letters had told already; what is new is 1, 1.75, 2.2 times (12.9 M rows, 53 660 windows; 1.55 with two letters on 54 M rows, 61 871 windows). **Result (11:25): the loop with that rule saves 0 to 7 % of the rows at equal value and is not adopted, see the plan.** **What a split gains** when it is judged by the next two letters instead of the next one: **1.24 times** the present rule on the first table, **1.13 times** on the second; states at which the present rule sees almost nothing carry 12 % and 3 % of it. So the greedy rule is not blind, and there is little for a network to find; but the best 1 000 splits of the longer look gain 1.4 times those of the present rule, for a small change of the program. That rule is being tested in the loop, not the network |
| **N.7, no letters, keys as lists by state** | only for a run beyond 5·10¹⁰ rows; there the 31-bit vertex numbers end as well |
| **N.8, separated certificates** (h as a sum over the two sides) | not run. Everything of this kind lost most of the value here (S.7, I.4), and [CP] expects the same |
| **N.9, shrink a closed table before the check and Lean** | **adopted as the order of things after a 0 on all windows:** first integers and the check of the table as it is, since that settles the question; then shrink (G.12), then Lean, whose time falls with the letters |
| **No neural codec for rows, letters, targets, keys; no general codec on the card** | agreed: they are functions of the table |

### 4h. If the table alone does not finish: two ideas measured (2026-12-31)

If the value of all windows follows the power law and not the logarithm (G.11, log 11:43), more rows alone do not end the proof. Two ways to help the table from outside were measured on the solution of unit `296` with
2.47·10¹⁰ rows (value 0.000726). Neither is built.

| idea | verdict |
|---|---|
| **Common windows by strips, rare windows by an argument in a finite patch.** Certificate A: density excess ≤ c · (frequency of windows outside a closed set). Argument B: every configuration pays at least c for each such window | **Stopped by logic, not by numbers: B alone is already the conjecture**, and a stronger form of it, so A adds nothing. With an allowance in B it becomes adding certificates, which lost most of the value before (4c). The numbers would have left room: the solution asks for c ≥ 0.022 outside 53 686 windows and ≥ 0.060 outside 78 298, while every real pattern on cyclic tori up to 27 cells pays at least 0.158 and 0.25 |
| **Consistent 5 × 5 blocks as extra conditions on the window frequencies** | **No help.** The window frequencies of that solution, symmetrised, agree up to 0.00004 (sum of all differences) with those of a law of x on 5 × 5 blocks that is the same on its upper and lower four rows and on its left and right four columns. So no condition of this kind can move the value noticeably. What is unreal about the solution is not in the frequencies of single windows; whether it is in the joint law with the third generation was not tested |

What the first measurement is good for: **26 windows outside the set of 53 660 (16 outside 78 282) occur in real oscillators of density 1/2**, so no argument may charge for them. With these in the base set the
solution still puts 3.3 % of its mass on rare windows (1.2 % outside 78 298): windows that no pattern of density 1/2 on up to 28 cells has.

### 4i. Evaluation of [PR] (2026-12-31)

[PR] (`paper/allperiod_06_perioid_reductions_roadmap`, 31 December, written against `23179f1`) asks which mathematics makes the table itself smaller. It knows our measurements well and takes the right question: the rows, not their storage.

| [PR] | our view |
|---|---|
| **R.1, move constants between the potentials before states are compared** (its §8, target E) | **correct, and it found something real, but it makes the loop worse: not adopted (2026-12-31, 14:35).** `marked_coarsen.py` charges a family for the whole difference of its members' φ, though a constant between two members can go into h for nothing. That constant is most of the charge: all possible merges cost 2.26·10⁻³ as charged and 0.30·10⁻³ without it (53 660 windows, 1.80·10⁷ rows), 1.34 against 0.23·10⁻³ on all windows (1.48·10⁹ rows). At the price 0.25 one pass would free 15 % of the rows instead of 6, and 34 % instead of 22. Built as `OFFSETS=1` (off), tested: every row keeps its residual, silent steps included. **In the loop on 53 660 windows** it needs 12.5 M rows for 0.0025 / 0.0028, where the present merge has 0.0023 / 0.0024 at 11.4 M. With at most 11.5 M rows, twelve rounds end at 0.0040 (10.8 M rows); the present merge is at 0.0013 / 0.0018 (11.3 M) after five. The charge counts only rows that have mass now, so a fresh split looks useless and is taken back, though it is what the next split builds on. The constant is a sign that the solver has begun to use a split. Left to try: closed tables, where nothing is to be built on any more (shrinking before Lean) |
| **R.2, slack budgets: merge only what the slack allows, with a certified loss** (its §9, target F) | **not built: solving again covers it.** `marked_shrink.py` merges and then solves the smaller table anew, which allows every choice of potentials and not only those that the frozen slack permits; it took a third off the closed tables (G.12). A certified loss without a solve would matter if solves were dear; for a table of 10¹⁰ rows that reaches 0 it may be, so it stays as a remark there |
| **R.3, can the present solution be carried through a split? A flow on the old table** (its §4 to 6, targets A to C) | **correct, and small enough: the rows with a multiplier are 0.11 % of the table** (3.31·10⁷ of 2.92·10¹⁰, start of round 4 of unit `296`), so the question for a joint split of all states has some 10⁸ unknowns and fits on one card. What it can tell is limited. A "yes" says that *this* solution survives, and every split so far did lower the value; a "no" gives a price for each split, that is, another ranking of the splits, and three rankings (G.7, N.6, by mass) were within 7 % of each other. **Later**: worth building if the value stops falling under splits (the power law of G.11), because then a "yes" for the joint split of *all* states would prove that one more letter of memory does not help, which no loop can show |
| **R.4, the split table's value from inequalities on the old table** (its §7, target D) | **a reserve for the last round only.** With all prices free it is the split table itself, with its rows made while they are read: that would save the 6.8 bytes a row of the node's memory for one round, which is what stops `296` at 4.5·10¹⁰ rows. With few prices (at most 32 in its test) it needs luck: I.4 shows how much is lost when a joint split is replaced by sums |
| **R.5, rows that are tight for every certificate at 0** (its §10, target G) | **not now.** Real patterns of density 1/2 read few of the rows: 126 windows on tori up to 28 cells, against 5.4·10⁵ tight rows in the last exact stage. The exact stage finds its tight rows; what costs time there is the rows near them. As a test of signs it would add nothing to the two independent checks |
| **R.6, consistency over three generations on 5 × 5 squares** (its §11, 12, target H) | **the best of its "beyond the table" ideas, but its own negative control is the point:** by its target H (not proved here, but the gluing is plain) 5 × 5 blocks of one generation can always be joined to the triples (x, y, z) unless the rules on the rim are used, and those need 7 × 7 squares. So our test of 12:50 could not be extended cheaply. It adds a constraint, and the evidence so far (A.5, H.6, H.7) is that the ties suffice and memory is missing. **Later**, with R.3: if one more letter is shown not to help, this is the next thing to try |

## 5. Strategy

**One sentence: keep the period-2 proof where the pattern has period 2, let a coarse memory handle the places where it does
not, link the two by marks and pair ties, and store vertices instead of rows.**

1. **The sea.** On strips without marks everything is a period-2 strip. There a table that closes period 2 on the window set is used.
2. **The defects.** A row pair carries the mark d = x xor z of its two cells. Next to a mark a run falls back to a short memory
   (a few letters with their marks). Memory is added only where the dual asks for it *near marks*.
3. **The link.** Pair ties Θ(x, y) − Θ(y, z) and coupling on (x, y, z) blocks; the wide tie of x and y as before.
4. **The measure.** The least price λ for which χ − λ·[defect] has a certificate with η = 0. λ ≤ 0 is the conjecture. Every intermediate
   point proves density ≤ 1/2 + η/2 + (λ/2)·(defect frequency).
5. **The machine.** Regenerated rows, so that one card holds several 10¹⁰.

**Decision taken (2026-12-27).** Marks grown from nothing are worse than two generations (0.0067 at 8.4 M rows on `near90c`, against 0.003). A closed sea with a short
memory at defects is a different matter: it closes 53 660 windows at once.

**Decision changed (2026-12-28).** On *all* windows the memory has to be chosen on this problem, not taken over from period 2. Measured: over two period-2 tables whose own values are 0.0049 and 0.0029
the marked programme has about 0.0073 and 0.0069, so a better sea helps little; half of what one more letter would separate sits at the states next to a mark, which unit `295` leaves at three letters.
Unit `295` may therefore stop well above 0. A tiny sea (160 M rows on all windows) starts at 0.0096, and the multipliers say where to add memory: 5 % more rows separate 60 to 70 % of the mismatch.
So the main line is the growth loop P.6: first here on 16 GB, then on a large card from the table found here.

**What rounds 20 to 24 say (2026-12-28).** The loop alone will not reach 0 on one card: the value falls like rows^-0.2. Of what is left at round 22, 76 % is there without any defect, so more memory at defects alone could not bring the value
below 0.0029. A sea that is closed (value 0) but small is what is missing; P.9 asks how small it can be.

## 6. Plan

Status: ☐ not started, ◐ in progress, ☑ done, ✗ closed. Letters as in [AP].

| # | task | decides / stop when | status |
|---|---|---|---|
| **L.1** | period 2 in Lean: units `288a`–`f`, `288` | the period-2 theorem | ☑ `oscillator_density_period2` (`GolDensity/Period2Half.lean`, 2026-12-27) |
| L.2 | density ≤ 0.502770961 for every oscillator in Lean: units `293`, `294a`–`h`, `294` | a new bound for every period | ☒ replaced by L.4, which gives more for less (`293` had passed) |
| **L.4** | **density ≤ 0.502217874 for every oscillator in Lean**: marked certificate on all windows, no hypothesis about windows (`GolDensity/StripMarkedAll.lean`); weights for the blocks that the checker prunes (`search/marked_lean_close.py`); export `Osc6` | a new bound for every period, and the path that a certificate with η = 0 would take | ☑ **2026-12-30**: `oscillator_density_Osc6`, 2 121 modules, 201 core-hours, standard axioms (`results/lean-all-Osc6`) |
| **L.5** | *ours (2026-12-30):* **Lean's certificate check with both ties on four columns** | every table since round 35 uses the ties, and units `302` and `296` too; without it a certificate at 0 on all windows would have no way into Lean | ◐ **works from the certificate to the kernel**: `oscillator_density_of_pack_ties` (`GolDensity/StripTiesFast.lean`, standard axioms), exporter with the records of the ties (`search/marked_lean_export.py`). On 53 660 windows (13.2 M rows; 3 576 507 vertices, 29.3 M letters) all data modules and 13 blocks of every kind pass, and the last theorem has its form. ☑ **Unit `303`: density ≤ 1/2 in Lean on 61 871 windows** (`StripRegular.W61871_density`, 88.3 M letters, 41 core-hours, standard axioms, `results/lean-marked-61871`). ☑ **Unit `304`: density ≤ 1/2 in Lean on 70 074 windows** (2026-12-31, `StripRegular.W70074_density`, 474 M letters, 2 422 blocks, 128 core-hours, standard axioms, `results/lean-marked-70074`) |
| **L.6** | *ours (2026-12-30):* **every configuration, not only oscillators, from a marked certificate**, with or without the ties ([SB] Remark 4.4; `GolDensity/StripMarkedOrbit.lean`: `MPack.longtime_of_pack_ties`, `MPack.longtime_of_pack`) | with η = 0 on all windows it gives long-time density ≤ 1/2 for every configuration, more than the conjecture asks | ☑ proved, standard axioms; applied to `Osc6` in `GolDensity/OrbitDensityMarked.lean` (`longtime_density_Osc6`, ≤ 0.502217874) |
| **L.7** | *ours (2026-12-31):* **rows inside the blocks**, for certificates of 10¹⁰ rows and more (`GolDensity/StripTiesRows.lean`, `ROWS=1` in `search/marked_lean_export.py`) | the format of L.5 puts all rows into tables that every Lean process loads (3.5 GB at 4.2·10⁸ rows, so some 300 GB at 4·10¹⁰) and has 28 bits for a target; `296`'s table has 8.9·10⁸ vertices already | ☑ **theorem proved** (2026-12-31, standard axioms): a row only has to *have* a target for which it holds, so a block brings its own rows, 44 bits each, targets up to 2³². `oscillator_density_of_pack_rows`, `longtime_of_pack_rows` (every configuration). What is shared shrinks to the potentials, 12 bytes a vertex. The time stays: some 10 % less than the old test on tables that evaluate their index first (1.56 against 1.71 s for 3 324 letters). **A complete certificate in this form is checked** (53 660 windows, 1 103 blocks, 15.7 core-hours, standard axioms; `results/lean-marked-nd90-rows`). The exporter holds no row, and a `lean-blocks` job can write each block just before it checks it and delete it afterwards (`make` in the manifest, `VLATER=1`). From 2²⁸ vertices on the first vertices get the first numbers (at most 1.7·10⁷), since Lean's table has 28 bits for them. **The exporter at 2·10⁹ vertices** (2026-12-31): the C program needs about 85 GB (computed from its arrays); the Python part held some 56 bytes a vertex, 110 GB, and now reads the vertices from the files piece by piece (0.1 GB besides the mapped files with 2·10⁷ vertices, 17 s; so about half an hour for 2·10⁹; same modules as before in both formats). **The blocks on the disk:** 200 bytes a vertex, of which the rows are a small part; with raw literals 36 % less (2.20 to 1.41 MB for a block of 8 192 vertices, same theorem, same time), so about 0.6 TB instead of 0.8 at 2·10⁹ vertices and 5·10¹⁰ letters. **The last module's chain** is no obstacle: 8 000 steps in 7 s; choose `PER` so that there are at most some 15 000 blocks (about ten minutes each). **Memory of the last module:** 1 103 blocks add 8 MB of its own and 0.7 GB of address space, so 15 000 blocks are no obstacle |
| L.3 | checker for every period that folds the vertical flip | half of every later Lean check; before any export above 10⁹ edges | ☐ |
| **A.1** | time defects on all torus cycles (`DEFECTS=1` of `csrc/cycles.c`) | a density-1/2 cycle with defects refutes the Peierls inequality in time | ☑ **none up to 32 cells**: 290 lattices, 50 986 cycles with defects, none of density 1/2 or more; a defect costs at least 1/6 of its frequency (1/5 on 29 to 32 cells) (unit `301`, 2026-12-29, `results/cycle-defects-32`) |
| A.2 | the two-generation value v on cylinders of circumference 7, 8 with a tie on three rows | above 1/2: the third generation is a necessity ([AP] question 9.1) | ☐ |
| A.3 | is the closed period-2 table definite? | base of the sea on all windows | ☑ **no** |
| A.3′ | close period 2 on all windows once more with a definite, total table (base = last letters, no rejected words), or let a rejected word reset the run | the sea for all windows; needs about 10⁹ rows unfolded | ☐ cluster |
| A.4 | rows of the marked programme on all windows | input for P and Z | ☑ 21.6·10⁹ plain, **4.57·10⁹** when the sea is left before a defect |
| **A.5** | can the marked programme reach 0 at all? With unlimited memory it bounds the mean of x + F(x) − 1 + Θ(x, F(x)) − Θ(F(x), F(F(x))) over all configurations x (`docs/marked_strips.md`); annealing on tori against the tie of the loop (`csrc/tie_anneal.c`) | a real pattern above 0 for every Θ would end line P | ◐ none: 0 is the best on 11 of the first 13 sizes up to 14 × 14, below 0 on two; +0.30 without a tie. What is missing is memory, not the tie. **Next (2026-12-29):** the same search with 10 000 replicas on the card (`csrc/tie_anneal.cu`), by turns with an LP for the best tie against all real patterns found (`search/tie_real.py`): a value above 0 there would be a proof that no table reaches 0 with this tie. First runs with round 24's tie: 0 and nothing above on seven tori up to 12 × 14, 71 680 runs; one oscillator of period 2 on 10 × 10 beats it by 0.0005 in one phase and loses as much in the other, so the tie is slightly off, not the method. **Done:** 36 searches on 12 tori up to 20 × 20: after a change of the tie by at most 0.0066 no pattern is above 0. No obstruction found (evidence up to about 14 × 16; larger tori are searched too thinly) |
| **P.1** | builder for marked strips of every period: marks, (y, z) allowed, both ties | stop if the short-memory count on `near90` exceeds 5·10⁷ rows | ☑ 0.3–2.9 M |
| **P.2** | the one LP on all windows (unit `295`); before: value against rows on `near90` (baseline: table of section 3), then `m99` | go on if `near90` closes below 5.5 M rows and `m99` below 2.6·10⁸ (half of today's) | ◐ sets of section 3a close; `295` ready. Second way, for a 16 GB card: a working set of rows and the windows in 12 stages (`search/marked_work.py`): stopped at stage 3 (value 0.0136), a stage takes over an hour |
| **P.6** | growth loop on all windows (`search/marked_loop.py` with `PRUNE=1`): solve, merge the states whose memory does not pay (`search/marked_coarsen.py`), split those where the multipliers of the two strips that share a row pair disagree, lift, solve | value against rows tells how many rows 0 needs. If it flattens above 0: decode the fake (P.3) | ◐ **All windows, 2026-12-31: 0.00084 at 2.0·10¹⁰ rows** (4f, no bound). **Reaches 0 on 53 660 windows** at 19.6 M rows (exact, checked; closed table 30.9 M) and **on 61 871 windows** at 160 M rows (floating point; closed table 404.8 M). **All windows: 0.0042 at 608 M rows (round 20), exact and checked: density ≤ 0.502217874**; round 24: density ≤ 0.501856693, exact and checked; round 25: density ≤ 0.501791686, exact and checked; round 30: density ≤ 0.501534157, exact and checked; round 33: density ≤ 0.501394146, exact and checked; **round 35, with the ties: density ≤ 0.501056828, exact and checked**; 0.0039 at 798 M rows (round 21), 0.0038 at 949 M (22), 0.0037 at 1 112 M (23), 0.0036 at 1 296 M (24), 0.0034 at 1 367 M (25), 0.0033 at 1 610 M (26), 0.0032 at 1 812 M (27), 0.0031 at 2 044 M (28), 0.0030 at 2 281 M (29), 0.0028 at 2 548 M (30), 0.0028 at 2 890 M (31), 0.0027 at 3 273 M (32), 0.0026 at 3 681 M (33; the values in floating point). It falls slowly, about like rows^-0.29 from round 25 to 33; the steps scatter between rows^-0.24 and rows^-0.37, with no trend to be read from them. These rounds do not tell whether the limit is 0. 76 % of round 22's value (0.0029 of 0.0038) is there on patterns without a defect |
| **P.7** | the solve on nearly tight rows (`search/marked_rowgen.py`, `ROWGEN=1` in the loop): all rows in main memory, the card holds those that can carry a multiplier | tables several times larger than the card: 798 M rows with 88 M on the card, 7 GB | ☑ in the loop; ☑ the closed table on all windows (4.47·10⁹ rows, the programme of unit `295`) on the 16 GB card: unfinished, but its dual rises from 0.0032 to 0.0037 (primal 0.0019, not converged), **so it does not look like 0** |
| **P.10** | ties on four columns that cost no rows (`TIME_WIDTH=-5`, `docs/marked_strips.md`): Ψ(x on 4 columns, y on 3) between generations, and a function of (x, y) on 4 columns that is odd under the mirror image | keep them if the value falls by more than 5 % on the same table | ☑ **Round 20's table: 0.0042 → about 0.0036**, what 1.8 times the rows would give. Solver, integers and independent check know them; exact and checked there: density ≤ 0.501956702 (0.502217874 without). Round 35 (4 803 M rows), the first with them: about 0.0018 (not fully converged) where 0.0024 was to be expected; its bound, from a point with 0.00211, is exact and checked: density ≤ 0.501056828. Lean: soundness proved (`density_of_four_column_ties`); the finite tests of a certificate do not know them yet |
| **G.11** | *ours:* **the ladder**: rows until 0 on growing window sets, with and without the ties of P.10 | the yardstick for every change of the method, and the forecast for all windows: go to a large card when the ladder says that 0 lies within its reach (about 4·10¹⁰ rows on 141 GB) | ◐ without ties: 0 at 19.6 M rows on 53 660 windows, at 160 M on 61 871. With ties: **70 074 windows: 0 at 417 M rows** (floating point: 4·10⁻⁷, KKT 2.9·10⁻⁵, no row of all violated by more than 2·10⁻⁴; table and point in `runs/marked-closed-u2`), 0.0003 to 0.0004 at 314 M, 0.0008 at 245 M (read as 0 for an hour on 2026-12-29 from a solve that had not settled; the loop's stop rule now asks for KKT and for the violation on all rows). **78 282 windows (unit `302`, 2026-12-30): near 0 from 1.96·10⁹ rows on, not closed yet**: 0.00010 / −0.00007 there, −0.00012 / 0.00005 at 2.79·10⁹, −0.00017 / 0.00001 at 3.95·10⁹, −0.00012 / −0.00013 at 4.94·10⁹, where the worst row of all is still violated by 0.0033 (the rule asks for 0.001); solving on. On all windows 608 M rows give 0.0036. **53 660 windows: 0 at 20.7 M rows with the ties, at 21.8 M without** (same loop, 9 rounds each, both solved to KKT 3·10⁻⁶, no row violated by more than 1.3·10⁻⁵; an earlier run without: 19.6 M; 18.0 M rows with the ties: not decided after 40 000 iterations). There the ties save little: 5 % as the loop runs, a tenth after shrinking (G.12). **61 871 windows with the ties: 0 at 135.8 M rows** (KKT 2.4·10⁻⁵), and already at 103.2 M but for the solver's error (−1·10⁻⁵, KKT 1.1·10⁻⁴), where 127 M rows without them had 0.00004 and 160 M had 0: a saving of 15 to 35 % |
| **G.12** | *ours:* how much of a closed table is waste, and which rule of growth avoids it? (`search/marked_shrink.py`: merge a share of the rows, solve, keep it while the value is 0; `SHARE` in `search/marked_coarsen.py`; memory of a closed set used on the next one) | adopt a rule for unit `296` if it needs a tenth fewer rows on 53 660 and on 61 871 windows | ◐ **53 660 windows (2026-12-29): the closed tables shrink from 20.7 to 13.2 M rows with the ties and from 21.8 to 15.3 M without, value still 0** (within 1·10⁻⁵), where the loop's own table of 14 to 15 M rows has 0.0007 to 0.0014. So the size can fall by 30 to 36 %, and there the ties save 14 %. **61 871 windows: 70.9 M rows with the ties (from 103.2), 91.1 M without (from 160.2), both 0; the next smaller ones, 67.7 M with and 85.1 M without, were not decided in 20 000 steps. The ties save about 22 % there**, more than on the smaller set (`runs/marked-closed-small`). Merging a tenth of the rows in every round of the loop is far worse (0.0035 to 0.0039 at 17.6 M rows): **shrink at the end, not on the way**. Memory of the closed 53 660-window table on 61 871 windows: 0.0008 / 0.0017 at 54.1 M rows, against 0.0013 / 0.0020 at 55.9 M for the table from all windows (neither settled). **On all windows the memory of the closed 70 074-window table does not pay**: 0.00297 / 0.00298 at 1.48·10⁹ rows (KKT 10⁻⁵), where the loop on all windows is expected at about 0.00285 (its values without the ties at 1.37 and 1.61·10⁹ rows, times 0.86; not solved with them). So unit `296` keeps round 35's table as its seed |
| **G.13** | *ours (2026-12-30):* **a larger card on Great Lakes for the last step.** `gpu-rtx6000` has 96 GB a card and 1.5 TB of main memory a node; unit `296` has 40 GB (it stopped at 1.3·10¹⁰ rows as first written, now at 5·10¹⁰). Unit `302` shows what a full card does: at 4.9·10⁹ rows on 16 GB the value is 0 to 1e-4 (four solves between −7·10⁻⁵ and 1.3·10⁻⁴) and does not settle, because 2·10⁸ to 6·10⁸ rows are nearly tight and only some of them fit | go there if `296` ends above 0 or does not settle; queue now, because the wait is long | ◐ `AFTER=` in `search/marked_grow.py`: a unit begins with the newest round of another one (tested on 53 660 windows: begins with the other unit's round 8, four rounds of its own, 0 to 2·10⁻⁵ at 21 to 24 M rows; stopped then, the final stage had passed its test this morning). Units `305` (does the card work at all? small problem) and `306` (up to 5·10¹⁰ rows since 2026-12-31, goes on from `296`) are written; no job of ours has run on this card yet |
| **G.14** | *ours (2026-12-30):* **which rows go on the card.** Near 0 the nearly tight rows do not fit (unit `302`: 2.7·10⁸ of 4.9·10⁹, 5.5 %), and the solve does not settle. Rows were chosen by their own slack. But h outside the working set is settled anew before every look, so a row left out can be violated only if φ, u and Θ take away the slack of a whole detour: from the rows with a multiplier through the row and back. `DETOUR=1`: rows by the slack of the cheapest detour (shortest paths on the card, seconds) | adopt for `296`, `306` if it settles better at the same number of rows | ◐ **better on a small table, worse at full size.** On the closed table of 70 074 windows (417 M rows, true value 0) with room for 5.5 % of its rows and the units' settings, 17 000 iterations: value −0.00011 against −0.00072, worst row left out 0.09 against 3.0, rows violated by more than 0.01: 8 065 against 71.7 million. (It still does not settle there; with 11.6 % the old rule did.) **Rehearsal on the 4.9·10⁹ rows of `302`, from its last point (15:15 to 15:50): worse.** After 3 000 iterations 1.57 M rows violated by more than 0.01 (old rule on the same table 0.31 M from a worse start, 363 from a better one), after 8 000 0.00029 / −0.00042, KKT 7·10⁻⁴ (old rule after 7 000: within 2·10⁻⁵ to 2·10⁻⁴), then out of memory in the shortest paths. Likely reason: a nearly tight cycle far from the multipliers costs little by itself but has a long detour, so it was left out. **Not switched on in `296` or `306`.** Next: such cycles go into the core first (`TIGHT`), up to half of the working set; test on 70 074 windows running. ☑ Also found: the choice never took more than 8·10⁸ rows, a limit made for 16 GB; it now grows with the card (2·10⁹ on 40 GB), or `306` would have used a third of its 96 GB |
| **G.7** | splits ranked by gain Σ (√p⁺ − √p⁻)² for each added row (`RANK=gain`) | adopt if 0 is reached on 53 660 windows with fewer than 19.6 M rows, or a round's value falls by 2 % | ☒ **not adopted** (2026-12-29): on 53 660 windows, second round, at the same number of rows (9.9 M) the value is 2 % higher than with the ranking by mass, with the ties (0.0049 to 0.0054 against 0.0047 to 0.0053) and without (0.0052 to 0.0055 against 0.0051 to 0.0053); solves of 8 000 steps, not fully converged. Stopped there |
| **G.8** | how simple can the tie in time be? Families of a few features (`TIE=cells, x, sums, counts` in `search/tie_real.py`): an LP over real patterns by turns with annealing | a family is refuted when a mixture of real patterns stays above 0 whatever its tie is; a small tie that survives is a candidate for a proof by hand (conjecture 10.1 of [SB]) | ◐ **`cells` (the centre in x and F(x)) is refuted**, exactly: four real patterns, mean ≥ 34/789 for every such tie (`results/tie-families`, 2026-12-29). `x`: refuted too, see H.6. `sums`, `counts`: eight rounds of annealing, no obstruction, which says little |
| G.9 | stacked strips of the solution as starts for the annealing on 24 × 24 to 40 × 40 | a pattern above 0 for every tie ends the formulation | ☐ after G.8 |
| **G.10** | every orbit, not only oscillators, in Lean ([SB] Remark 4.4) | – | ☑ `longtime_density_Osc2` (2026-12-29) |
| **G.2** | how many rows does a certificate need if h is constant on groups of vertices? (`csrc/marked_pool.c`, on exact certificates) | build G.3 only if at most a fifth of the rows remain | ◐ **With h as the solver gives it: no.** On the closed certificate of 53 660 windows, cells = the last three letters, 96.7 % of the rows remain, for a slack of 0, 1e-5 and 1e-4 alike (2026-12-29). With h chosen anew for the pooling (`MODE 2`): no answer, it opened 2 674 cells in its first round and was stopped by its limit of 25 minutes. **Measured another way (2026-12-31): dropped.** For every vertex, the least slack of a path from the tight cycles through it and back (its width). Vertices of width up to 0.1 must keep their own value in any such scheme and have 25, 31 and 32 % of the rows (53 660, 61 871, 70 074 windows): this share does not fall as tables grow. With all others in cells of the last three letters at least 53 and 47 % of the rows remain (first two sets), and with this phi no potential was found for such cells within 250 sweeps. Groups that do hold (equal h within a margin) leave 83 and 78 %. G.3 is not built |
| G.4–G.6 | strip sampler at positive temperature, blind test, forecast | after G.11, see section 4a | ☐ |
| **P.8** | what the plane says about windows and blocks (`search/triple_sat.py`) | go on if it removes a third of the rows or any mass of the solution | ☒ 87 851 of 94 592 windows and 16.4 M of 18.1 M blocks exist: 5.5 % of the rows, none of the mass. Single strips of the solution are nearly real (87 % of those of 40 columns); what is missing is the memory by which neighbouring strips agree |
| **I.1** | *ours (2026-12-30):* two generations with light memory and ties of one generation (branch `two-generations`, `TWO=1`; section 4c) | adopt if at most half the rows of the marked loop give the same value | ☒ flattens: 0.0088 at 38 M rows |
| **I.4** | *ours:* a sum of certificates linked on the rows of a coarse table (`search/marked_sum.py`, same branch) | keep if the sum of two halves gives half of what the joint table adds | ☒ 1 to 2 % |
| **I.2** | *ours:* fine memory on one side of the strip, coarse on the other | – | ☒ not built (S.7, I.4) |
| **I.3** | *ours:* Lean checks all sources of a target in a few operations on big numbers (section 4c) | first the test of one piece of the 53 660-window certificate without its proof; build it if at least four times faster | ◐ **proved, gate passed** (62 to 82 µs a row against 276 to 333 on real blocks), **exporter built**; unit `309` is the test of a whole certificate |
| **I.5** | *ours:* half-steps through a vertex in between | – | ☒ 1.1 to 1.2 times the rows |
| **H.1** | R1 of [PC]: f and Θ from the graph of the pair classes (`search/marked_time_graph.py`) | keep as a stage of the solver if it saves 20 % of the time to a checked value, or reaches one that was missed | ☒ On 11.6 M rows (53 660 windows, an unfinished point: solver 0.0022 / 0.0024, value on all rows 0.003417 with h settled): f and Θ anew 0.003382, h again 0.003382, f and Θ again 0.003382. **It stalls after one step with 1 %** of the value, where the solver has a third to gain: the descent by turns stops above the optimum, as [PC] warns. Second table (13.2 M rows, a worse point): 0.00369 to 0.00318, then nothing. **Not a stage of the solver.** One step at the end of an unfinished solve is worth 1 to 14 % of a bound's excess, for one more pass over the rows: to be kept in mind for the next bound. The cuts from the time graph (its other use) are not tried |
| **H.2** | bits for a target's rank within its history, weighted by rows | build it if the host's peak falls by 25 % | ☑ measured (2026-12-29): a rank takes 5.9 bits a row on round 20's table (608 M rows; 6.5 on 186 M rows), at most 17; 69 % of the rows need 8 bits or fewer. The graph on the host would go from 40 bits a row to about 14. Of the loop's peak of 17 bytes a row that is about a fifth, under the gate; **not built now**, but it is the way to go for files, for the independent check and for tables above 10¹⁰ rows |
| **H.3** | mirror tie on (x, y on 4 columns, z on the two middle ones), hashed | keep if the value falls by 5 % on round 20's table and on a larger one | ☒ **not adopted** (2026-12-30; branch `mirror-tie`, `TIME_WIDTH=-7`, tested against its definition and on real oscillators). Round 20's table, all windows, 6 000 steps from the same point: 0.00357 / 0.00347 with it, 0.00362 / 0.00355 without: 1 to 2 % lower, what 6 % more rows would give, and a step takes 1.6 times as long. On the small ladder sets it can do nothing: it only sees rows with a defect, and these carry 0.09 % of the mass there (9 % on all windows, round 35) |
| **H.4** | which coefficients do two workers share? | build a split solver only if few are shared | ☑ measured (2026-12-29) on a table of 11.6 M rows, two workers. Cut by source, on the rows that carry a multiplier: 21 % of the h, 17 % of the φ and 20 % of the f and Θ in use are shared; cut by orbit of the block: 27 %, 72 %, none. No small interface, so **no independent subproblems**; a synchronized solver on two cards would pass about 0.6 MB a step here. Not built while one card holds the working set |
| **H.5** | a fifth column for the ties: as a token at the vertex, or known to every state | test first what the ties give when every state knows the fourth last letter | ☒ **not worth it** (2026-12-30, branch `five-columns`, `TIME_WIDTH=-9`: Ψ and the mirror tie on five columns, exact, tested on real oscillators). Base table × fourth letter on 53 660 windows, 45.7 M rows, 15 000 steps, neither settled: 0.0062 / 0.0069 with them, 0.0063 / 0.0069 without; the loop's own memory reaches 0.0011 / 0.0017 with 13.2 M rows. The letter costs a factor 6 in rows there (0.76·10⁹ on 78 282 windows, 1.92·10⁹ on all). The tie with bounds, for states that do not know it, failed on 2026-12-27 |
| **H.6** | can a tie of one generation be enough? Every configuration on small tori, annealing on large ones, an LP over the ties by turns (`csrc/tie_small.c`) | a mixture of real patterns ends the family; a survivor goes to a strip proof with that tie fixed | ◐ **Θ(centre, live neighbours) is refuted exactly**, by a hair: 14 real patterns, mean ≥ 3/16153 = 0.00019 for all 18 numbers (`results/tie-families`, 2026-12-29). **The full Θ on 3 × 3 windows (x, F(x)), the one every table uses, beats every configuration on all small tori up to 28 cells** after one correction of 0.009 (2026-12-29), so does a function of the 3 × 3 block of x alone (102 classes, 21 corrections); **annealing on 12 larger tori, 9 × 9 to 20 × 20, 8 192 runs each, finds nothing against the full Θ either**; the function of one block has needed further corrections there (40 rounds so far) and still has a valid choice |
| **H.7** | *ours (2026-12-30):* **cylinders**: for a fixed tie, the worst configuration of vertical period n and ANY length is a longest path over columns (`csrc/tie_cyl.cu`, `search/tie_cyl.py`; check `csrc/tie_cyl_check.c`), by turns with an LP for the tie | the sharpest test of bottleneck 3 (can the programme reach 0?): a mixture of patterns that no Θ survives would end the programme in its present form; a Θ that holds is a theorem for that n | ☑ **One symmetric Θ(x, F(x)) holds exactly for n = 3, 4 and 5**: every configuration of vertical period 3, 4 or 5, of any temporal behaviour, has long-time density ≤ 1/2 (two independent programs, whole numbers, `results/tie-cylinders`; not in Lean; for oscillators n ≤ 4 was already in Lean by other certificates). **The same Θ, made without n = 6, holds there too** (2.2·10⁸ states up to symmetry, 1.4·10¹⁰ steps, 29 minutes on 5 cores, one program). n = 7 would have about 6 to 7·10⁹ states: over 100 GB and some 200 core-hours, not on this node. **The function of one 3 × 3 block of x (102 numbers), an inequality about one step alone: after 133 corrections a choice holds for n = 3, 4, 5** (up to 10⁻⁵; exactly for 3 and 4); that choice fails at n = 6 (a 6 × 10 pattern, mean 0.019). **After 11 more corrections (2026-12-30, 17:23) one choice holds for n = 3, 4, 5, 6 and 7 at once, every length, up to 10⁻⁵** (`results/tie-cylinders/block34567.npz`): n = 3 to 6 confirmed by the C program (3 and 4 with no tolerance; 5 without tolerance undecided), n = 7 by the GPU program and by the C program (5 826 s). n = 7 for the full Θ: unit `307` (`standard`, 20 cores, 178 GB, 36 h asked, about 200 core-hours) |
| **H.8** | *ours (2026-12-30):* **strips of five rows of ONE configuration** (`search/strip_x5.py`). With the function of one 3 × 3 block, e = x + F(x) − 1 + T(x) − T(F(x)) depends on the 5 × 5 block of x alone: no second or third generation, no marks, no windows. Rows are the 5 × w blocks of x (5 bits a column), φ on 4 × w blocks | compare its value with two and three generations at the same number of rows; go on with split states if it is lower or falls faster | ☒ **dropped, worse than what we have** (2026-12-30): five columns, 33.6 M rows, all 102 numbers free: 0.01348 / 0.01369 (KKT 5.6e-4 after 12 160 iterations, cut off by the time limit there), where two generations have 0.0088 at 38 M rows. Six columns would be 1.07·10⁹ rows, too many for the card at once. The earlier test on x alone had four rows |
| **P.9** | the calm part alone: the growth loop on the rows without a defect (`BLOCKS=` in `search/marked_graph.py`). These rows are part of all rows, so **their value is a floor for every period** | how many states and rows until it is 0 (unit `300`): it tells the size of a whole solution | ◐ **Neither the calm part nor the defects alone hold the value up** (2026-12-29). From round 22 (949 M rows, 0.0038): the mixed rule 0.00356 / 0.00352 on 1.30·10⁹ rows, growth only at defects 0.00365 / 0.00359 on 1.34·10⁹, only in the calm part 0.00365 / 0.00359 on 1.66·10⁹, though that halves the calm part's own value (0.0029 to 0.00145). So the mixed rule stays. Where the loop reached 0, all rows were 4.0 times (53 660 windows) and 6.2 times (61 871) the calm ones |
| **N.1** | [CP]: the independent check in one pass from given vertices, potentials and weights (`CLOSED=1`, `LISTED=` in `search/marked_check.py`) | same verdict as `marked_check`, refuses one changed number, a fifth of the memory | ☑ built (2026-12-31), section 4g; ☑ in the last stage of `296`; ☑ tried with a value above 0 on all windows (η = 513699/2²⁶, 339 M steps: HOLDS in 94 s and 2.8 GB) |
| **N.6** | [CP], *with our test first:* does memory exist that one more letter does not show? A census, then splits judged by the next two letters (`AHEAD=2`; a copy, `search/marked_ahead.py`) in the loop on 53 660 windows | adopt if the value is 0 with at least 15 % fewer rows than 17.1 M (the loop at price 1.2); a learned automaton only if this rule helps and a third letter would add as much again | ☒ **not adopted** (2026-12-31). Census: 1.24 and 1.13 times the gain a split. The loop on 53 660 windows needs as many rows as the present rule at equal value up to 12 M rows, 7 % fewer at 13.2 M (0.0002 / 0.0006), and at the end 15.0 M rows at −0.0001 / 0.0001 (not settled) and it closes at 18.0 M, against 17.1 M. The gate was 14.5 M. So no learned memory either: what one letter does not show is worth a few per cent |
| **N.4** | [CP]: short targets, then sparse multipliers, then 16-bit corrections on the card | begin only if `296` fills its card before it settles | ☐ reserve |
| **N.9** | [CP]: shrink a closed table before Lean | – | ☐ after a 0 on all windows |
| **R.1** | [PR]: merges without the constants between members (`OFFSETS=1` in `search/marked_coarsen.py`) | adopt for the growth loop if it reaches 0 on 53 660 windows with fewer than 17.1 M rows, or if it gains more than the present merge once the rows are at their limit; for shrinking closed tables if 13.2 M becomes 11.9 M or less | ☒ **for growth** (2026-12-31): 0.0025 / 0.0028 at 12.5 M rows against 0.0023 / 0.0024 at 11.4 M; at a limit of 11.5 M rows 0.0040 against 0.0013 / 0.0018. ☐ for shrinking |
| **R.3** | [PR]: can the solution be carried through a joint split of all states? (a flow on the 0.1 % of the rows that have mass) | build it if the value of unit `296` stops falling under splits | ☐ later |
| P.3 | price λ in the loop; forgetting at marks; free and frozen sea | replaces η as the measure | ☐ |
| P.4 | soundness of marked certificates with pair ties in Lean | the theorem every later export needs | ◐ `GolDensity/StripMarked.lean`: `density_of_step_bounds`, the density from one inequality a step, for any coupling, any tie and any way of running a table. `GolDensity/StripSilent.lean`: `density_of_silent_table`, the density from a table with silent steps, its rule and one inequality a step. `GolDensity/StripMarkedCert.lean`: `density_of_marked_certificate`, the same with hypotheses about finitely many states, letters and windows only, for any set of windows; `GolDensity/StripMarkedFold.lean`: `density_of_folded_certificate`, one of every two pairs of states stored. `GolDensity/StripMarkedNum.lean`, `GolDensity/StripMarkedCheck.lean`: `density_of_numbered`, the density from finite tests (Booleans) of numbered states, vertices and blocks. `GolDensity/StripMarkedFast.lean`, `GolDensity/StripMarkedPack.lean`: `density_of_pack`, the same from records in big numbers with tests made for the kernel. `search/marked_lean_export.py` + `csrc/marked_lean.c`: the export. **First theorem for every period with a third generation: `Nd90_density`, density ≤ 1/2 for every oscillator whose windows lie in the 53 660 of `nd90`** (257 modules, 17.3 core hours, `results/lean-marked-nd90`, 2026-12-28). Missing: a certificate for all windows; its graph has 45 times as many vertices |
| P.5 | exact stage and independent checker for marked certificates | first exact certificate with a third generation | ☑ `search/marked_exact.py`, `search/marked_check.py`; **53 660 windows exactly 0, both checks pass** (`results/strip-marked-nd90-exact`). **With the ties of P.10 too since 2026-12-30**: the 13.2 M-row table on 53 660 windows is exactly 0 and passes the independent check, by the path that units `302` and `296` take at their end (nearly tight rows, exact solution, every row in integers, check; 6 minutes on a V100). **61 871 windows: exactly 0 too**, 70.9 M rows, check HOLDS (`results/strip-marked-61871-exact`). **70 074 windows: exactly 0**, 417 M rows, check HOLDS (`results/strip-marked-70074-exact`), 59 minutes in all. Next: `302`'s set, if its table closes |
| **Z.1** | regenerate row targets (hash of vertex keys on the card) | keep if a look at all rows costs at most 6 times today's | ☐ |
| Z.2 | solver on regenerated rows: arrays only for nearly tight rows | same values on a closed table | ☐ |
| Z.3 | row-free first phase (quadratic penalty) | 10⁻³ on a new window set sooner than the present start | ☐ |
| Z.4 | pressure solver | as Z.3; feeds J.1 | ☐ |
| **J.1** | merging closed tables with the dual of largest entropy | adopt if eight passes keep value 0 | ☐ |
| J.2 | two tiers on 18 899 windows | half the rows within 20 % of the value | ✗ not run: the measurement under G.2 (2026-12-31) leaves about half the rows at the very best and 78 to 83 % in the groupings that hold |
| J.3 | rotated 3 × 4 blocks on `near90` | saves 30 % of the rows | ☐ |
| J.4 | order-preserving splits on 182 classes | at most 1.5 times the rows | ☐ |

**What would change our mind.** A density-1/2 oscillator with defects (A.1): defects can be free, and its windows join the background.
A gap for two generations (A.2): the marks are then a necessity. A price that stays positive while the rows grow tenfold: decode the fake near one
defect and try to realize it on a torus; a real one refutes the conjecture.

## 7. What the cluster is asked

Units are in `hpc/units/`, `hpc/submit.py` writes the scripts, the user submits them. The table of all earlier units is in [R9] section 6.
Great Lakes `standard` takes at most about 180 GB a node.

| unit | state | what it gives |
|---|---|---|
| `288_lean_all_Half` | done | L.1 |
| `297`, `298a`–`298h`, `298` | **done, 2026-12-30.** 201 core-hours in all (290 estimated), 28.8 GB at most. 19 blocks failed at first because twenty processes built the same library modules at once; none was refused by Lean | L.4: density ≤ 0.502217874 for every oscillator, in Lean |
| `294a`–`294h`, `294` | not needed any more (0.502770960, about 640 core-hours) | L.2 |
| **`296_marked_grow_all`** | **submitted** (2026-12-29, waiting for a card; rewritten, tested from end to end with the ties on a small table: growth, last point, integers, independent check). One 40 GB slice of an A100 (`gpu_mig40`, 16 cores, 340 GB), as with the ties a 16 GB card is too small for tables above 5·10⁹ rows; a chain of 8 h jobs that go on where the one before stopped (`--max-hours 8`); 30 h of rounds from round 35 on (4.80·10⁹ rows, about 0.0018 to 0.0021), then a point 8 to 20 % above the value for every row, integers and check by itself. Input `runs/marked-grow-seed/seed35.npz` is on turbo (checked against the table, graph and point of round 35) | P.6 on up to 1.3·10¹⁰ rows: a better bound for every period; about 0.0012 to 0.0014 is expected at the end (density about 0.5007), not 0 |
| `299_marked_grow_calm` | **answered here (2026-12-29), do not submit** | P.9: the calm-grown table is no better than the loop |
| **`302_marked_ladder_u3`** | **submitted** (2026-12-29, waiting for a card); its seed is checked (`runs/marked-grow-seed/u3.npz`: the graph made anew is byte for byte the one that was solved, 8 minutes), and so is the loop's corrected stop rule, in the real program on a small table. A V100 (`gpu`, 12 cores, 170 GB; `--max-hours 7`, a chain), 20 h of rounds; it starts from round 33's table on 78 282 windows (1.42·10⁹ rows, 0.0010 without the ties), with the ties. At 0 it makes the certificate and checks it by itself | G.11: the rows until 0 on the third rung, the most direct forecast for all windows; a certificate of ≤ 1/2 on these windows if it closes |
| `300_marked_calm_close` | **do not submit** (2026-12-29): the ladder (G.11) answers the same question, how large a whole solution is, more directly, and gives certificates | P.9 |
| `301_cycle_defects_32` | **done** (2026-12-29, 23 minutes) | A.1 up to 32 cells: no defect is free |
| **`305_marked_card_rtx6000`** | **new, submit first** (2026-12-30): `gpu-rtx6000`, 8 cores, 40 GB, 1 h. Does the growth loop run on an RTX PRO 6000 Blackwell? 53 660 windows from round 8 (18 M rows) to 0, integers and check: a known answer |
| **`306_marked_grow_all_big`** | **new** (2026-12-30): `gpu-rtx6000`, 16 cores, 600 GB, four jobs of 24 h. All windows up to 5·10¹⁰ rows (2026-12-31), from the newest round of `296` when it starts (G.13). Best submitted with `--after marked-card-rtx6000`, so that it queues now and starts after the test |
| **`304_lean_all_W70074`** | ☑ **done** (128 core-hours: 105 for the rows, 15 for the data shards, 7.5 for windows, ties and states): density ≤ 1/2 in Lean for every oscillator with windows in the set of 70 074 (L.5) |
| **`309_lean_all_B70074`** | **new** (2026-12-31): `standard`, 20 cores, 140 GB, two jobs of 4 h, some 20 core-hours expected. The same certificate by blocks of vertices (I.3): the first complete one in this form. It gives no new theorem but the cost of checking a certificate of 5·10⁹ rows and more |
| **`303_lean_all_W61871`** | ☑ **done** (2026-12-30, 13:39; 41 core-hours): density ≤ 1/2 in Lean for every oscillator with windows in the set of 61 871 (L.5) |
| **`295_marked_all_periods`** | **not recommended any more** (2026-12-28: the same programme, solved in part on the V100, looks like 0.003 to 0.004, not 0; `296` gives more). It needs one card with 96 GB or more. Preset: `gpu-rtx6000` (96 GiB, about 85 GB used). H200: `--gpu-partition maom-h200 --gpu-gres gpu:h200` with that cluster's `cluster.env`; it makes its graph itself (5 min), all input is on turbo. 180 GB, chain of 4 h jobs, checkpoints. Build, warm start, cut-off and restart tested on 392 M rows. If the value is at most 5·10⁻⁵ it goes on by itself: exact stage, independent check | P.2: the value of every period on all windows |
| `292_strip_all_periods_w6` | ready, low priority: a card with 80 GB or more | only a measurement: the 3 × 6 tie on all windows |

## 8. Stopped lines

Resume only if a decision in section 6 calls for it.

- (2026-12-27) Two generations with a tie of bounded width as *the* way to 0 on all windows; bounds in place of ties for states with short memory;
  the soft exchange inequality; one-bit marks ("z = x here or not"); unit `291`.
- (2026-12-26) Splits without letters for period 2; phase 2 of the exact stage with the 32-bit sweep; refining generously before merging at η = 0.
- Cascades, additive certificates of two cascades, class addition, look-ahead, forbidden factors beyond D_7, reset two-tier skeletons for *space* defects.
- Everything in section 7 of [R9].

## 9. Software

| part | where |
|---|---|
| package `gol_density` | `src/`, `tests/` |
| the graph of a strip programme | `csrc/implicit_orbits.c`; exact check `csrc/implicit_bf.c` |
| solver | `csrc/implicit_rows.cu`, `search/strip_fast_lp.py` (`FAST=1`, `ROWGEN`), `search/strip_big_lp.py` (`BIG=1`), driver `search/strip_implicit_lp.py` |
| growth loop | `search/strip_letter_loop.py`, `search/strip_split.py`, `search/strip_coarsen.py`; scripts in `hpc/tools/` |
| all periods | `ALL_PERIODS=1`, `TIME_WIDTH=w` (`search/strip_time_lp.py`, `search/strip_time_words.py`), window subsets `SECTOR=` |
| exact stage | `search/strip_fast_exact.py`, `csrc/tight_solve.cpp` |
| marked strips | `csrc/marked_orbits.c`, `csrc/marked_rows.cu`, `search/marked_graph.py`, `search/marked_sea.py`, `search/marked_lp.py`, `search/marked_unit.py`; split loop `search/marked_split.py`, `search/marked_loop.py`; `tests/test_marked_strips.py`; exact stage `search/marked_exact.py`, `csrc/marked_bf.c`; independent check `search/marked_check.py`, `csrc/marked_check.c`; `tests/test_marked_exact.py`; pruning `csrc/marked_prune.c`; `docs/marked_strips.md`; `GolDensity/StripMarked.lean` |
| audits | `search/strip_definite.py`, `csrc/cycles.c` (`DEFECTS=1`), `search/strip_three_generations.py` |
| Lean export | `search/strip_lean_export3.py`, `search/strip_lean_assembly.py`; library `GolDensity/` |
| cluster | `hpc/` |

## Glossary

- **Window**: a 3 × 3 block of (x, y), y = F(x) possible for the cells shown; 94 592 of them, 44 919 with x = F(y) possible too (period 2).
- **Row pair**: two consecutive rows of (x, y), a word over 16 letters. **Strip**: three rows. **Table** (skeleton): the automaton that reads row pairs; its **state** is the memory.
- **Vertex**: last two columns of a strip and the states of its two row pairs. **Row**: an edge of the graph of vertices, one inequality.
- **Tie**: Θ of one generation minus Θ of the next. **Pair tie**: the same for (x, y) and (y, z).
- **Time defect, mark**: a cell where F(F(x)) ≠ x. **Sea**: strips without marks. **Price λ**: see section 5.
- **Definite**: the state depends on the last L letters only. **Fake**: a solution of the dual with positive value.
- **`near90`, `m99`, `m995`**: the 9 066, 13 881 and 18 899 windows that carry 90, 99 and 99.5 % of a dual's mass (`results/strip-time-sector-*/sector.npy`).
- Older terms (classes, A3, cascades, HB, centre rounding): glossary of [R9].
