# Running work units on a SLURM cluster

The heavy computations of this project are packaged as **work units**: one JSON file each, with
the question it answers (`why`), its parameters, and the resources it needs. A unit runs inside a
container, writes a self-contained run directory, and is brought back and filed with one command.
Nothing is submitted automatically: you generate a job script, read it, and submit it yourself.

What each unit is for and in what order to submit them is in the next sections. How to set
up, run, and bring results back starts at "One-time setup".

## Current status (2026-12-25)

`ROADMAP.md` section 7 has the current units; the table below 2026-12-27 is in section 6 of `docs/archive/ROADMAP_2026-12-09_to_2026-12-27.md`: it has the table of units and what each decides (`193`-`272`); item 14 of its section 5 is
the plan they serve. New unit options since `198`:

* kind `strip-coupled-eta`: `SEA_CLASSES=T.json` (value of the background T inside the product of `BASE_CLASSES`),
  `SLOPE_BASE=T.json SLOPE_M=M` (defect slope), `SUFFIX=1 [SUFFIX_X=1]` (live-suffix restarts), `LOOKAHEAD=M` with
  `RECENCY` (columns until the next restart);
  `PARTNER=1` (drop cycle edges without a partner strip above or below: same value, 4x fewer rows on G, 37x on the 69);
* kind `strip-coupled-eta` with `"script": "strip_domino.py"`: the domino coupling (`SYM=1` folds it);
* kind `strip-union`: `sea_classes` (an exact eta = 0 certificate, or a clean stop, for the background only).

State splitting (2026-12-25, the current main line; units `256`-`272`):

* `search/strip_implicit_lp.py`: the matrix-free folded LP on the GPU; `SKEL_TABLE=x.npz` runs it on an explicit automaton, `WARM`, `WARM_EDGES`,
  `WARM_MU` start it from a coarser solved point (`LIFT_STEPS=n` when n split rounds lie between them).
* `search/strip_split.py` (with `csrc/orbit_defect.c`): splits the states where the dual breaks flip invariance. `search/make_split_unit.py`
  writes a unit that alternates the two (`grow=` rows added per round, `gpus=`).
* `search/strip_implicit_cert.py`: the exact bound from a solved point (`LOG2Q`, `STEP`, `XD_OUT`); `search/strip_bf_implicit.py` with the same
  `SKEL_TABLE` checks it independently.
* To Lean: `search/strip_table_split.py` (split form of the table), the exact bound with `LOG2Q=23 FORBID_SPLIT=1`, the independent check, a
  `strip-lean-export` unit with `skel_table`, a `lean-blocks` unit with `"local": true`. Units `268`-`271` are the example.
* `lean-blocks` with `"local": true` copies what it needs to the node's `/tmp` and copies finished modules back. Use it always on this cluster: over NFS
  the opens of Mathlib files make blocks ten times slower, and two Lean units at once stall.
* Tried and closed: `strip_marked.py` (marked strips), `strip_refine.py` and `make_loop_unit.py` (refinement by frequency), `strip_active_lp.py` and
  `strip_active_refine.py` (active rows only: the values are lower bounds that mean nothing for all rows).

`data/G134_classes.json` holds only 68 of the 69 classes of `data/S69_classes.json`: `0x09d4e` is not in G. Use
`data/Gplus_135_classes.json` when a run should contain the whole core.

`submit.py --submit --max-hours H --nice N` submits directly. The partition `maom-h200` is one node (4 H200, 192 CPUs,
1.5 TB), so the memory requests of the units running together must stay below 1.5 TB.

### Lean units on Great Lakes `standard` (2026-12-26)

A `standard` node has 36 cores (a few have 28) and 180 GB. A request above 180 GB is refused whatever the number of CPUs; with a large CPU count the message
is the misleading "CPU count per node can not be satisfied". `sbatch --test-only hpc/jobs/<id>.sbatch` checks a request without submitting it.

Count memory per Lean process without the shared part: about 6.4 GB of every process's `peak_gb` is Mathlib mapped from files, held once per node and
reclaimable. In `results/lean-all-Bnd5` (844 vertex block files) the private rest averages 5 GB and reaches 14 GB, so 20 processes stay below about 160 GB even
if all peak together; 24 would reach the limit. Units `287`, `288` and `291` are sized for this. Units `288a`-`288f` split `288` over six nodes: submit them after
`287` has finished, all at once, and `288` after all six; it only looks up what they built, then builds the top modules and audits the axioms.

## Status as of 2026-12-11

The source is the `runs/` sync of 2026-12-10 (units `72`, `93` and `94` ingested) and the local work
since; `ROADMAP.md` has the mathematics. **The main line is the A3 sector theorem (ROADMAP S.6).**
**`96` came back exact (2026-12-11, evening): the A3 certificate exists. The Lean chain:
`97` (submitted) → `98` → `99a`–`99d` (together) → `100`** (see "Submit"). **`103` came back exact** (165 classes); its Lean chain is `104` → `105` → `106a`–`106d` → `107`,
independent of `97`–`100` (separate module names), and its theorem contains A3's.

### What came back (2026-12-11, evening)

* **`96_strip_eps3_A3`: exact η = 0 certificate for A3** (162 classes, depth 4 × AC{5555, aaaa};
  job 28320099, 2.3 h). K = 3 659 951; 1 488 343 381 product edges, 1 048 824 572 on cycles; folded
  LP 498 071 507 rows × 104 934 852 free columns (1.99·10⁹ nonzeros, one H200). Phase 1 8 192
  iterations (28 min); phase 2 with row generation, 5 rounds (C 3.29 M → 3.39 M rows, min slack off T̂
  −28 962 → +1.000 ε₂, 16 min); exact rounding in round 0: |T̂| = 101 389, rank 65 719, common
  denominator 2^25; exact slack 0 on all 1.05·10⁹ cycle edges. The two earlier jobs (28317805,
  28319478) failed in phase 3 and were cancelled.

### What came back (2026-12-10, evening)

* **`95_strip_eps3_I`: exact in round 0, in 117 s for the whole unit** on one H200 NVL. The IPM
  route took 16 913 s for the same union.

  | step | iterations | time on the H200 |
  |---|---|---|
  | phase 1 | 8 192 | 15 s (1.9 ms per iteration, 9.8 M nonzeros) |
  | phase 2 | 25 920 on 67 774 rows | 7 s |
  | phase 3 | 3 520 | 8 s |
  | rounding | | 17 s |

  The tight set has 39 336 edges, the same as locally. The certificate passes the independent
  integer Bellman–Ford check locally (178 sweeps, all 6.65 M step edges;
  `search/logs/s6c_unit95_bfcheck.log`).
* **What this predicts for `96`.** A3's folded LP has about 200× the nonzeros (~2·10⁹). If the time
  per iteration scales with the nonzeros (memory bandwidth), the iterations take ~0.4 s, so phase 1
  takes ~1 h and phase 3 ~25 min, after ~4.5 h of build and fold. The build of union I took 58 s
  here.

### What came back (2026-12-10)

* **`94_strip_union_A3`: killed for memory (OOM at 900 GB, return code −9), no certificate.** The
  unit reports `ok` because the runner finished; its `certified` is false. It measured the A3 LP
  for the first time:

  | quantity | A3 (162 classes, depth 4 × AC{5555, aaaa}) | union I, for scale |
  |---|---|---|
  | skeleton K | 3 659 951 | 155 620 |
  | product edges | 1 488 343 381 | 8 802 778 |
  | edges on cycles | 1 048 824 572 | 5 177 524 |
  | folded LP | 498 071 507 rows × 116 147 011 columns | 2.45 M rows |
  | wall time | 3.4 h skeleton, 4.5 h to the fold, then OOM | 8.3 h IPM in all |

  This is 7× more edges than the estimate in the previous status (2·10⁸), and 200× union I's
  folded LP. No interior-point method or scipy assembly of that LP will fit.
* **`93_strip_skel_A3`: complete.** A3: K = 3 659 113 (the local figure), 3 276 251 states on
  cycles, one SCC of 3 263 274. **H + C2: K = 50 163 396**, almost all of it one SCC. The C2 blowup
  is real, and the full A3 is 14× smaller than H + C2. H + 0c663 159 281 and H + 08e47 411 983, as
  locally.
* **`72_hb_tori_49_56`: complete. No HB violator on any of the 144 twisted tori with 49–56 cells**
  (track B). With `71`, HB holds on every twisted torus of at most 56 cells.

### What changed locally

* **H + 0c663 (145 classes) is exact**, checked independently. With I (146) and H + 0db6d (145,
  word factor), every hard A3 class except C2, 08e47, 0da6d, 0743a and 15aad is certified jointly
  with H. No union has shown a fake.
* **Local repair (S.6b) and row generation (X.4) do not work at scale.** Both keep finding
  thousands of new violated cycles per round (ROADMAP S.6b, X.4).
* **The ε-interior LP (S.6c) does work.** Replace the analytic centre by: maximize Σ min(slack, ε).
  Then any optimal point gives the tight set exactly, so a first-order (GPU) solver can be used
  instead of the IPM. On D2 the IPM and CPU PDHG give the same tight set, and both round to an exact
  certificate in round 0. PDHG needs about 10⁵ iterations there.

* **(2026-12-11) The three-phase first-order solve certifies union I exactly, with no IPM**
  (ROADMAP S.6c; `search/strip_eps3.py`, `EPS3=1`, unit param `eps3`):
  1. ε-interior PDHG for 8 192 iterations: a rough point;
  2. the ε-LP on the rows with slack < 100 ε at that point (union I: 3 % of the rows). Its tight set is
     exactly the tight set T of the full LP;
  3. PDHG on A_T y = b_T, A_N y ≤ b_N − ε (about 5 k iterations).

  Then the exact rounding, in round 0. On D2 and on union I (35× larger) the iteration counts were
  the same. The IPM route took 8.3 h on union I. The A3 LP fits on one H200 in the new lean storage
  (int32 indices, float32 coefficients, chunked products): about 25 GB of matrix and 50 GB of
  vectors.

### Submit

| unit | kind | queue | resources | submit as | what it decides |
|---|---|---|---|---|---|
| `91_lean_blocks_S69d4` | lean-blocks | bigmem | 22 CPUs, 600 GB, 4 h | `--max-hours 4 --chain 1` | a test of the `lean-blocks` kind on the smallest certificate (69 classes, 28 blocks). It is needed before the A3 certificate is kernel-checked on the cluster, so submit it whenever the node is free |
| `96_strip_eps3_A3` | strip-union | gpu | 1 H200, 16 CPUs, 900 GB, 72 h | **done** (exact, 2026-12-11) | **the A3 sector certificate.** Same build and fold as `94` (~4.5 h, under 900 GB), then the three-phase solve on the GPU, the exact rounding and the exact check. The LP point is saved (`union_A3_eps3_lpx.npy`) before the rounding, so a failure there does not lose the solve |
| `97_lean_export_A3` | strip-lean-export | bigmem | 8 CPUs, 660 GB, 16 h | **running** (job 28321748, a chain of 4 h jobs; the export does not resume except for the Bellman–Ford distances, `BF_CACHE` from 558d4cd: if the first job is killed, pull before the second starts, or cancel the chain and submit one 16 h job) | step 1 of 4 of **the A3 sector theorem in Lean**: exports `96`'s certificate (`runs:strip-eps3-A3/...`) with `search/strip_lean_export3.py` into `GolDensity/` of the checkout (~600 data shards of 32 MB, ~19 GB of source), the soundness and sector modules, and the manifest `GolDensity/StripA3d4.manifest.json`. ~8 h (the skeleton with the word factor took 3.3 h in `94`; it is built once for both exports) |
| `98_lean_data_A3` | lean-blocks | bigmem | 24 CPUs, 660 GB, 8 h | one job, after `97` | step 2: the data shards, 22 at a time (~2 min each), then the top data modules |
| `99a`–`99d_lean_blocks_A3_*` | lean-blocks | bigmem | 24 CPUs, 660 GB, 24 h each | **all four together**, after `98`; `--max-hours` chains are fine (resumable) | step 3: the kernel checks, every fourth block file each (`blocks_slice`). ~15–25 CPU-h each from the measured orbit-format rates (union I: 4.2 ms a representative, S.6d); the first hours will calibrate |
| `100_lean_tops_A3` | lean-blocks | bigmem | 4 CPUs, 200 GB, 8 h | after all four `99` parts are complete | step 4: `StripA3d4Edges`, the soundness, density, classes and sector modules, and the axiom audit of `A3d4_sector_density_half` |
| `103_strip_eps3_A3x3` | strip-union | gpu | 1 H200, 16 CPUs, 900 GB, 24 h | **done** (exact, 2026-12-11) | A3 + 0x019ad, 0x02699, 0x08fa3 (165 classes): **exact η = 0**, K = 3 761 520, 1.07·10⁹ cycle edges, round 0 (|T̂| = 101 261), 2.4 h |
| `104_lean_export_A3x3` | strip-lean-export | bigmem | 8 CPUs, 660 GB, 16 h | one job (2.1 h for A3 in `97`) | step 1 of 4 of the 165-class sector theorem in Lean: as `97` with `103`'s certificate; modules `StripA3x3d4*`, `StripA3x3a*` (git-ignored), manifest `GolDensity/StripA3x3d4.manifest.json` |
| `105_lean_data_A3x3` | lean-blocks | bigmem | 24 CPUs, 660 GB, 8 h | after `104` | step 2, as `98` |
| `106a`–`106d_lean_blocks_A3x3_*` | lean-blocks | bigmem | 24 CPUs, 660 GB, 24 h each | all four together, after `105` | step 3, as `99a`–`99d` |
| `107_lean_tops_A3x3` | lean-blocks | bigmem | 4 CPUs, 200 GB, 8 h | after all four `106` parts | step 4, as `100`: the axiom audit of `A3x3d4_sector_density_half`, which contains the A3 theorem |
| ~~`94_strip_union_A3`~~ | | | | **do not resubmit** | OOM at 900 GB after the fold (above); replaced by `96` |

### Running units: keep, finish or cancel

| unit | state | action |
|---|---|---|
| `70_hb_box_9` | 203 of 246 cubes UNSAT, 393 leaves open, none SAT (12-09) | **keep / resubmit the chain** (track B) |
| `74_hb_qlocal_9_10` | 8×8 finished (Q-local HB holds); 9×9: 0 of 246 cubes | low priority: only when idle |
| `75_hb_tight_rotor_8` | 0 of 378 cubes after a chain | **stop** |
| `81`–`84` (strip CEGAR) | superseded | **cancel** if any job is still queued (`squeue -u $USER`) |
| `12_thin_A3_3x13` | no progress since 12-05 | **stop** |
| `22_thin_full_3x7` | primal 0.503923; its class list feeds F.1 | optional |
| `90`, `92`, `85`–`88`, `93` | done or answered | do not resubmit |

Finished since the last README update: `72_hb_tori_49_56` (all 144 UNSAT), `93_strip_skel_A3`
(complete), `94_strip_union_A3` (OOM; data above).

### Bringing results back

`rsync` the run directories into `runs/` and ingest, as before. For the A3 certificate, the files
`union_A3_eps3_exact.npz` and `union_A3_eps3_classes.json` (from `96`) are what the Lean export needs; the
exporters support the word factor with `WORDS=5555,aaaa` (`search/strip_lean_export2.py`,
`search/strip_lean_alive_export.py`).

## The units (tables as of 2026-12-04; current status above)

Questions Q1–Q3 refer to `ROADMAP.md` ("What the cluster is asked"). Resources are estimates.
Status as of 2026-12-01.

### Completed

| unit | queue | GPUs | CPUs | memory | time | result |
|---|---|---|---|---|---|---|
| `00_selftest` | gpu | 4 | 8 | 32 GB | 15 min | the image and the CUDA path work |
| `10_thin_A3_3x10_11` | gpu | 1 | 8 | 160 GB | 8 h | Q1: 3×10 = 0.502022, 3×11 = 0.501292 (verified bounds) |
| `13_thin_A3support_3x13_15` | gpu | 1 | 8 | 200 GB | 12 h | Q1, restricted to the 69 classes of the 3×10 optimum: 0.501002, 1/2, 1/2 at heights 13–15 |
| `40_exact_A3_3x7_8` | cpu | – | 16 | 64 GB | 4 h | floats ok, exact refinement diverged on the cluster; redone locally with the adaptive step: 3×7 = 137/272, 3×8 = 351/697 (and 3×9 = 1105/2199). Do not resubmit |
| `01_pdhg_bench_3x12` | gpu | 4 | 16 | 400 GB | 3 h | 3×12: 1.04 s/iteration on 1 GPU (36 GiB), 0.60 on 2, 0.34 on 4 |
| `21_thin_A3g2_3x8_9` | gpu | 1 | 16 | 500 GB | 36 h | Q2, two extra windows: 3×8 = 0.503587, 3×9 = 0.502501, the A3 values; nothing outside A3 is used |
| `31_closure_fam_7_5` | bigmem | – | 96 | 180 GB | 72 h | Q3: family (7,5), density ≤ 1/2, no new classes (1 h) |
| `32_closure_vper_10` | bigmem | – | 96 | 120 GB | 24 h | Q3: vertical period 10, density ≤ 1/2, no new classes (3.4 h) |
| `33_closure_fam_r11_A3` | bigmem | – | 96 | 120 GB | 24 h | control: the five families with \|a\| + \|b\| = 11, no new classes (1.5 h); the C pipeline is sound on the cluster |
| `71_hb_tori_41_48` | cpu | – | 48 | 96 GB | 96 h | track B: **no HB violator on any of the 126 twisted tori with 41–48 cells** (53 min) |
| `73_excess_10` | cpu | – | 48 | 96 GB | 48 h | patch dominance at n = 10: **no period-2 10×10 patch (margin 1) carries excess 21**, so M_P2(10) = 20 = M_SL(10) (34 cubes, 353 splits, eight jobs) |
| `30_closure_fam_11_1` | bigmem | – | 96 | 600 GB | 72 h | Q3: family (11,1), density ≤ 1/2, core 6.5·10⁸ states, 152 codes on density-1/2 cycles, **no new classes** (2 h at 600 GB, resumed from the checkpoint) |

### High priority

| unit | queue | GPUs | CPUs | memory | time | what it decides |
|---|---|---|---|---|---|---|
| `74_hb_qlocal_9_10` | cpu | – | 48 | 96 GB | 24 h | track B: **Q-local HB** (the rule only at the cells of Q; stronger than HB, exact per box) in 8×8, 9×9, 10×10 boxes. Locally: no violator up to 7×7. Four jobs, no cube finished: rerun with the splitting runner (below) |
| `70_hb_box_9` | cpu | – | 48 | 96 GB | 24 h | track B: no HB violator in a 9×9 box (margin 1). 166/246 cubes UNSAT (2026-12-04 sync), 38 open, none SAT; the rest are hard, so the splitting runner matters here |
| `12_thin_A3_3x13` | gpu | 4 | 32 | 900 GB | 72 h | Q1 at 3×13 (6.2·10⁹ words, LP cached); known to lie between 0.501002 and 0.501292. 4 jobs so far (1.76 s/iteration), KKT about 3·10⁻³: far from converged |

### Optional

| unit | queue | GPUs | CPUs | memory | time | what it decides |
|---|---|---|---|---|---|---|
| `72_hb_tori_49_56` | cpu | – | 96 | 96 GB | 192 h | as `71` for 49–56 cells (144 lattices). Running: 110 of 144 lattices UNSAT (2026-12-04 sync), none SAT; the 3×18 tori are the slow ones (2 h each) |
| `75_hb_tight_rotor_8` | cpu | – | 48 | 96 GB | 48 h | track B: can an HB-tight set contain a rotor? None fits in 7×7 (locally, about 120 CPU-hours, 2026-12-03); `gap: 0, rotor: true` asks the same of 8×8 (no pruning, so UNSAT is a theorem). Expect about ten times the work |
| `20_thin_A3g1_3x9_11` | gpu | 1 | 16 | 500 GB | 36 h | Q2: which classes outside A3 enter with one extra window. 3×9 = 0.502501 (A3 value, nothing outside A3); **3×10 = 0.502100 converged** (A3: 0.502022), with class 0x09d4e at frequency 6.5·10⁻⁴. The rows were never saved (see the fixes below); 3×11 is not yet enumerated |
| `22_thin_full_3x7` | gpu | 1 | 16 | 400 GB | 24 h | Q2: every class the unrestricted LP uses at 3×7. Running: primal 0.503927 at KKT 1.6·10⁻⁵ (A3: 137/272 = 0.503676) |
| `11_thin_A3_3x12` | gpu | 1 | 16 | 400 GB | 48 h | the support at 3×12 only; the value follows from 3×11 by monotonicity. Since the resume fix each job continues the iteration count (12 736 → 25 472 → 38 208 → 50 944); KKT about 10⁻⁵, value 0.5012935, bound 0.5012986 |
| `50_lean_clean_build` | bigmem | – | 48 | 700 GB | 24 h | the whole Lean library builds from scratch; axioms audited (reproducibility) |

### Strip certificates (new, 2026-12-04)

| unit | queue | GPUs | CPUs | memory | time | what it decides |
|---|---|---|---|---|---|---|
| `81_strip_cegar_S69` | cpu | – | 16 | 64 GB | 48 h | ROADMAP 1.1, known-answer test: refinement on the 69 classes whose true answer is η = 0. Running: 1/59 → 1/77 → 0.5061196 → 0.5056986 → 0.5050423 → 0.5046428 (iterations 0, 3–7, verified; 2026-12-04 sync) |
| `80_strip_cegar_A3` | cpu | – | 16 | 64 GB | 48 h | ROADMAP 1.1 on the A3 sector: verified 0.51613 → 0.50649 in four local iterations; does η keep falling? |
| `82_strip_cegar_full` | cpu | – | 32 | 256 GB | 96 h | the same on all admissible windows: verified η < 0.0165 is a new plane bound below 0.50825 |
| `84_strip_cegar_S69_ext2` | cpu | – | 32 | 128 GB | 96 h | known-answer test with extension depth 2 (row pairs must extend by two rows each way): the extension automaton alone already 0.505471. Running: 0.5020859 at iteration 3 (2026-12-05) |
| `85_strip_ext_S69_depth` | cpu | – | 32 | 256 GB | 48 h | **cancel**: answered locally (depth 4 uncoupled: verified 1/2 + 4.7·10⁻⁸), and the cluster checkout's automaton builder is too slow at depth 4 (first job built for 4 h without finishing) |
| `88_strip_ext_full_up1` | gpu | 1 | 16 | 200 GB | 24 h | compute roadmap L.1 / q:compress: the exact depth-1 extension automaton (upward, 112 526 states) on all admissible windows, uncoupled (2.87·10⁸ edges, matrix-free). Does exact extension help the full set at all (baseline 1/11)? After `87` |
| `87_strip_ext_A3_depths` | gpu | 1 | 16 | 500 GB | 24 h | **compute roadmap M.1**: A3, extension depth d = 2, 3 as the only skeleton (uncoupled), C automaton + C product + GPU PDHG + exact cycle-mean slack; each depth saved. Depth 3: 1.68·10⁸ edges (~10⁹ LP nonzeros). The likeliest route to the A3 sector theorem. Replaces `86` (do not submit `86`) |
| `108_strip_ext_core402_d2` | gpu | 1 | 16 | 500 GB | 24 h | **F.0/F.2 (2026-12-12)**: uncoupled η at extension depth 2 on the 402-class joint cycle core (the 165 + 239 cooperating defect classes; 3.67·10⁸ product edges). Equal to A3's 0.0125 (unit `87`): defects do not create worse fakes at depth 2. Independent of the Lean chain; any time |
| `109_strip_family_filter_A3x3_d4` | bigmem | – | 24 | 660 GB | 24 h | **F.0 (2026-12-12)**: the 26 cooperating defect families that keep cycle edges next to the 165 at depth 3 (38 classes), filtered at depth 4 (4 workers, ~80–100 GB each, resumable per family). Families that leave the cycles need nothing more; the survivors go into a unit-103-style run. Independent of the Lean chain; any time |
| `110_strip_full_core_d1` | bigmem | – | 8 | 660 GB | 24 h | **F.0 (2026-12-12)**: the full admissible window set at depth 1 restricted to its cycles: which outside classes can have positive frequency at all, and how large an `SCC_ONLY` LP on the full set would be. One process; memory unknown (the laptop gave up above 19 GB). Optional, any time |
| `111_strip_kappa_A3x3_0064b_0385c` | gpu | 1 | 16 | 900 GB | 24 h | **F.1, [SR conj:peierls] (2026-12-12)**: the first defect-cost certificate against the sector. Unit `103` (165 classes, depth 4 × AC{5555, aaaa}, eps3) plus the genuine but costly pair 0064b + 0385c with excess χ + (1/1000)·1[pair]. Exact η = 0 proves density ≤ ½ − f/2000 for every configuration with windows in the 167 classes (f = frequency of the pair's windows). The bonus route was validated locally (κ₆₉(0x09d4e) ≥ 1/30 at depth 5, exact, independent Bellman–Ford with a negative control). Independent of the Lean chain; any time |
| `112_strip_kappa_A3x3_charged31` | gpu | 1 | 16 | 900 GB | 24 h | **F.1 (2026-12-12)**: the Peierls condition inside the sector. Unit `103` again, with excess χ + (1/1000)·1[window in the 31 charged classes] (the 165 minus the 134 ground-state classes that have T edges). Exact η = 0 proves density ≤ ½ − f/2000 for every configuration with windows in the 165. Independent of `111` and of the Lean chain; any time |
| `113`–`120` `strip_kappa_A3x3_<family>` | gpu | 1 | 16 | 900 GB | 24 h | **B.6 (2026-12-13)**: defect costs of the 8 distinct survivor sets among the first 10 families of unit `109` (01f2c+08f67, 03512+05ae9, 0389c+0d76b, 02652+0502b, 03516+0d769, 03b1c+09d6e, 016ba+05aad+08b75, 02659+0d26d), generated by `hpc/make_kappa_units.py` from the partial sync. Each is unit `111` with its family. Submit after `111` returns exact (it validates the template); the remaining survivors of `109` get units from 123 on (121 and 122 are the iterated core and its certificate) |
| `121` `strip_core_iter_full` | bigmem | – | 8 | 660 GB | 24 h | **B.13 (2026-12-13)**: the iterated cycle core of the full window set at depths 1, 2, 3, 4 in turn (kind `strip-core-iter`, `units.unit_strip_core_iter`), starting from the 165 plus the outside classes unit `110` finds on cycles. Rigorous for restart-tolerant certificates. Submit after `110` returns; resumable per depth and per round |
| `122` `strip_final_core_cert` | gpu | 1 | 16 | 900 GB | 24 h | **B.13(b), the block lemma (2026-12-13)**: the plain depth-4 × AC{5555, aaaa} certificate (eps3, as `103`) on the final iterated core W* from `121` (`group_from`: the classes of W* outside the 165). Exact η = 0 here is the period-2 density theorem, computer-assisted. Submit after `121` returns with a depth-4 fixpoint |
| `153_strip_bf_check_charged31` | bigmem | – | 4 | 400 GB | 12 h | **F.1′ (2026-12-13)**: the independent numpy Bellman–Ford check of `112`'s bonus certificate (kind `strip-bf-check`) |
| `154_strip_bf_implicit_charged31` | bigmem | – | 32 | 200 GB | 12 h | **[WS] E.2 (2026-12-13)**: the same check over an implicit product (`csrc/implicit_bf.c`, no edge list, OpenMP); measures the memory model on a real certificate |
| `158_strip_hybrid_S69_d5` | gpu | 1 | 16 | 200 GB | 24 h | **[WS obs:adaptive](b) reopened (2026-12-13)**: the restart product of the 69 is exactly η = 0 at depth 5. The hybrid (69's depth-5 skeleton, total restart) on its own windows and on the 559-class set, uncoupled and coupled, PDHG. |
| `159_strip_cascade_S69_d4` | gpu | 1 | 16 | 300 GB | 12 h | **(2026-12-14) the cascade**: the 69's skeleton at every depth 1..4 with nested total restarts (CASCADE=1), on its own windows (uncoupled with dual dump, and coupled) and on the 559-class set at depth 3. On own windows it provably has no restart fakes (η ≤ restart product 0.00104; the plain hybrid has an exact fake 0.01547); 0 at depth 4 would make depth 4 enough. |
| `160_strip_cascade_G134` | gpu | 1 | 16 | 600 GB | 24 h | **(2026-12-14) G's cascade**: G (134) on its own windows at depth 3 and 4 (does G's cascade close at depth 4?), and on all 3 103 classes at depth 3 (does reading every window cost anything beyond G's own fakes?). Est. 3–6·10⁸ rows for the two large jobs (lean PDHG, ~12 bytes/nonzero on the device). |
| `161_strip_cascade_S69_d4_exact` | gpu | 1 | 16 | 250 GB | 12 h | **(2026-12-14) exact η = 0 for the 69's cascade at depth 4** on its own windows (unit 159: PDHG 3.1·10⁻⁸): strip-union with `cascade_classes`, eps3, 56 M cycle rows. One job. |
| `162_strip_cascade_S69_all` | gpu | 1 | 16 | 700 GB | 24 h | **(2026-12-14) the 69's cascade beyond its own windows, coupled**: own windows depth 3 (uncoupled and coupled baselines), all 3 103 classes depth 3 (81 M rows), G's windows depth 4 (~1.2·10⁸), all windows depth 4 (~8.5·10⁸, the candidate certificate for the whole conjecture; may not converge in the time left). Coupled because the cascade gives no depth outside the sector, where the uncoupled LP is +1/13. |
| `83_strip_cegar_A3_ext1` | cpu | – | 32 | 128 GB | 96 h | A3 with extension depth 1: 0.506712 → 0.505753 in one local iteration (plain refinement stalled at 0.506494) |

Kind `strip-cegar` (`units.unit_strip_cegar`): one LP per iteration, each verified exactly; the chosen
row-pair sequences are saved after every iteration, so chains of 4-hour jobs continue where they
stopped (an iteration cut off by the job limit is redone). Iterations grow from minutes to hours.

### Withdrawn

* `41` (exact A3 at 3×9): the local run finished, 1105/2199.
* `60`, `61` (H1 in families): H1 is false in general (a 20×20 torus, 2026-11-25). A family test
  can only show that one family is too symmetric to contain a violator.

`hpc/jobs/` still holds the first-round scripts of these units (`exact-A3-3x9`, `hall-fam-*`).
Do not submit them.

## Roadmap

### Status (2026-12-01)

* **Second round, first results** (synced 2026-12-01): `01`, `21`, `31`, `32`, `33`, `71` complete
  and ingested (table above). `11`, `12`, `20`, `22`, `70`, `72` are progressing. `73` and `74` made
  no progress, and `30` was OOM-killed. Both are fixed; see "Second round: what stalled".
* **Before the next jobs start: `git pull` on the cluster.** Queued jobs run the checkout
  (`CODE=checkout`), so the pending links of the `70`, `72`, `73`, `74` chains pick up the splitting
  runner and the `11`, `12`, `20`, `22` chains pick up the PDHG resume fix without resubmitting.
  `30` must be resubmitted (its chain was cancelled when the job failed).

### Second round: what stalled and how it was fixed (2026-12-01)

* **`73`, `74`: no cube finished in 4 h, so nothing was recorded.** The sat-cubes runner checked
  the deadline only when a cube finished, and a cube was the unit of progress. With cubes longer
  than a job, every job started over. The runner (`cube_solve.conquer`) now:
  * runs each cube in a worker process it can kill (CaDiCaL cannot be interrupted through pysat);
  * replaces a cube that runs past `cube_budget` seconds (default 1800) by its 2^k children, which
    branch on the two generations and the Q variable of the next cell in a spiral from the centre.
    The children partition the cube, so UNSAT in all leaves is still a theorem;
  * wakes at the deadline whether or not a cube finished;
  * keeps the open leaves in `result.json` and in a side file `cubes_<problem>_<size>.json`
    (written every 15 min), so progress is monotone even if SLURM kills the job early.

  Tested locally: hb-box 7 under 25-second "jobs" with a 3 s budget finished UNSAT after 20 jobs
  and 531 splits. The worker count is now the job's CPU allocation (`sched_getaffinity`) instead
  of the node's CPU count.
* **`70`: 2–4 cubes per job after the first.** It has the same cause (91 hard cubes left), and
  the same fix applies.
* **`30`: OOM at 180 GB.** Pass 1 of (11,1) held 9.7·10⁹ states after 23 421 of 65 536 tasks.
  It now asks for 600 GB. The checkpoint on scratch is kept, so the resubmission resumes.
* **PDHG resumes (`11`, `12`, `20`, `22`).** A resume restarted the iteration count and the step
  size, and the final checkpoint stored the normalized μ in float32. Checkpoints now hold the raw
  μ in float64, plus the iteration count and step size, and a resume continues as from a restart.
  On the 3×8 LP a resumed run now tracks the uninterrupted one. The large KKT swings seen on 3×12
  (job 3: dual objective up to 0.99) also occur without any resume. They are PDHG leaving a
  plateau where the primal residual is stuck, not a bug. 3×12 and 3×13 will need many more jobs.
  Old checkpoints are read as before. On `11` the fix took effect from job 28267077 on, and each
  resume has continued the count since then. In the earlier logs every job counts from 0 and stops
  at 12 736, but those resumes did warm-start from the checkpoint (the primal value carries over).
* **`20`: finished heights were lost (fixed 2026-12-03, `9c7fc06`).** 3×9 and 3×10 converged in
  four jobs, but every job was killed by SLURM while building the 3×11 LP, which is not cached.
  result.json was written only at the end of a unit, so the next job started over at 3×9. When
  3×10 had converged its checkpoint was gone too, so 3×10 restarted from zero. Now:
  * result.json is written after each height (marked `partial`, no manifest, so it cannot be
    ingested), and a resubmission keeps those heights;
  * an LP that is not cached is built only while at least half the job is left
    (`build_min_fraction`), so the build starts the next job instead of being killed;
  * a thin-lp result counts as complete only with a row for every height.

  For `20` the 3×11 LP (about 2.7·10⁹ words, extrapolated) has never been enumerated. Pull before
  the next job of `20` starts. Better: replace the chain with one 12 h job
  (`--max-hours 12 --chain 1`). It redoes 3×9 and 3×10 (about 3 h), enumerates and caches 3×11,
  and starts the solve. Then resubmit as a chain.

### Why only 1–4 units run at once

Every job lands on `lh2500`, the allocation's one node. `12` (4 GPUs, 900 GB) is the
highest-priority pending job, and SLURM keeps resources free for it (`Resources`). The jobs
behind it (`Priority`) can only backfill if they would not delay its start, and with every job
4 h long that rarely happens. Each chain then runs one link at a time (`Dependency`). Ways to get more
through:

* look at the node (`scontrol show node lh2500`: CPUTot, RealMemory, Gres, AllocTRES) and the
  real peak memory of finished jobs (`sacct -j <id> --format=JobID,MaxRSS,Elapsed`). Lowering
  `mem_gb` and `cpus` toward what the jobs use lets more fit beside each other;
* hold `12` (`scontrol hold <jobid>`) while the CPU units run, and release it when the node
  can give it 4 GPUs;
* send the CPU-only units (`70`–`74`, `30`) to another partition if the account has one
  (`CPU_PARTITION` in `cluster.env`; on Great Lakes, `standard`).

### Status (2026-11-29)

* **First round** (ARC, node lh2500, H200 GPUs, 2026-11-15 to 11-19): `00`, `10`, `13`, `40`
  finished. `11` and `12` hit their time limits, and `30`–`32` crashed. All causes are fixed (see
  "First round: what failed").
* **Second round**: nothing has come back yet. It consists of the reruns `30`–`33`, then `01` → `12`, and
  the track B SAT units `70`, `71`, `73`, `74` (written 2026-11-28).

### Submitting the second round

1. `git pull` on the cluster. Every job rebuilds the C tools.
2. Add `MAX_HOURS=4` and `NICE=100` to `hpc/cluster.env`. Each unit then runs as a chain of
   4-hour jobs (see "Chains of short jobs").
3. Submit each unit with `python3 hpc/submit.py <unit> --submit`, which queues the whole chain:
   * CPU, mutually independent: `74`, `70`, `71`, `73`, and `30`, `31`, `32`, `33`.
   * GPU, independent of the CPU units: `01`, then `12` with the GPU count `01` recommends.
   * Then, if there is time: `72` after `71`; `20`–`22`; `11` only if there is GPU time to spare;
     `50` whenever convenient (it depends on nothing).

### Notes on specific units

* **Track B SAT units (`70`–`74`, kind `sat-cubes`).** They run the scripts of `search/` from the
  checkout (`CODE=checkout`, the default) and record finished cubes. Chains of 4-hour jobs resume
  where they stopped. An UNSAT answer is a theorem for that box or torus.
* **`74` against `70`.** Q-local HB at 9×9 implies HB at 9×9 with any margin. If `74` finishes
  9×9, `70` is redundant. Q-local is harder for the solver: locally 7×7 took 6 266 s
  serially, and single 8×8 cubes take 0.5–2.5 h. 8×8 with margin 1 took 2.9 h on 7 workers, and
  9×9 is expected to be about 10 times harder.
* **`71`/`72`.** Whole-torus SAT blows up near 64 cells (7×7: 8 min; 8×8: more than 8 h locally).
  Square 10×10 and 12×12 tori are therefore out of reach. These units cover every lattice just
  above the local sweep (31–40 cells, all clean).
* **`73`.** n = 9 took 13.3 h on 5 workers locally.
* **`12` (3×13).** The LP is in the cache (enumerated 2026-11-16, 7.9 h). The PDHG solve is about
  160 GPU-hours on one GPU. With 4-hour jobs that is a chain of about 45 jobs. Check that the
  allocation allows that many pending jobs (`sacctmgr show qos`), or set `--chain` lower and
  resubmit when it ends.
* **LP cache.** The 3×12 and 3×13 LPs should be in `$RUNS/lp_cache` (`lp_3x12_00ec9fb254b8.npz`,
  `lp_3x13_00ec9fb254b8.npz`). If they are missing, the units enumerate again (1.4 h and 7.9 h).
* **`20`–`22`.** Their enumerations have not been timed. If one does not fit in 4 h, submit that
  unit once with `--max-hours 12 --chain 1` and the rest as a chain. The enumeration is cached.
* **`30`–`32`.** The family cores and the vertical-period Bellman–Ford now checkpoint between
  jobs. Vertical period 10 keeps a 20 GB checkpoint (`vper_10/vper_sym.ckpt`).

### First round: what failed and how it was fixed

* **`30`, `31`, `32`: crashes.** The C closure tools had per-thread arrays of size 64, and the
  units ask for 96 threads. `30` and `31` segfaulted after 5 s; `32` died of stack smashing
  after 2 h. The limit is now 256.
* **`ingest` refused every run.** The manifest checksummed `slurm-<job>.out`, which the job script
  appends to afterwards. SLURM logs are no longer checksummed; old manifests are still accepted.
* **`11` (2 GPUs, 24 h) and `12` (4 GPUs, 72 h): time limits.** Both left nothing. Solvers now:
  * log progress every `log_every` seconds;
  * write a checkpoint every `checkpoint_every` seconds;
  * stop before the job's end with the verified bound of the current iterate.

  Resubmitting a unit resumes from its checkpoint.
* **`40`: exact vertex diverged.** It used a fixed 40-bit refinement step, and the A3 bases are
  worse conditioned. The step is now adaptive.
* **Long steps now run as chains of short jobs.** Since 2026-11-25 every long step stops before
  the job's end with a checkpoint and resumes in the next job: PDHG, the exact refinement, the
  family cores, the vertical-period Bellman–Ford and H1. H1 in families runs in C
  (`csrc/hall_fam`, one byte per labelled state).

### Cost estimates for the thin-LP units

**Measured PDHG cost** (one H200, float64):

* time per orbit row per iteration: 4.2 ns at 3×10, 4.7 ns at 3×11, 9–11 ns at heights 13–15
  (more rotation terms per row);
* 45 000–76 000 iterations for a relative KKT error of 10⁻⁸–10⁻⁹;
* so 3×13 of A3 (9.6·10⁸ rows) costs about 8.8 s per iteration on one GPU.

**Where the estimates come from.**

* Word counts grow by about 4.7 per row in the A3 sector (3×9: 1.18·10⁷, measured).
* Enumeration is single-threaded NumPy on the CPU. At its peak it needs roughly 100 bytes of host
  memory per word.
* The solver keeps about 100 bytes per orbit row on the GPU, with one orbit row per 8 words. One
  H200 (141 GB) therefore holds about 10⁹ orbit rows; rows are split evenly over the GPUs given.
* Locally (CPU), PDHG needed 3 600–8 500 iterations for a relative KKT error of 10⁻⁸ at heights
  4–7, and HiGHS' PDLP 7 440 at 3×11.
* A second scheme, reflected restarted Halpern PDHG (as in cuPDLP+), is available with
  `"pdhg_algorithm": "halpern"`. The default stays `"average"`: Halpern is 1.2× faster at 3×8
  (7 232 against 8 832 iterations) but 1.5× slower at 3×9 (23 360 against 15 360). A Halpern checkpoint
  records its scheme. Do not switch schemes on a running chain.
* The enumeration of a height is cached in `$RUNS/lp_cache`, so a rerun with other solver
  settings skips it. With `"solver": "none"` a unit only enumerates, which lets a CPU job prepare
  a GPU job.

## One-time setup on the cluster

```bash
git clone <this repository> ~/game_of_life_density_conjecture && cd ~/game_of_life_density_conjecture
cp hpc/cluster.env.example hpc/cluster.env        # then edit: account, partitions, GPU gres, paths
hpc/build_images.sh apptainer compute             # gol-density_0.5.0.sif (PyTorch + CUDA 12.4, HiGHS, C tools)
hpc/build_images.sh apptainer lean                # gol-lean_4.35.0.sif (Lean 4.35.0 + prebuilt Mathlib), only for Lean units
```

`apptainer build --fakeroot` must be allowed on the login node, and the node needs network access
for the base images. If it is not, build both images with Docker on another machine, copy the
`.tar` files over, and convert them on the cluster. The conversion needs no root:

```bash
hpc/build_images.sh docker all        # or: docker compute | docker lean; writes the .tar files in the repo root
scp gol-density_0.5.0.tar gol-lean_4.35.0.tar <cluster>:containers/
# on the cluster, in ~/containers (the paths IMAGE and LEAN_IMAGE of cluster.env):
apptainer build gol-density_0.5.0.sif docker-archive://gol-density_0.5.0.tar
apptainer build gol-lean_4.35.0.sif docker-archive://gol-lean_4.35.0.tar
```

The Lean image (`hpc/container/Dockerfile.lean`, the Docker twin of `lean.def`) carries the
prebuilt Mathlib, so its `.tar` is several GB. On an Apple-silicon Mac both images build for
linux/amd64 under emulation, which is slow but works. A `.dockerignore` keeps the build context to
the files the images copy (the repository's `.lake` and `search/logs` are about 45 GB).

By default (`CODE=checkout` in `cluster.env`) a job uses the image only for its environment and
runs the code of your checkout, so a `git pull` is enough to pick up a fix; the commit and whether
the tree was dirty are recorded in every result. With `CODE=image` the copy baked into the image
runs instead.

## Running a unit

```bash
python3 hpc/submit.py hpc/units/00_selftest.json      # writes hpc/jobs/selftest.sbatch and prints its resources
less hpc/jobs/selftest.sbatch                         # read it
sbatch hpc/jobs/selftest.sbatch                       # submit (or: hpc/submit.py ... --submit)
```

### Chains of short jobs (fair use)

With `MAX_HOURS=4` and `NICE=100` in `cluster.env` (or `--max-hours 4 --nice 100`), every job is
at most 4 hours with `#SBATCH --nice=100`, and a unit that asks for more becomes a chain of
dependent jobs:

```bash
python3 hpc/submit.py hpc/units/32_closure_vper_10.json --submit     # 24 h asked: 6 jobs of 4 h
#   job 1/6: 2817001
#   job 2/6: 2817002      (each with --dependency=afterany on the previous one)
```

Each job exports `GOL_DENSITY_DEADLINE` (its own end). The unit stops before it, saves its
state in the run directory, and records `"complete": false`; the next job of the chain continues.
When a job finds the unit complete, or failed, it cancels the jobs of the chain that are still
pending. `--chain N` sets the number of jobs; resubmitting the same script by hand later also
resumes.

| step | what carries over between jobs | what must fit in one job |
|---|---|---|
| thin LP, PDHG | iterate checkpoint `ckpt_<w>x<k>.npz` (hourly and at the stop); finished heights | loading the cached LP (minutes) |
| thin LP, exact vertex | optimal basis `basis_<w>x<k>.npz`; refinement state `refine_<w>x<k>.pkl` | one HiGHS solve (3×9: 1.8 h on 10 threads) |
| enumerating a height | nothing (the LP is cached once enumerated) | 3×12 A3: 1.4 h; **3×13 A3: 7.9 h** (cached on ARC) |
| family closure | core pass 1 (finished tasks) and the sweeps: `fam_core_<a>_<b>.u64.ckpt`; finished families | `fam_tight` (5 min at (10,1)) |
| vertical-period closure | Bellman–Ford potentials and hash table: `vper_<p>/vper_sym.ckpt` (20 GB at p = 10) | one pass (33 min at p = 10) |
| H1 in a family | core as above; potentials `fam_core_<a>_<b>.u64.hall_king.ckpt`; finished families | one pass (seconds) |
| SAT cube-and-conquer | finished cubes and their answers | one cube |
| Lean build | lake's own build cache | one module |

Each job pays a start-up cost (container, loading the LP or the checkpoint: minutes) and stops
early by `deadline_reserve` (default: 8% of the job, at least 10 min) so that the record is
written.

The run directory is `$RUNS/<unit id>/`:

| file | content |
|---|---|
| `result.json` | the unit, the outcome (the numbers one would quote), timings, provenance (commit, host, library versions, GPUs) |
| `log.txt` | progress lines with elapsed time |
| `cert_*.npz`, `exact_cert_*.npz`, `win_*.bin`, `cycles_*.bin`, … | artifacts named in `result.json` |
| `MANIFEST.sha256` | checksums of everything, written last; a directory without it did not finish |
| `slurm-<job>.out` | SLURM's own log |

A unit that fails still finishes its record: `result.json` has `"ok": false`, the error and the
traceback.

### After a time-out

A unit that reaches its deadline still writes `result.json`
(`"complete": false`; for a PDHG row the status `TimeLimit`: the bound is valid, the value is
not optimal) and keeps its checkpoints. Submit the same job script again, or let the chain do it.
A job killed without warning (node failure) resumes from the last checkpoint. `gol-density unit
ingest` accepts an incomplete run (its summary starts with `INCOMPLETE`); ingest the final one.

## Bringing results back

```bash
# on your machine, in the repository
rsync -av cluster:/scratch/$USER/gol-density/runs/thin-A3-3x10-11 runs/
gol-density unit ingest runs/thin-A3-3x10-11          # checks the manifest, files it under results/<id>/
gol-density unit list                                 # one line per result
git add results && git commit                         # results/ is tracked; runs/ is not
```

`ingest` refuses directories whose manifest is missing or does not match. Files above 5 MB stay in
`runs/` and are referenced from `results/<id>/LARGE_ARTIFACTS.json` with their checksums. After
ingesting:

* add a dated entry to `docs/RESEARCH_LOG.md`;
* update the roadmap if the result answers one of the questions of `ROADMAP.md`;
* move the unit to "Completed" in this file.

## Writing a new unit

Copy a file in `hpc/units/` and change `id`, `why`, `params` and `resources`. Unit kinds and their
parameters are documented in `src/gol_density/units.py`:

* `unit_thin_lp`, `unit_family_closure`, `unit_vperiod_closure`;
* `unit_sat_cubes`, `unit_pdhg_bench`;
* `unit_lean_build`, `unit_selftest`;
* the strip-certificate kinds (2026-12):
  * `strip-union`: an exact η = 0 certificate for a union of classes. Params: `base_classes`,
    `base_cert`, `group`, `words` (the R.2 word factor), `scc_only`, `sym`, `eps3` (the three-phase
    first-order solve, S.6c);
  * `strip-skel-size`: sizes and SCCs of union skeletons;
  * `strip-lean-export`: export a certificate to Lean. Params: `fast` (the mask checker,
    StripCheck3) and `sym` (orbit checking, StripSym; one representative an edge orbit);
  * `lean-blocks`: kernel-check the exported data and blocks (`blocks_slice` for job arrays);
  * `strip-kappa-triage`: the F.1/K.1 defect-cost triage of classes against an exact core
    certificate (`classes`: `glue:A3` or a hex list; `slice`, `workers`). Units `101` and `102` ran
    locally (2026-12-11); `102` (the 69 + 90 union) has η > 0 and is a record, not a job.

`gol-density thin-lp --help` and `gol-density closure --help` run the same code from the command
line. Try a small instance locally first:

```bash
gol-density unit run hpc/units/my_unit.json --out runs/my_unit
```

## Trust

A number from a unit is quoted in the roadmap only in one of these forms.

* **Verified bound**: the solver's certificate evaluated on every row; value + largest violation.
  Valid up to floating-point rounding in that evaluation, whatever the solver did.
* **Exact**: a rational certificate checked in integer arithmetic on every word
  (`verify_exact`), or an integer Bellman–Ford run that converged.
* **Lean**: checked by the kernel, standard axioms only.

Solver objective values on their own are reported but never used as claims.
