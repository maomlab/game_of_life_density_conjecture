# Running work units on a SLURM cluster

The heavy computations of this project are packaged as **work units**: one JSON file each, with
the question it answers (`why`), its parameters, and the resources it needs. A unit runs inside a
container, writes a self-contained run directory, and is brought back and filed with one command.
Nothing is submitted automatically: you generate a job script, read it, and submit it yourself.

**Status of this directory (2026-11-25).** The first round ran on the ARC cluster (node lh2500, H200 GPUs,
2026-11-15 to 11-19): the image and the CUDA path work (`00`), and `10`, `13`, `40` finished.
Three problems surfaced and are fixed:

* the C closure tools had per-thread arrays of size 64 and the units ask for 96 threads
  (`30`, `31` segfaulted after 5 s, `32` died of stack smashing after 2 h); the limit is now 256;
* `ingest` refused every run: the manifest checksummed `slurm-<job>.out`, which the job script
  appends to afterwards; SLURM logs are no longer checksummed (old manifests are accepted);
* the PDHG solves of `11` (2 GPUs, 24 h) and `12` (4 GPUs, 72 h) hit the time limit and left
  nothing. Solvers now log progress every `log_every` seconds, write a checkpoint every
  `checkpoint_every` seconds, and stop 30 min before the job's end (`SLURM_JOB_END_TIME`, else
  the unit's hours) with the verified bound of the current iterate. **Resubmitting a unit
  resumes from its checkpoint.**

The exact vertex of `40` diverged (a fixed 40-bit refinement step; the A3 bases are worse
conditioned); the step is now adaptive, and 3×7 gives exactly 137/272 locally.

## One-time setup on the cluster

```bash
git clone <this repository> ~/game_of_life_density_conjecture && cd ~/game_of_life_density_conjecture
cp hpc/cluster.env.example hpc/cluster.env        # then edit: account, partitions, GPU gres, paths
hpc/build_images.sh apptainer compute             # gol-density_0.5.0.sif (PyTorch + CUDA 12.4, HiGHS, C tools)
hpc/build_images.sh apptainer lean                # gol-lean_4.35.0.sif (Lean 4.35.0 + prebuilt Mathlib), only for Lean units
```

`apptainer build --fakeroot` must be allowed on the login node, and the node needs network access
for the base images. If it is not, build with Docker elsewhere (`hpc/build_images.sh docker`),
copy the `.tar`, and convert: `apptainer build gol-density_0.5.0.sif docker-archive://gol-density_0.5.0.tar`.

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
ingesting, add a dated entry to `docs/RESEARCH_LOG.md` and, if the result answers one of the
questions of `ROADMAP.md`, update the roadmap.

## The units

Questions Q1–Q3 refer to `ROADMAP.md` ("What the cluster is asked"). Resources are estimates.

| unit | queue | GPUs | CPUs | memory | time | what it decides |
|---|---|---|---|---|---|---|
| `00_selftest` | gpu | 4 | 8 | 32 GB | 15 min | the image and the CUDA path work — **done, ok** |
| `01_pdhg_bench_3x12` | gpu | 4 | 16 | 400 GB | 3 h | seconds per iteration and memory on 1, 2, 4 GPUs (cached 3×12 LP); sets the GPU count of `12` |
| `10_thin_A3_3x10_11` | gpu | 1 | 8 | 160 GB | 8 h | Q1 at 3×10, 3×11 — **done**: 0.502022, 0.501292 |
| `11_thin_A3_3x12` | gpu | 1 | 16 | 400 GB | 48 h | optional: the value at 3×12 follows from 3×11 by monotonicity; support only |
| `12_thin_A3_3x13` | gpu | 4 | 32 | 900 GB | 72 h | Q1 at 3×13 (6.2·10⁹ words, LP cached); between 0.501002 and 0.501292 |
| `13_thin_A3support_3x13_15` | gpu | 1 | 8 | 200 GB | 12 h | Q1, cheap — **done**: 0.501002, 1/2, 1/2 |
| `20_thin_A3g1_3x9_11` | gpu | 1 | 16 | 500 GB | 36 h | Q2: which classes outside A3 enter with one extra window |
| `21_thin_A3g2_3x8_9` | gpu | 1 | 16 | 500 GB | 36 h | Q2: the same with two extra windows (clusters) |
| `22_thin_full_3x7` | gpu | 1 | 16 | 400 GB | 24 h | Q2: every class the unrestricted LP uses at 3×7 |
| `30_closure_fam_11_1` | bigmem | – | 96 | 180 GB | 72 h | Q3: new density-1/2 classes in family (11,1) — rerun (thread bug) |
| `31_closure_fam_7_5` | bigmem | – | 96 | 180 GB | 72 h | Q3: the same for (7,5) — rerun (thread bug) |
| `32_closure_vper_10` | bigmem | – | 96 | 120 GB | 24 h | Q3: vertical period 10 — rerun (thread bug); ≈ 2 000 s per pass, ≈ 8 passes |
| `33_closure_fam_r11_A3` | bigmem | – | 96 | 120 GB | 24 h | control: the five families with \|a\| + \|b\| = 11 against A3 |
| `40_exact_A3_3x7_8` | cpu | – | 16 | 64 GB | 4 h | exact rational LP values at 3×7, 3×8 — ran, refinement diverged; redone locally with the fixed code |
| `50_lean_clean_build` | bigmem | – | 48 | 700 GB | 24 h | the whole Lean library builds from scratch; axioms audited |
| `60_hall_fam_r10_11` | bigmem | – | 48 | 800 GB | 72 h | track B: H1 in (9,1), (6,5), (7,4), (8,3), (9,2) (every family with \|a\|+\|b\| ≤ 9, and (7,3), hold locally) |
| `61_hall_fam_10_1` | bigmem | – | 96 | 1.9 TB | 72 h | track B: H1 in (10,1), the A3 witness family; only with a 2 TB node |

Second round (from 2026-11-25): `git pull` on the cluster (the C tools are rebuilt by every job),
then `30`, `31`, `32`, `33`, `60` (CPU, independent of the GPUs); `01`, then `12` with the GPU
count `01` recommends; `20`–`22`; `61` if a 2 TB node exists. `11` only if there is GPU time to spare. `50` is independent of
everything. The 3×12 and 3×13 LPs should already be in `$RUNS/lp_cache`
(`lp_3x12_00ec9fb254b8.npz`, `lp_3x13_00ec9fb254b8.npz`); if they are missing, the units
enumerate again (1.4 h and 7.9 h).

**After a time-out.** A unit that reaches its deadline still writes `result.json` (status
`TimeLimit`: the bound is valid, the value is not optimal) and keeps `ckpt_<w>x<k>.npz` in its run
directory. Submit the same job script again: the solver resumes from the checkpoint. A job killed
without warning (node failure) resumes from the last hourly checkpoint. Long solves can be queued as
a chain: `jid=$(sbatch --parsable hpc/jobs/thin-A3-3x13.sbatch); sbatch --dependency=afterany:$jid hpc/jobs/thin-A3-3x13.sbatch`.

**Measured PDHG cost** (one H200, float64): 4.2 ns per orbit row per iteration at 3×10, 4.7 at
3×11, 9–11 at heights 13–15 (more rotation terms per row); 45 000–76 000 iterations for a relative
KKT error of 10⁻⁸–10⁻⁹. So 3×13 of A3 (9.6·10⁸ rows) costs about 8.8 s per iteration on one GPU.

**Where the estimates come from.** Word counts grow by about 4.7 per row in the A3 sector (3×9:
1.18·10⁷, measured). Enumeration is single-threaded NumPy on the CPU and needs roughly 100 bytes
of host memory per word at its peak. The solver keeps about 100 bytes per orbit row on the GPU
(one orbit row per 8 words), so one H200 (141 GB) holds about 10⁹ orbit rows; rows are split
evenly over the GPUs given. Locally (CPU), PDHG needed 3 600–8 500 iterations for a relative KKT
error of 10⁻⁸ at heights 4–7, and HiGHS' PDLP 7 440 at 3×11. The enumeration of a height is cached
in `$RUNS/lp_cache`, so a rerun with other solver settings skips it; with `"solver": "none"` a unit
only enumerates, which lets a CPU job prepare a GPU job.

## Writing a new unit

Copy a file in `hpc/units/`, change `id`, `why`, `params` and `resources`. Unit kinds and their
parameters are documented in `src/gol_density/units.py` (`unit_thin_lp`, `unit_family_closure`,
`unit_vperiod_closure`, `unit_lean_build`, `unit_selftest`); `gol-density thin-lp --help` and
`gol-density closure --help` run the same code from the command line. Try a small instance locally
first:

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
