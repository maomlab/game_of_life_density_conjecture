# Running work units on a SLURM cluster

The heavy computations of this project are packaged as **work units**: one JSON file each, with
the question it answers (`why`), its parameters, and the resources it needs. A unit runs inside a
container, writes a self-contained run directory, and is brought back and filed with one command.
Nothing is submitted automatically: you generate a job script, read it, and submit it yourself.

**Status of this directory (2026-11-14).** The unit runner, the result format, the job generator
and every unit kind are tested locally on CPU (macOS, `pytest`). What has *not* been run anywhere:
the container builds (no Docker daemon or Apptainer on the development machine), the CUDA code
path of the PDHG solver (written device-agnostic in PyTorch and tested on CPU only), and all
resource figures below, which are extrapolations. Unit `00_selftest` exists to check the first two
on the cluster in about ten minutes; run it before anything else and fix the estimates from the
first real jobs.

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
| `00_selftest` | gpu | 4 | 8 | 32 GB | 15 min | the image and the CUDA path work |
| `10_thin_A3_3x10_11` | gpu | 1 | 8 | 160 GB | 8 h | Q1: value and support of the glue-free A3 LP at 3×10, 3×11 |
| `11_thin_A3_3x12` | gpu | 2 | 16 | 400 GB | 24 h | Q1 at 3×12 (≈ 1.2·10⁹ words) |
| `12_thin_A3_3x13` | gpu | 4 | 32 | 900 GB | 72 h | Q1 at 3×13 (≈ 5.7·10⁹ words); only after 11 has calibrated the cost |
| `13_thin_A3support_3x13_15` | gpu | 1 | 8 | 200 GB | 12 h | Q1, cheap: the known fake's own classes at heights 13–15 |
| `20_thin_A3g1_3x9_11` | gpu | 2 | 16 | 500 GB | 36 h | Q2: which classes outside A3 enter with one extra window |
| `21_thin_A3g2_3x8_9` | gpu | 2 | 16 | 500 GB | 36 h | Q2: the same with two extra windows (clusters) |
| `22_thin_full_3x7` | gpu | 1 | 16 | 400 GB | 24 h | Q2: every class the unrestricted LP uses at 3×7 |
| `30_closure_fam_11_1` | bigmem | – | 96 | 180 GB | 72 h | Q3: new density-1/2 classes in family (11,1) |
| `31_closure_fam_7_5` | bigmem | – | 96 | 180 GB | 72 h | Q3: the same for (7,5) |
| `32_closure_vper_10` | bigmem | – | 96 | 120 GB | 24 h | Q3: vertical period 10 |
| `33_closure_fam_r11_A3` | bigmem | – | 96 | 120 GB | 24 h | control: the five families with \|a\| + \|b\| = 11 against A3 |
| `40_exact_A3_3x7_8` | cpu | – | 16 | 64 GB | 4 h | exact rational LP values at 3×7, 3×8 |
| `50_lean_clean_build` | bigmem | – | 48 | 700 GB | 24 h | the whole Lean library builds from scratch; axioms audited |

Suggested order: `00`, then `13`, `10`, `40` (cheap, calibrate), then `30`–`33` (CPU, independent
of the GPUs), then `11`, `20`–`22`, and `12` last. `50` is independent of everything.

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
