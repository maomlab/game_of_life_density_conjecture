# Drivers used inside a running job (2026-12-25)

Shell loops around `search/strip_*.py`, for use inside an allocation that already exists (no unit, no checkpointed job). They read
and write below `/scratch/maom_root/maom/$USER/gol-density/runs`; `/tmp` is private to each job, so call them from a shared path.

| file | what it does |
|---|---|
| `run.sh CMD` | runs a command in the compute container with the checkout's code (`NVFLAG=--nv` for a GPU) |
| `start.sh DIR CLASSES GROW SHARE MAXWORDS ROUNDS` | round 0 on a window set from `DIR/split0.npz`, then `mix.sh` |
| `mix.sh DIR GROW SHARE MAXWORDS ROUNDS` | rounds of: split, forbid the dual's words, solve |
| `mixl.sh DIR CLASSES GROW SHARE MAXWORDS ROUNDS` | `mix.sh` with letter memory in every split (`LSCHED="rows:letters ..."`); starts from the D_4 base problem. Judge a new letter only after four or five rounds |
| `trial.sh DIR TRIALGROW GAINSHARE WORDSHARE MAXWORDS ROUNDS` | generous split, rough solve, keep what paid, forbid words, solve |
| `leanform.sh ROUND` | exact bound in the form Lean needs from a round of unit `260`, and the independent check |
| `x47d4.sh DIR OMEGA` | continues unit `239` (X at depth 4) from its checkpoint with another primal weight |
| `seagpu.sh TABLE OUT MAXIT` | value of a split table on G⁺'s windows alone |
| `seawarm.sh ROUND MAXIT OMEGA_MIN` | the table of a round on X, on G⁺'s windows alone, from that round's point |
| `xcasc.sh DIR CLASSES DEPTH MAXIT` | a window set with X's own cascade |
| `ext.sh DIR ROUND CLASSES OUTDIR MAXIT ETA0` | the table of a round on a larger window set |
| `exact0.sh DIR ROUND CLASSES` | exact η = 0 certificate with the table of a round (once its value is 0) |
| `wloop2.sh NAME TABLE GROW ROUNDS THREADS TOL MAXIT` | splits only, all windows |
| `letters.sh LOOPDIR ROUND TABLE CLASSES FORBID OUT THREADS MAXIT` | a round solved again with a finer table (`strip_mirror.py TABLE N OUT`: N letters of memory) |
| `exbound.sh TABLE EDGES CERT OUT CLASSES THREADS` | exact upper bound on a table's value from a saved point (`FORBID=4` for tables of `mix.sh` and `mixl.sh`; default 6) |
| `count_rows.py TABLE...` | LP rows of tables, without solving |
| `build_cuda.sh` | builds `bin/libimplicit_rows.so`, the lean LP sweep (`csrc/implicit_rows.cu`, `search/strip_fast_lp.py`); then `FAST=1` with `strip_implicit_lp.py`, `strip_letter_loop.py` |
| `runlean.sh CMD` | `run.sh` for the Lean container |
| `unit.sh UNIT.json` | runs an export or Lean-block unit inside the session, resumable (`RUNNER=$PWD/hpc/tools/runlean.sh` for Lean) |
| `mloop.sh DIR TABLE0 WARMDIR WARMROUND MIRROR3 GROW ROUNDS THREADS` | split loop on X with the mirror coupling, on CPUs |
| `after_gplus.sh`, `seq64.sh` | the sequences run on 2026-12-25 |
| `wtab.py LOG...` | rows and values per round |

`touch DIR/stop` ends a loop after the current round. With `FAST=1`: `STOP_SOLVE=file` ends a solve and saves its point as soon as the file exists; `GPU_LOCK=file` lets several loops share an exclusive GPU. A step in one's own job:
`srun --jobid=ID --overlap --cpu-bind=none --mem=40G -n1 -c7 --gres=gpu:h200:1 env NVFLAG=--nv hpc/tools/mix.sh ...`
(the GPUs run in exclusive mode: one process each).

## A PyTorch for newer cards (2026-12-27)

The image's PyTorch (2.5.1, CUDA 12.4) knows cards up to the H200. An RTX PRO 6000 Blackwell (`sm_120`) needs 2.7 or newer. Installed next to the image, once, and named with
`hpc/submit.py --torch DIR` (never needed on V100, A40, A100, H200; 2.7.1+cu128 no longer has kernels for the V100):

    hpc/tools/run.sh python3 -m pip install --no-cache-dir --target DIR torch==2.7.1 --index-url https://download.pytorch.org/whl/cu128
    python3 hpc/submit.py hpc/units/292_strip_all_periods_w6.json --gpu-partition gpu-rtx6000 --gpu-gres gpu:rtx_pro_6000_blackwell --torch DIR

`bin/libimplicit_rows.so` from `build_cuda.sh` has kernels for sm_70, sm_80, sm_90 and sm_120. Loaded in the container on 2026-12-27; no job has run on a Blackwell card yet.
