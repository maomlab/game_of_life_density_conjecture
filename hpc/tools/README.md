# Drivers used inside a running job (2026-12-25)

Shell loops around `search/strip_*.py`, for use inside an allocation that already exists (no unit, no checkpointed job). They read
and write below `/scratch/maom_root/maom/$USER/gol-density/runs`; `/tmp` is private to each job, so call them from a shared path.

| file | what it does |
|---|---|
| `run.sh CMD` | runs a command in the compute container with the checkout's code (`NVFLAG=--nv` for a GPU) |
| `start.sh DIR CLASSES GROW SHARE MAXWORDS ROUNDS` | round 0 on a window set from `DIR/split0.npz`, then `mix.sh` |
| `mix.sh DIR GROW SHARE MAXWORDS ROUNDS` | rounds of: split, forbid the dual's words, solve |
| `trial.sh DIR TRIALGROW GAINSHARE WORDSHARE MAXWORDS ROUNDS` | generous split, rough solve, keep what paid, forbid words, solve |
| `leanform.sh ROUND` | exact bound in the form Lean needs from a round of unit `260`, and the independent check |
| `wtab.py LOG...` | rows and values per round |

`touch DIR/stop` ends a loop after the current round. A step in one's own job:
`srun --jobid=ID --overlap --cpu-bind=none --mem=40G -n1 -c7 --gres=gpu:h200:1 env NVFLAG=--nv hpc/tools/mix.sh ...`
(the GPUs run in exclusive mode: one process each).
