# All oscillators with a time defect on all tori with 29 to 32 cells (unit 301, 2026-12-29)

`search/cycle_defects.py` (complete enumeration by `csrc/cycles.c`, `DEFECTS=1`) on the 61 lattices with 29 to 32 cells, one of every class under the symmetries of the square.
34 225 cycles have a cell with F(F(x)) != x. None has density 1/2 or more; the largest (2 density - 1) / (defect frequency) is -1/5.

- `tori.txt`: one line a lattice; `log.txt`, `result.json`: the run (job 2480321, 10 cores, 23 min).
