# The Python package `gol_density`

```
pip install -e ".[all]"        # numpy, scipy, highspy; optional: torch, python-sat, python-flint, pytest
make -C csrc                   # the C tools (closure tests), into csrc/bin/
pytest -m "not slow"           # 76 tests, about 30 s;  pytest  runs all 84 (about 20 min)
gol-density info
```

## Map

| module | what it holds |
|---|---|
| `pairwin` | the 18-bit code of a 3×3 pair window, admissibility (44 919 codes), symmetry classes (3 103), rotation and generation-exchange tables, window codes of a torus configuration |
| `life` | the rule on tori, period-2 checks, cell types S / D / X / Y, configurations of a translation family |
| `allowed` | the allowed sets `base`, `A1`, `A2`, `A3` (text data in `data/`, with provenance) |
| `witnesses` | the oscillators that forced each enlargement of the allowed set; `check()` re-verifies them |
| `thin.words` | sectors, row triples, word enumeration, symmetry reduction |
| `thin.lp` | the coupled thin LP in index form (`ThinLP`): matrix, matrix-free rows, verified bound, save / load |
| `thin.solve` | HiGHS backends, dispatch, class frequencies of a pseudo-measure, glue report |
| `pdhg` | restarted PDHG (PDLP-style), matrix-free, CPU or GPUs, rows split into shards |
| `thin.exact` | exact verification on every word, integer Bellman–Ford, exact vertex from a basis |
| `ctools` | wrappers for the closure tools of `csrc/` (families, vertical periods) |
| `hall` | the matching conjecture H1: matchings on tori, exact tests on families and vertical periods, the local matching rule for still lifes and its verifier |
| `units` | work units: run, manifest, ingest, summaries |
| `cli` | the `gol-density` command |

## C tools for the half-boundary inequality (`csrc/`)

| tool | what it decides |
|---|---|
| `hb_vper P` | HB exactly for every period-2 configuration of vertical period P (dense potentials; P ≤ 7) |
| `hb_vper2 P` | the same with sparse potentials and source-driven relaxations (P ≤ 8; p = 7 in 4 min, 0.6 GB) |
| `hb_strip w k` | HB exactly for every finite set in a vertical strip of width w, with Life on k more columns each side (w + 2k + 2 ≤ 7; streaming generation, threads) |
| `hb_strip2 w k` | the same with sparse potentials (for width 5 without margin) |

Each takes `[MAXPASS [SCALE]]`; `SCALE 4` tests the false inequality with constant ¼ (pruning
off), which must fail. Generation threads: `HB_THREADS`.

## Examples

**An LP value with its verified bound.**

```python
from gol_density.thin import words as W, lp as L, solve as S

sector = W.make_sector("A3")                 # every 3x3 window in the allowed set A3
T = W.row_triples(3, sector)
lp = L.build_lp(3, 6, T, rot=True)           # 3 columns, 6 rows, rotation coupling
sol = S.solve(lp, "ipm")                     # or "pdlp", "pdhg"
print(sol.value, sol.bound)                  # 0.506493506..., the same up to 1e-13: 39/77
print(S.glue_report(lp, sol.mu, "A2"))       # classes of the optimum outside A2
```

The same from the shell, with an exact rational certificate checked on every word:

```
gol-density thin-lp 6 --sector A3 --exact vertex
```

**Sectors.** `make_sector("full")` is every admissible window; `make_sector("A3+g", max_glue=1)`
allows one window outside A3 per word; `restrict_classes=[...]` keeps only the listed classes (a
lower bound for the unrestricted LP); `extra_classes=[0x09d4e]` adds classes without limit.

**A closure test** (is the allowed set complete for this family? is the density ≤ 1/2?).

```python
from gol_density import ctools
r = ctools.family_closure(5, 2, "A3", workdir="runs/tmp")
print(r.density_le_half, r.new_classes)      # True, []
```

```
gol-density closure --allowed A3 --families 5,2 4,3 --periods 4 5 6
```

**The matching conjecture on a family.**

```python
from gol_density import hall
res = hall.family_hall_test(5, 1)
print(res.holds, res.max_deficiency, res.max_lead)   # True 0 2
```

**The witnesses.**

```
gol-density witness --verbose
```

## Conventions

- **Rows** of a thin window are integers: the cell in column i of generation t is bit
  `i + width * t`. A word is an array of k rows, row 0 first.
- **Pair-window codes**: the cell at column offset i, row offset j, generation t is bit
  `(i + 1) + 3 (j + 1) + 9 t`. Classes are written in hex with five digits (`0x09d4e`).
- **Torus arrays** are indexed `[row, column]`.
- **Claims.** A solver's objective is never a claim. `ThinLP.certificate_bound` gives a bound that
  is valid for any vector; `thin.exact` gives statements with no rounding.
- **Legacy.** The scripts in `search/` are the experiments of October–November 2026 and still run
  from that directory. The package reproduces the engine they shared; when a legacy script and
  the package disagree, the package's tests say which recorded values the package reproduces.

## Tests

`tests/` checks the package against numbers recorded independently in the project's history:

- 44 919 admissible codes in 3 103 classes; the sizes of the four allowed sets; closure under the
  16 symmetries and the rotation;
- the three witnesses are period-2 oscillators of density exactly 1/2, and each forces exactly its
  enlargement;
- LP values 16/31, 88/171, 21/41, 101/199, 39/77, 45/89 and 1/2 (A1 at 3×7);
- exact vertices 21/41 and 39/77, verified on every word; perturbed certificates are rejected;
- the PDHG solver against HiGHS, with one and several shards;
- closure tools: core sizes, the 31 classes of A1 from vertical period 8, detection of a class
  removed from the allowed set;
- H1 in small families and vertical periods, and the failure of the restricted matchings;
- the still-life matching rule on every 5×5 patch, and that the Lean file checks the same rule;
- work units: run, manifest, ingest, refusal of tampered or unfinished runs.
