# The Lean library

`GolDensity/` is a Lean 4 library (toolchain `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`). Every
theorem listed in `README.md` is checked by the kernel and depends only on `propext`,
`Classical.choice` and `Quot.sound`. No `sorry`, no new axioms, no `native_decide`: the finite
checks run in the kernel (`decide +kernel`).

## How a result enters Lean

1. **A soundness theorem, proved once.** It says: if a finite check passes on a piece of data (a
   certificate), then a density bound holds for every configuration. Examples:
   `Cert.oscillator_bound`, `DCert.sound_bnb`, `VBits.vperiod_density_le_half`,
   `ThinCoupled.thinCoupled_sound`.
2. **Data, written by a generator.** Potentials and tables found by LP or Bellman–Ford outside
   Lean. The data is not trusted: a wrong table makes the check fail.
3. **The check, split into modules.** Each generated module proves that the check passes on one
   slice (a *prefix lemma*), by kernel evaluation. This is where the CPU-hours go.
4. **A short module that assembles** the slices and states the theorem.

Generated modules live in `GolDensity/Certs/`, `GolDensity/ThinCoupled/Proto6/` and
`GolDensity/ThinCoupled/P6/` (1 300 of the 1 400 modules).

## Layers

| layer | modules | role |
|---|---|---|
| definitions | `Defs`, `Basic`, `Sanity` | the fixed statement of the problem (`life`, `phaseAvgDensity`), sanity theorems |
| certificate checkers | `Telescope`, `Checker`, `Elim`, `DFS`, `BnB`, `Assembly`, `PerPhase`, `General`, `SpaceTime`, `SpaceTimeR`, `TwistedP2Core` | window certificates with decision-tree tables: brute force, elimination, depth-first, branch and bound; variants modulo a period vector or a space-time vector |
| bitsliced checkers | `Bitslice`, `VPeriodBits`, `VSym*`, `VPeriodPot`, `VPeriodSym*`, `Laminated` | one big-number computation covers 2^k patterns; used for vertical periods and laminated strips |
| coupled thin certificates | `ThinCoupled/Defs`, `Sound`, `Fast`, `KT`, `Packed` | the checker behind track A of the roadmap; `Packed` is the compact table format (prototype) |
| matching | `Matching`, `HalfBoundary`, `HalfBoundaryP2`, `HalfBoundaryFlow`, `HalfBoundaryRotor` | a local rule gives a fractional matching of live cells into adjacent dead cells (still lifes); bitsliced check of the rule, Hall's theorem. `HalfBoundary`: a local flow rule on orthogonal edges gives the half-boundary inequality for still lifes; `HalfBoundaryP2`: the inequality implies density ≤ 1/2 for period 2; `HalfBoundaryFlow`: a half-unit edge flow implies the inequality; `HalfBoundaryRotor`: the still-life rule meets the node conditions wherever the plus has no rotor. No generated modules (tables from `scripts/gen_matching_tables.py`, `scripts/gen_half_boundary_tables.py`) |
| symmetry | `Symmetry` | Life commutes with the reflections |
| theorems | everything else at the top level | one file per result; imports its generated checks |
| measure theory | `ThinWindow` | thin windows are exact (no generated data) |

## The rule about editing

Lake rebuilds every module downstream of an edited file, even for a comment. A clean build costs
about 84 CPU-hours. Before editing a hand-written module, ask what it costs:

```
python3 scripts/lean_upstream.py GolDensity/BnB.lean
```

A module with check modules downstream (`Defs`, `Basic`, the checkers, `Bitslice`,
`ThinCoupled/Defs`, …; the script prints the full table) is frozen in practice. New work goes into
new files. Renaming or reorganizing the frozen modules is possible only together with a full
rebuild, which is a cluster job (`hpc/units/50_lean_clean_build.json`).

## Building

```
lake exe cache get                         # Mathlib build cache
LEAN_NUM_THREADS=3 lake build              # at most 3 Lean processes at a time
lake env lean scripts/print_axioms.lean    # the axioms of every listed theorem
```

`lake` is in `~/.elan/bin`. What the machine must provide:

| build | CPU-hours | memory per Lean process |
|---|---|---|
| whole library, clean | ≈ 84 | up to 40 GB (the (5,1) glue family); most check modules 7–16 GB |
| period 3 / period-3 activity | 21 / 25 | 13 GB |
| 0.5089 for all periods | 17 | 12 GB |
| vertical period 7 | 16 | 11 GB |
| vertical period 6 | 3.6 | 9.4 GB |
| coupled 3×6 (glue-free A2 ≤ 0.506495) | 0.7 | 9.4 GB |
| after an edit outside the generated modules | minutes | – |

Lessons that cost time to learn:

- Kernel memory grows with the size of one declaration and is not released inside it. Keep each
  prefix lemma small (≤ about 15 000 branch-and-bound nodes, ≤ 15 free variables); split more
  finely instead of building bigger lemmas.
- Data modules above about 10 MB of source are impractical (a 36 MB module stalled at 25 GB).
  Split the data into chained modules of a few MB, or pack it (`ThinCoupled/Packed`).
- Plain `lake build` starts one Lean process per core and runs out of memory on a 64 GB machine.
  `LEAN_NUM_THREADS=k` caps it. For modules of 30–40 GB, build one at a time.
- Several `lake build <module>` commands can run side by side on disjoint leaf modules.

## Work in progress

- **Packed tables for coupled thin certificates** (`ThinCoupled/Packed.lean`, `P6.lean`,
  `P6Density.lean`, `P6/`): a key's prefix is looked up once and the values for every last row sit
  in one packed number. One 3×8 check module went from 266 s and 19.8 GB to 42 s and 8.1 GB.
  `P6` is a second proof of the 3×6 theorem in this format; it is not imported by `GolDensity.lean`
  and its modules are only partly built. The 3×8 data (`Proto8/`, untracked) predates a fix in the
  generator and must be regenerated (`search/thin_cert_lean2.py`, `search/thin_ok_gen2.py`).
- **Naming.** `ThinCoupled.Proto6.glue_free_density_le` is about the explicit set A2. After the
  finding of 2026-11-14, A2 is not the set of all density-1/2 windows; the theorem is unchanged
  and true, the word "glue-free" in its name is historical.

## Generators

The scripts that write Lean data are still in `search/` and are run from there:

| result | generator | build helper |
|---|---|---|
| window certificates (8/13 … 0.5089, period 3, period 2 thin) | `cert332_dfs.py`, `p2exact_cert.py`, `st_export.py`, `p2cert.py`, `stthin_cert.py`, `pk_export.py` | `lake build` |
| period vectors, space-time vectors | `gcert_export.py`, `make_cylinder_lean.py`, `make_twist_lean.py`, `make_st_lean.py`, `make_st_even_lean.py`, `make_twistp2_lean.py` | `lake build` |
| vertical periods 4–7 | `vper_cert.py`, `vper_lean.py`, `vper_bits_lean.py`, `vsym_lean.py` | `vper_lean_build.sh`, `vper_bits_build.sh`, `vsym_build.sh` |
| laminated strips | `laminated_lean.py` | `laminated_build.sh` |
| glue families | `p2_glue_cert.py` | `lake build` (one module at a time for (5,1)) |
| coupled thin certificates | `thin_cert_export.py`, `thin_cert_lean.py`, `thin_chk_gen.py`, `thin_ok_gen.py` (packed: `thin_cert_lean2.py`, `thin_ok_gen2.py`) | `lake build` |
| rigidity, complementary | `rigidity_sets.py`, `complementary_masks.py` | `lake build` |
