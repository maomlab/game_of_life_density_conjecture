# 53 660 windows once more, with the rows inside the blocks (2026-12-31)

`StripRegular.Row1_density`: every oscillator, of any period, whose windows (x, F(x)) on 3 × 3 blocks all lie in the set of 53 660 has density ≤ 1/2. **The theorem is not new** (`../lean-marked-nd90`); this is the
complete test of the form that a certificate with 10¹⁰ rows needs (ROADMAP L.7, `GolDensity/StripTiesRows.lean`, `ROWS=1` in `search/marked_lean_export.py`): every block of vertices brings its own rows, and what
all processes share are only the states, the windows and 12 bytes a vertex.

- `check.log`: 1 103 blocks and the last module, none failed; 15.7 core-hours, three at a time beside other work.
- `axioms.lean`, `axioms.log`: `propext`, `Classical.choice`, `Quot.sound`. No `native_decide`.
- **Memory of the last module**, which imports all blocks: 412 MB of its own and 6.8 GB of mapped files, against 404 MB and 6.6 GB without the blocks, so the blocks hardly count.
- `files.sha256.gz`: checksums of the generated sources (not in git). The numbers in these blocks are ordinary numerals; since the same day the exporter writes raw literals (`nat_lit`), a third smaller when compiled.
- Certificate: `runs/lean-ties/nd90/cert.npz` with the table `runs/exact-e2e/g.table.npz` on scratch. Again:

      ROWS=1 SCALE=1 LOG2CAP=24 VBLOCK=1024 PER=8 SBLOCK=512 python3 search/marked_lean_export.py cert.npz g.table.npz results/strip-marked-nd90-exact/sector.npy WORK OUT/GolDensity Row1
