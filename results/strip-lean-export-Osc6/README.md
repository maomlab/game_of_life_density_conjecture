# Lean form of the bound 0.502217874 for every oscillator (exported in the interactive session, 2026-12-28)

`GolDensity/StripOsc6*.lean`: 2 120 modules, 3.1 GB, on the shared folder, not in git: 261 data shards, the main module, 1 857 block modules, the final module. 202 130 states, 27 848 450 vertices, 619 715 189 letters read,
η = 297678 / 2²⁶. `manifest.json` = `GolDensity/StripOsc6.manifest.json`; `files.sha256.gz` lists all of them; `export.log` is the exporter's output.

**Statement:** `StripRegular.oscillator_density_Osc6 (p) (hp : 0 < p) (x) (hx : life^[p] x = x)`: phase-averaged density eventually ≤ 1/2 + 297678/(2·67108864) + ε for every ε > 0. No hypothesis about windows.
**It is not a theorem yet.** Its blocks have to be checked by the Lean kernel on the cluster (about 290 core-hours, from the 17.3 for 37 M letters of `results/lean-marked-nd90`).

To check it, on a cluster that sees this folder:

1. unit `297_lean_test_Osc6`: data shards, main module, 40 blocks of every kind;
2. units `298a`–`298h`: the blocks in eight parts that do not depend on each other;
3. unit `298_lean_all_Osc6`: what is missing, the final module, the axiom audit.

What was checked here:

- potentials exist for the whole graph that the Lean tests ask for (31 sweeps, `csrc/marked_lean.c`, exact integers, every step looked at again at the end), so the vertex tests are true as far as that program tells;
- the final module fits its blocks: with the real statements of all 1 857 block modules and placeholders for their proofs, `StripOsc6Final` compiles and has the statement above (`search/marked_lean_assembly.py`);
- `oscillator_density_of_pack` (`GolDensity/StripMarkedAll.lean`), the theorem behind it, compiles without `sorry`.

How it was made: the certificate is `results/strip-marked-all-r20-exact` (`x.exact.npz`, `g.table.npz`, on turbo in `runs/marked-bound-r20/`). The independent checker leaves out 518 954 blocks that lie on no infinite path; the Lean
tests have no such rule, so these blocks get weights that make every cycle through them lose:

    LOST=x.lost bin/marked_check x.w 30 0
    python3 search/marked_lean_close.py x.exact.npz x.lost x.lean.npz
    SCALE=1 LOG2CAP=30 PER=32 python3 search/marked_lean_export.py x.lean.npz g.table.npz all WORK GolDensity Osc6

**Sample checked by the kernel** (2026-12-28, on gl1009, up to 3 at a time beside other work): the 57 shards that these blocks read, the main module, and the blocks V0 (87 s), V850 (226 s), V1699 (605 s, 18.4 GB),
W0 (251 s), W64 (176 s), S0 (169 s), S12 (237 s): all pass, 8 to 18 GB each. The shards that a block does not read were axioms there, which the kernel cannot evaluate; a block that needed one would have
failed. Together with the window blocks A0 and A15 checked before, that is 9 of 1 857 blocks. **The theorem itself needs all of them** (units `298a` to `298h`, then `298`).
