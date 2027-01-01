# The 70 074 windows again, with a table a third smaller (2027-01-01)

No new theorem: density ≤ 1/2 for these windows is known, in Lean too (`../strip-marked-70074-exact`, unit `304`). What is new is the size: **277 382 112 rows** instead of 417 262 130, from the same start (186.3 M rows), because the growth
loop took steps of 12 % a round with 30 000 to 44 000 iterations each, instead of 30 % with 8 000 to 16 000 (ROADMAP P.12).

- `loop.log`: the four rounds. At the end the loop read −0.0000502 / −0.0000670 (KKT 1.7·10⁻⁵).
- `exact-and-check.log`: the exact stage on the 16 484 471 nearly tight rows (17 minutes on a V100), every one of the 277 382 112 rows in integers with η = 0, and `search/marked_check.py`, which makes its own graph: 40 249 117 vertices,
  554 275 081 steps, 1 sweep, 0 raised: **HOLDS**.
- Not in git: `x.exact.npz` (419 MB) and `g.table.npz` (72 MB), in `runs/marked-exact-70074-small` on turbo; checksums in `SHA256SUMS`. The windows are `../strip-marked-70074-exact/sector.npy`.

Again: `scripts/u2small.sh`, then `scripts/u2exact.sh` (they name folders on scratch); `scripts/c1small.sh` is the run on 61 871 windows.
