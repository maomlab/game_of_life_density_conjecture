import GolDensity.Symmetry

/-!
# Coupled thin-window certificates: the interface

A *thin word* of height `k` is a list of `k` rows, bottom to top.  A row is a natural number
`< 64` describing three cells side by side in both generations: bit `i + 3 t` is cell `i`
(`i = 0, 1, 2`, left to right) in generation `t` (`t = 0`: the configuration `A`, `t = 1`:
`B = life A`).  This is the encoding of `search/p2_thin_colgen.py` and `search/p2_wide_thin.py`
(`W = 3`).

* `code3 a b c`: the 3×3 pair-window code of three consecutive rows `a, b, c` (bottom to top),
  bit `t * 9 + 3 j + i` = cell `i` of row `j` in generation `t` (`row_codes()` in the scripts).
* `wins w`: the codes of the `k - 2` windows of a word, bottom to top.
* `keyL w`, `keyR w`: the horizontal keys, cells `0, 1` resp. `1, 2` of every row, 4 bits per row
  (`two(r, o)` of `p2_thin_colgen.py`: cell `o`, cell `o + 1` in generation 0, then the same in
  generation 1), row `j` at bits `4 j … 4 j + 3`.
* `keyB w`, `keyT w`: the vertical keys, rows `0 … k - 2` resp. `1 … k - 1`, 6 bits per row.
* `rho s`: the rotation by 90 degrees of a 3×3 pair-window code, cell (column `i`, row `j`) to
  (column `j`, row `2 - i`) (`square_rot_inv` of `p2_wide_thin.py`).
* `Fz zq w = ∑ (zq s - zq (rho s))` over the windows `s` of `w`: the rotation term.
* `midSum k w`: twelve times the density objective of the word, `2 · pc(row k/2)` for odd `k`,
  `pc(row k/2 - 1) + pc(row k/2)` for even `k` (`pc` = live cell-phases of a row); the objective is
  `midSum k w / 12`.

`ThinCoupledOK k allowed hH hV zq D cn cd` says that every word of height `k` whose windows are all
`allowed` satisfies
`midSum/12 + (hH(keyR) - hH(keyL) + hV(keyT) - hV(keyB) + Fz) / D ≤ cn / cd`,
stated without division.  It is a finite statement about words, meant to be checked in the kernel.
The soundness theorem (`GolDensity/ThinCoupled/Sound.lean`) turns it into a density bound for
every configuration whose 3×3 pair windows (read off `x` and `life x` by `winCode`) are allowed,
provided `allowed` is closed under `rho`.
-/

namespace ThinCoupled

/-- Bit `b` of `n` as `0` or `1`. -/
def nb (n b : ℕ) : ℕ := n / 2 ^ b % 2

/-- The 3×3 pair-window code of the rows `a, b, c` (bottom to top). -/
def code3 (a b c : ℕ) : ℕ :=
  a % 8 + b % 8 * 8 + c % 8 * 64 + a / 8 % 8 * 512 + b / 8 % 8 * 4096 + c / 8 % 8 * 32768

/-- The codes of the windows of a word, bottom to top. -/
def wins : List ℕ → List ℕ
  | a :: b :: c :: rest => code3 a b c :: wins (b :: c :: rest)
  | _ => []

/-- Two cells of a row (cells `o`, `o + 1`), both generations, as 4 bits. -/
def two (r o : ℕ) : ℕ := nb r o + 2 * nb r (o + 1) + 4 * nb r (3 + o) + 8 * nb r (4 + o)

/-- Pack a list of `m`-bit digits, the first one least significant. -/
def pack (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | r :: rs => r + 2 ^ m * pack m rs

/-- Horizontal keys: cells `0, 1` (`keyL`) and `1, 2` (`keyR`) of every row. -/
def keyL (w : List ℕ) : ℕ := pack 4 (w.map fun r => two r 0)
def keyR (w : List ℕ) : ℕ := pack 4 (w.map fun r => two r 1)

/-- Vertical keys: all rows but the top one (`keyB`), all rows but the bottom one (`keyT`). -/
def keyB (w : List ℕ) : ℕ := pack 6 w.dropLast
def keyT (w : List ℕ) : ℕ := pack 6 w.tail

/-- The rotation of a 3×3 pair-window code: cell (column `i`, row `j`) goes to (column `j`, row
`2 - i`), in both generations. -/
def rho (s : ℕ) : ℕ :=
  ∑ t ∈ Finset.range 2, ∑ j ∈ Finset.range 3, ∑ i ∈ Finset.range 3,
    nb s (t * 9 + 3 * j + i) * 2 ^ (t * 9 + 3 * (2 - i) + j)

/-- The rotation term of a word. -/
def Fz (zq : ℕ → ℤ) (w : List ℕ) : ℤ := ((wins w).map fun s => zq s - zq (rho s)).sum

/-- Live cell-phases of a row. -/
def pc (r : ℕ) : ℕ := nb r 0 + nb r 1 + nb r 2 + nb r 3 + nb r 4 + nb r 5

/-- Twelve times the density objective of a word of height `k`. -/
def midSum (k : ℕ) (w : List ℕ) : ℕ :=
  if k % 2 = 1 then 2 * pc (w.getD (k / 2) 0) else pc (w.getD (k / 2 - 1) 0) + pc (w.getD (k / 2) 0)

/-- **The certificate condition.**  For every word of height `k` (rows `< 64`) whose windows are
all allowed: `midSum/12 + (hH(keyR) - hH(keyL) + hV(keyT) - hV(keyB) + Fz) / D ≤ cn / cd`. -/
def ThinCoupledOK (k : ℕ) (allowed : ℕ → Bool) (hH hV zq : ℕ → ℤ) (D cn cd : ℕ) : Prop :=
  ∀ w : List ℕ, w.length = k → (∀ r ∈ w, r < 64) → (wins w).all allowed = true →
    (midSum k w : ℤ) * D * cd + 12 * cd * (hH (keyR w) - hH (keyL w) + hV (keyT w) - hV (keyB w)
      + Fz zq w) ≤ 12 * D * cn

/-! ## Reading words off a configuration -/

/-- The row of `x` at cells `(i, j), (i + 1, j), (i + 2, j)`, generations `x` and `life x`. -/
def rowAt (x : Config) (i j : ℤ) : ℕ :=
  bit (x (i, j)) + 2 * bit (x (i + 1, j)) + 4 * bit (x (i + 2, j)) +
    8 * bit (life x (i, j)) + 16 * bit (life x (i + 1, j)) + 32 * bit (life x (i + 2, j))

/-- The word of height `k` of `x` with lower-left cell `(i, j)`. -/
def wordAt (x : Config) (k : ℕ) (i j : ℤ) : List ℕ :=
  (List.range k).map fun r : ℕ => rowAt x i (j + (r : ℤ))

/-- The 3×3 pair-window code of `x` with lower-left cell `(i, j)`. -/
def winCode (x : Config) (i j : ℤ) : ℕ := code3 (rowAt x i j) (rowAt x i (j + 1)) (rowAt x i (j + 2))

end ThinCoupled
