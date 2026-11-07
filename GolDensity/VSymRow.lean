import GolDensity.VSym
import GolDensity.VPeriodBits

/-!
# Column symmetries preserve valid edges and live counts

A symmetry of the cylinder of circumference `p` permutes the rows (rotation `q ↦ q + a` or
reflection `q ↦ a - q`) and possibly exchanges the two generations.  On columns it is
`csym (rowPerm p a f ph)`.  It maps valid edges of the column graph to valid edges
(`edgeOK_perm`) and keeps the number of live cells of a column (`liveBits_perm`).  Both are proved
for an abstract row map with the needed properties, which are finite checks for a given `p`.
-/

namespace VSym
open Bitslice Finset

/-- The cell constraint at row `r` with explicit neighbouring rows `up`, `dn` and generations
`t`, `u` (`cellOK` is `cellAt` with `up = r - 1`, `dn = r + 1`, `u = 1 - t`). -/
def cellAt (L M R up r dn t u : ℕ) : Bool :=
  !((lifeRule (cb M r t) (bit (cb L up t) + bit (cb L r t) + bit (cb L dn t) + bit (cb M up t) +
        bit (cb M dn t) + bit (cb R up t) + bit (cb R r t) + bit (cb R dn t)) ^^ cb M r u) ||
    (cb L r u && decide (4 ≤ bit (cb L up t) + bit (cb L dn t) + bit (cb M up t) +
        bit (cb M r t) + bit (cb M dn t))) ||
    (cb R r u && decide (4 ≤ bit (cb R up t) + bit (cb R dn t) + bit (cb M up t) +
        bit (cb M r t) + bit (cb M dn t))))

theorem cellOK_eq (p L M R r t : ℕ) :
    cellOK p L M R r t = cellAt L M R ((r + p - 1) % p) r ((r + 1) % p) t (1 - t) := rfl

theorem cellAt_swap (L M R up r dn t u : ℕ) :
    cellAt L M R up r dn t u = cellAt L M R dn r up t u := by
  unfold cellAt
  have e1 : bit (cb L up t) + bit (cb L r t) + bit (cb L dn t) + bit (cb M up t) +
      bit (cb M dn t) + bit (cb R up t) + bit (cb R r t) + bit (cb R dn t) =
      bit (cb L dn t) + bit (cb L r t) + bit (cb L up t) + bit (cb M dn t) +
      bit (cb M up t) + bit (cb R dn t) + bit (cb R r t) + bit (cb R up t) := by omega
  have e2 : bit (cb L up t) + bit (cb L dn t) + bit (cb M up t) + bit (cb M r t) +
      bit (cb M dn t) = bit (cb L dn t) + bit (cb L up t) + bit (cb M dn t) + bit (cb M r t) +
      bit (cb M up t) := by omega
  have e3 : bit (cb R up t) + bit (cb R dn t) + bit (cb M up t) + bit (cb M r t) +
      bit (cb M dn t) = bit (cb R dn t) + bit (cb R up t) + bit (cb M dn t) + bit (cb M r t) +
      bit (cb M up t) := by omega
  rw [e1, e2, e3]

section perm
variable {p : ℕ} (σ ρ τ : ℕ → ℕ)
  (hcb : ∀ X q t, q < p → t < 2 → cb (σ X) q t = cb X (ρ q) (τ t))

include hcb in
theorem cellAt_perm (L M R up r dn t u : ℕ) (hup : up < p) (hr : r < p) (hdn : dn < p)
    (ht : t < 2) (hu : u < 2) :
    cellAt (σ L) (σ M) (σ R) up r dn t u = cellAt L M R (ρ up) (ρ r) (ρ dn) (τ t) (τ u) := by
  unfold cellAt
  simp only [hcb _ _ _ hup ht, hcb _ _ _ hr ht, hcb _ _ _ hdn ht, hcb _ _ _ hr hu]

variable (ρi : ℕ → ℕ) (hρ : ∀ q < p, ρ q < p) (hρi : ∀ q < p, ρi q < p)
  (hρρi : ∀ q < p, ρ (ρi q) = q) (hρiρ : ∀ q < p, ρi (ρ q) = q)
  (hτ : (τ 0 = 0 ∧ τ 1 = 1) ∨ (τ 0 = 1 ∧ τ 1 = 0))
  (hud : (∀ r < p, ρ ((r + p - 1) % p) = (ρ r + p - 1) % p ∧ ρ ((r + 1) % p) = (ρ r + 1) % p) ∨
    (∀ r < p, ρ ((r + p - 1) % p) = (ρ r + 1) % p ∧ ρ ((r + 1) % p) = (ρ r + p - 1) % p))

include hcb hρ hτ hud in
theorem cellOK_perm (hp : 0 < p) (L M R r t : ℕ) (hr : r < p) (ht : t < 2) :
    cellOK p (σ L) (σ M) (σ R) r t = cellOK p L M R (ρ r) (τ t) := by
  have hup : (r + p - 1) % p < p := Nat.mod_lt _ hp
  have hdn : (r + 1) % p < p := Nat.mod_lt _ hp
  have hτt : τ t < 2 := by rcases hτ with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> interval_cases t <;> omega
  have hτu : τ (1 - t) = 1 - τ t := by
    rcases hτ with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> interval_cases t <;> simp [h0, h1]
  rw [cellOK_eq, cellAt_perm σ ρ τ hcb L M R _ r _ t (1 - t) hup hr hdn ht (by omega), hτu,
    cellOK_eq]
  rcases hud with h | h
  · rw [(h r hr).1, (h r hr).2]
  · rw [(h r hr).1, (h r hr).2, cellAt_swap]

include hcb hρ hρi hρρi hρiρ hτ hud in
/-- **Symmetries map valid edges to valid edges.** -/
theorem edgeOK_perm (hp : 0 < p) (L M R : ℕ) :
    edgeOK p (σ L) (σ M) (σ R) = edgeOK p L M R := by
  have key : ∀ r < p, (cellOK p (σ L) (σ M) (σ R) r 0 && cellOK p (σ L) (σ M) (σ R) r 1) =
      (cellOK p L M R (ρ r) 0 && cellOK p L M R (ρ r) 1) := by
    intro r hr
    rw [cellOK_perm σ ρ τ hcb hρ hτ hud hp L M R r 0 hr (by norm_num),
      cellOK_perm σ ρ τ hcb hρ hτ hud hp L M R r 1 hr (by norm_num)]
    rcases hτ with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
    rw [Bool.and_comm]
  apply Bool.eq_iff_iff.mpr
  simp only [edgeOK, List.all_eq_true, List.mem_range]
  constructor
  · intro h r hr
    have := h (ρi r) (hρi r hr)
    rw [key _ (hρi r hr), hρρi r hr] at this
    exact this
  · intro h r hr
    rw [key r hr]
    exact h _ (hρ r hr)

include hcb hρ hρi hρρi hρiρ hτ in
/-- **Symmetries keep the number of live cells of a column.** -/
theorem liveBits_perm (M : ℕ) : liveBits p (σ M) = liveBits p M := by
  have hsum : ∀ X, liveBits p X = ∑ q ∈ range p, (bit (cb X q 0) + bit (cb X q 1)) := by
    intro X
    unfold liveBits
    rw [VBits.list_sum_range, VBits.sum_pairs (fun k => bit (X.testBit k)) p]
    rfl
  rw [hsum, hsum]
  have e : ∀ q ∈ range p, bit (cb (σ M) q 0) + bit (cb (σ M) q 1) =
      bit (cb M (ρ q) 0) + bit (cb M (ρ q) 1) := by
    intro q hq
    rw [mem_range] at hq
    rw [hcb _ _ _ hq (by norm_num), hcb _ _ _ hq (by norm_num)]
    rcases hτ with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
    omega
  rw [Finset.sum_congr rfl e]
  apply Finset.sum_nbij' ρ ρi
  · intro q hq; rw [mem_range] at hq ⊢; exact hρ q hq
  · intro q hq; rw [mem_range] at hq ⊢; exact hρi q hq
  · intro q hq; rw [mem_range] at hq; exact hρiρ q hq
  · intro q hq; rw [mem_range] at hq; exact hρρi q hq
  · intro q _; rfl

end perm

/-! ## The dihedral symmetries -/

/-- Rows: `q ↦ q + a` (`f = false`) or `q ↦ a - q` (`f = true`), modulo `p`. -/
def rmap (p a : ℕ) (f : Bool) (q : ℕ) : ℕ := if f then (a + p - q) % p else (q + a) % p

/-- Generations: exchanged iff `ph`. -/
def tmap (ph : Bool) (t : ℕ) : ℕ := if ph then 1 - t else t

/-- The position map of the column symmetry `(a, f, ph)`: bit `2 q + t` of the image is bit
`2 rmap(q) + tmap(t)` of the column. -/
def rowPerm (p a : ℕ) (f ph : Bool) : List ℕ :=
  (List.range (2 * p)).map fun k => 2 * rmap p a f (k / 2) + tmap ph (k % 2)

theorem cb_rowPerm {p a : ℕ} {f ph : Bool} (X q t : ℕ) (hq : q < p) (ht : t < 2) :
    cb (csym (rowPerm p a f ph) X) q t = cb X (rmap p a f q) (tmap ph t) := by
  unfold cb
  rw [testBit_csym]
  have hk : 2 * q + t < 2 * p := by omega
  have hlen : (rowPerm p a f ph).length = 2 * p := by simp [rowPerm]
  have hget : (rowPerm p a f ph).getD (2 * q + t) 0 = 2 * rmap p a f q + tmap ph t := by
    simp only [rowPerm, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some]
    rw [show (2 * q + t) / 2 = q by omega, show (2 * q + t) % 2 = t by omega]
  rw [hlen, hget]
  simp [hk]

end VSym
