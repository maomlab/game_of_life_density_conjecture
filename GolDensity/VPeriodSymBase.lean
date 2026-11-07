import GolDensity.VSymRow
import GolDensity.VPeriodPot

/-!
# Vertical periods by orbit checks: data and invariance

A symmetric certificate for vertical period `p` (`SymData`):
* 32 column symmetries `σ_g = csym (rowPerm p a f ph)` (a group, padded with repetitions), with
  inverse and multiplication tables;
* orbit representatives `rep i` (each the least column of its orbit) and, for every column `Y`,
  `Y = σ_{g(Y)} (rep (c(Y)))` (both packed into numbers);
* for each representative, the threshold planes of its row of the potential, stored sparsely.

The potential is `h(X, Y) = (row of rep(c(Y)))` read at `σ_{g(Y)}⁻¹ X`.  From finite checks
(`Facts`) it is invariant under the symmetries (`h_inv`).  The orbit checks and the density bound
are in `GolDensity/VPeriodSym.lean`.
-/

namespace VSym
open Bitslice

/-- The inverse row map. -/
def rinv (p a : ℕ) (f : Bool) (q : ℕ) : ℕ := if f then (a + p - q) % p else (q + p - a) % p

/-- The finite properties of a row symmetry used by `edgeOK_perm` and `liveBits_perm`. -/
def symOK (p a : ℕ) (f : Bool) : Bool :=
  (List.range p).all fun q =>
    decide (rmap p a f q < p) && decide (rinv p a f q < p) &&
    decide (rmap p a f (rinv p a f q) = q) && decide (rinv p a f (rmap p a f q) = q) &&
    (if f then decide (rmap p a f ((q + p - 1) % p) = (rmap p a f q + 1) % p) &&
        decide (rmap p a f ((q + 1) % p) = (rmap p a f q + p - 1) % p)
      else decide (rmap p a f ((q + p - 1) % p) = (rmap p a f q + p - 1) % p) &&
        decide (rmap p a f ((q + 1) % p) = (rmap p a f q + 1) % p))

/-- A symmetric certificate.  The representatives (`2p` bits each) and the table `(c, g)` of every
column (`cw + 5` bits each) are packed into numbers, so that the kernel reads them by shifts. -/
structure SymData where
  p : ℕ
  els : List (ℕ × Bool × Bool)
  inv : List ℕ
  mul : List (List ℕ)
  repN : ℕ
  cw : ℕ
  tabN : ℕ
  pos : List (List (List ℕ))

namespace SymData
variable (d : SymData)

def el (g : ℕ) : ℕ × Bool × Bool := d.els.getD g (0, false, false)
def perm (g : ℕ) : List ℕ := rowPerm d.p (d.el g).1 (d.el g).2.1 (d.el g).2.2
def sg (g X : ℕ) : ℕ := csym (d.perm g) X
def invOf (g : ℕ) : ℕ := d.inv.getD g 0
def mulOf (i j : ℕ) : ℕ := (d.mul.getD i []).getD j 0
def rep (i : ℕ) : ℕ := (d.repN >>> (2 * d.p * i)) % 2 ^ (2 * d.p)
def cOf (Y : ℕ) : ℕ := (d.tabN >>> ((d.cw + 5) * Y)) % 2 ^ d.cw
def gOf (Y : ℕ) : ℕ := (d.tabN >>> ((d.cw + 5) * Y + d.cw)) % 32
def rows (i : ℕ) : List ℕ := (d.pos.getD i []).map ofPos

/-- **The potential.** -/
def h (X Y : ℕ) : ℕ := hcount (d.rows (d.cOf Y)) (d.sg (d.invOf (d.gOf Y)) X)

def imgs (j : ℕ) : List ℕ := (List.range 32).map fun g => d.sg g (d.rep j)
def minv (i : ℕ) : List ℕ := (List.range 32).map fun g => d.sg (d.invOf g) (d.rep i)
def lsOf : List ℕ := (List.range (2 * d.p)).map fun k => vmask (2 * d.p + 5) k

/-- The finite facts. -/
structure Facts (n K : ℕ) : Prop where
  hp : 0 < d.p
  sym : ∀ g < 32, symOK d.p (d.el g).1 (d.el g).2.1 = true
  inv_lt : ∀ g < 32, d.invOf g < 32
  inv_l : ∀ g < 32, (d.perm (d.invOf g)).map (fun s => (d.perm g).getD s 0) = List.range (2 * d.p)
  inv_r : ∀ g < 32, (d.perm g).map (fun s => (d.perm (d.invOf g)).getD s 0) = List.range (2 * d.p)
  mul_lt : ∀ i < 32, ∀ j < 32, d.mulOf i j < 32
  mul_eq : ∀ i < 32, ∀ j < 32, (d.perm i).map (fun s => (d.perm j).getD s 0) = d.perm (d.mulOf i j)
  sorted : ∀ i j, i < j → j < n → d.rep i < d.rep j
  omin : ∀ i < n, ∀ g < 32, d.rep i ≤ d.sg g (d.rep i)
  tab : ∀ Y < 2 ^ (2 * d.p), d.cOf Y < n ∧ d.gOf Y < 32 ∧ d.sg (d.gOf Y) (d.rep (d.cOf Y)) = Y
  stab : ∀ i < n, ∀ g < 32, d.sg g (d.rep i) = d.rep i →
    ∀ l ∈ d.pos.getD i [], ∀ P ∈ l, (ofPos l).testBit (d.sg g P) = true
  pos_lt : ∀ i, ∀ l ∈ d.pos.getD i [], ∀ P ∈ l, P < 2 ^ (2 * d.p)
  nested : ∀ i < n, nestedOK (d.rows i) = true
  len : ∀ i, (d.pos.getD i []).length ≤ K

variable {d} {n K : ℕ} (F : d.Facts n K)
include F

omit F in
theorem perm_len (g : ℕ) : (d.perm g).length = 2 * d.p := by simp [perm, rowPerm]

theorem perm_lt (g : ℕ) : ∀ s ∈ d.perm g, s < 2 * d.p := by
  intro s hs
  simp only [perm, rowPerm, List.mem_map, List.mem_range] at hs
  obtain ⟨k, hk, rfl⟩ := hs
  have h1 : rmap d.p (d.el g).1 (d.el g).2.1 (k / 2) < d.p := by
    unfold rmap; split <;> exact Nat.mod_lt _ F.hp
  have h2 : tmap (d.el g).2.2 (k % 2) ≤ 1 := by unfold tmap; split <;> omega
  omega

omit F in
theorem sg_lt (g X : ℕ) : d.sg g X < 2 ^ (2 * d.p) := by
  have := csym_lt (d.perm g) X
  rwa [perm_len] at this

theorem sg_comp (i j X : ℕ) :
    d.sg i (d.sg j X) = csym ((d.perm i).map fun s => (d.perm j).getD s 0) X :=
  csym_comp (fun s hs => by rw [perm_len]; exact perm_lt F i s hs) X

theorem sg_inv_l {g X : ℕ} (hg : g < 32) (hX : X < 2 ^ (2 * d.p)) :
    d.sg (d.invOf g) (d.sg g X) = X := by
  rw [sg_comp F, F.inv_l g hg, csym_range hX]

theorem sg_inv_r {g X : ℕ} (hg : g < 32) (hX : X < 2 ^ (2 * d.p)) :
    d.sg g (d.sg (d.invOf g) X) = X := by
  rw [sg_comp F, F.inv_r g hg, csym_range hX]

theorem sg_mul {i j : ℕ} (hi : i < 32) (hj : j < 32) (X : ℕ) :
    d.sg i (d.sg j X) = d.sg (d.mulOf i j) X := by
  rw [sg_comp F, F.mul_eq i hi j hj]; rfl

theorem rep_lt {i : ℕ} (hi : i < n) : d.rep i < 2 ^ (2 * d.p) :=
  lt_of_le_of_lt (F.omin i hi 0 (by norm_num)) (sg_lt _ _)

/-- The symmetries preserve valid edges and live counts. -/
theorem edge_inv {g : ℕ} (hg : g < 32) (L M R : ℕ) :
    edgeOK d.p (d.sg g L) (d.sg g M) (d.sg g R) = edgeOK d.p L M R ∧
      liveBits d.p (d.sg g M) = liveBits d.p M := by
  have hs := F.sym g hg
  set a := (d.el g).1
  set f := (d.el g).2.1
  set ph := (d.el g).2.2
  simp only [symOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hcb : ∀ X q t, q < d.p → t < 2 → cb (d.sg g X) q t = cb X (rmap d.p a f q) (tmap ph t) :=
    fun X q t hq ht => cb_rowPerm X q t hq ht
  have hτ : (tmap ph 0 = 0 ∧ tmap ph 1 = 1) ∨ (tmap ph 0 = 1 ∧ tmap ph 1 = 0) := by
    cases ph <;> simp [tmap]
  have hρ : ∀ q < d.p, rmap d.p a f q < d.p := fun q hq => (hs q hq).1.1.1.1
  have hρi : ∀ q < d.p, rinv d.p a f q < d.p := fun q hq => (hs q hq).1.1.1.2
  have hρρi : ∀ q < d.p, rmap d.p a f (rinv d.p a f q) = q := fun q hq => (hs q hq).1.1.2
  have hρiρ : ∀ q < d.p, rinv d.p a f (rmap d.p a f q) = q := fun q hq => (hs q hq).1.2
  have hud : (∀ r < d.p, rmap d.p a f ((r + d.p - 1) % d.p) = (rmap d.p a f r + d.p - 1) % d.p ∧
        rmap d.p a f ((r + 1) % d.p) = (rmap d.p a f r + 1) % d.p) ∨
      (∀ r < d.p, rmap d.p a f ((r + d.p - 1) % d.p) = (rmap d.p a f r + 1) % d.p ∧
        rmap d.p a f ((r + 1) % d.p) = (rmap d.p a f r + d.p - 1) % d.p) := by
    cases hf : f
    · left; intro r hr; have := (hs r hr).2; simp only [hf] at this
      simpa [Bool.and_eq_true, decide_eq_true_eq] using this
    · right; intro r hr; have := (hs r hr).2; simp only [hf] at this
      simpa [Bool.and_eq_true, decide_eq_true_eq] using this
  exact ⟨edgeOK_perm (d.sg g) (rmap d.p a f) (tmap ph) hcb (rinv d.p a f) hρ hρi hρρi hρiρ hτ hud
    F.hp L M R, liveBits_perm (d.sg g) (rmap d.p a f) (tmap ph) hcb (rinv d.p a f) hρ hρi hρρi hρiρ
    hτ M⟩

/-- Rows of representatives are invariant under their stabilizers. -/
theorem hcount_inv {i g Z : ℕ} (hi : i < n) (hg : g < 32) (hfix : d.sg g (d.rep i) = d.rep i)
    (hZ : Z < 2 ^ (2 * d.p)) : hcount (d.rows i) (d.sg g Z) = hcount (d.rows i) Z := by
  have hfix' : d.sg (d.invOf g) (d.rep i) = d.rep i := by
    conv_lhs => rw [← hfix]
    exact sg_inv_l F hg (rep_lt F hi)
  have key : ∀ l ∈ d.pos.getD i [], (ofPos l).testBit (d.sg g Z) = (ofPos l).testBit Z := by
    intro l hl
    rw [testBit_ofPos, testBit_ofPos]
    apply decide_eq_decide.mpr
    constructor
    · intro h
      have := F.stab i hi (d.invOf g) (F.inv_lt g hg) hfix' l hl _ h
      rwa [sg_inv_l F hg hZ, testBit_ofPos, decide_eq_true_eq] at this
    · intro h
      have := F.stab i hi g hg hfix l hl Z h
      rwa [testBit_ofPos, decide_eq_true_eq] at this
  unfold hcount rows
  rw [List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro l hl
  simp only [Function.comp, key l hl]

theorem rep_unique {c c' t : ℕ} (hc : c < n) (hc' : c' < n) (ht : t < 32)
    (h : d.sg t (d.rep c) = d.rep c') : c = c' := by
  have h1 : d.rep c ≤ d.rep c' := h ▸ F.omin c hc t ht
  have h2 : d.sg (d.invOf t) (d.rep c') = d.rep c := by rw [← h]; exact sg_inv_l F ht (rep_lt F hc)
  have h3 : d.rep c' ≤ d.rep c := h2 ▸ F.omin c' hc' _ (F.inv_lt t ht)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := F.sorted c c' hlt hc'; omega
  · have := F.sorted c' c hlt hc; omega

/-- **The potential is invariant under the symmetries.** -/
theorem h_inv {s X Y : ℕ} (hs : s < 32) (hX : X < 2 ^ (2 * d.p)) (hY : Y < 2 ^ (2 * d.p)) :
    d.h (d.sg s X) (d.sg s Y) = d.h X Y := by
  obtain ⟨hc, hg, hYe⟩ := F.tab Y hY
  obtain ⟨hc', hg', hYe'⟩ := F.tab (d.sg s Y) (sg_lt _ _)
  set c := d.cOf Y
  set g := d.gOf Y
  set c' := d.cOf (d.sg s Y)
  set g' := d.gOf (d.sg s Y)
  set t := d.mulOf (d.invOf g') (d.mulOf s g)
  have ht : t < 32 := F.mul_lt _ (F.inv_lt g' hg') _ (F.mul_lt s hs g hg)
  have hmid : ∀ Z, d.sg t Z = d.sg (d.invOf g') (d.sg s (d.sg g Z)) := by
    intro Z
    rw [← sg_mul F (F.inv_lt g' hg') (F.mul_lt s hs g hg), ← sg_mul F hs hg]
  have htc : d.sg t (d.rep c) = d.rep c' := by
    rw [hmid, hYe, ← hYe', sg_inv_l F hg' (rep_lt F hc')]
  have hcc : c = c' := rep_unique F hc hc' ht htc
  have hfix : d.sg t (d.rep c) = d.rep c := by rw [htc, ← hcc]
  have hX' : d.sg (d.invOf g') (d.sg s X) = d.sg t (d.sg (d.invOf g) X) := by
    rw [hmid, sg_inv_r F hg hX]
  unfold h
  rw [show d.cOf (d.sg s Y) = c' from rfl, show d.gOf (d.sg s Y) = g' from rfl, hX', ← hcc,
    hcount_inv F hc ht hfix (sg_lt _ _)]

theorem h_rep {i L : ℕ} (hi : i < n) (hL : L < 2 ^ (2 * d.p)) :
    d.h L (d.rep i) = hcount (d.rows i) L := by
  obtain ⟨hc, hg, he⟩ := F.tab (d.rep i) (rep_lt F hi)
  unfold h
  set c0 := d.cOf (d.rep i) with hc0
  set g0 := d.gOf (d.rep i) with hg0
  have hci : c0 = i := rep_unique F hc hi hg he
  rw [hci] at he
  have hfix' : d.sg (d.invOf g0) (d.rep i) = d.rep i := by
    conv_lhs => rw [← he]
    exact sg_inv_l F hg (rep_lt F hi)
  rw [hci, hcount_inv F hi (F.inv_lt _ hg) hfix' hL]

end SymData
/-! ## Turning list checks into the facts -/

theorem of_all_range {n : ℕ} {f : ℕ → Bool} (h : (List.range n).all f = true) :
    ∀ i < n, f i = true := by
  intro i hi
  rw [List.all_eq_true] at h
  exact h i (List.mem_range.mpr hi)

theorem of_range' (a b : ℕ) {f : ℕ → Bool} (h : (List.range' a (b - a)).all f = true) :
    ∀ i, a ≤ i → i < b → f i = true := by
  intro i h1 h2
  rw [List.all_eq_true] at h
  exact h i (List.mem_range'_1.mpr ⟨h1, by omega⟩)

theorem lt_of_consec {r : ℕ → ℕ} {n : ℕ} (h : ∀ i, i + 1 < n → r i < r (i + 1)) :
    ∀ i j, i < j → j < n → r i < r j := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h1 | h1
    · exact lt_trans (ih h1 (by omega)) (h j hj)
    · subst h1; exact h i hj

theorem of_getD_all {α : Type} {l : List (List α)} {f : List α → Bool} (h : l.all f = true)
    (hnil : f [] = true) (i : ℕ) : f (l.getD i []) = true := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : l[i]? with
  | none => simpa using hnil
  | some x =>
    rw [List.all_eq_true] at h
    simpa using h x (List.mem_of_getElem? hx)

end VSym
