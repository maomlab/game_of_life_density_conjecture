import GolDensity.StripMarkedNum

/-!
# The vertex test of a numbered marked certificate (2026-12-27, ROADMAP P.4)

One test for every stored vertex: its silent steps, and its letters.  The letters that a strip may read next are computed as a mask of 512
bits (`allowed`), the column letter `c` and the marks `m` of the column before at place `c + 64 m`; the list of the vertex must have exactly
these letters.  `density_of_numbered`: the tests give the density bound for every oscillator whose windows lie in the set of the certificate.
-/

open Finset

namespace StripRegular

namespace MNum

variable (N : MNum)

/-! ### Letters of the two row pairs from a column letter and marks -/

/-- `joinC e (udN e')`. -/
def jc (e e' : ℕ) : ℕ := e % 4 + 4 * (e' % 2) + 8 * (e / 4 % 4) + 32 * (e' / 4 % 2)

/-- `joinM e (udN e')`. -/
def jm (e e' : ℕ) : ℕ := e / 16 % 4 + 4 * (e' / 16 % 2)

/-- The letter of the upper row pair. -/
def topL (c m : ℕ) : ℕ := c % 4 + 4 * (c / 8 % 4) + 16 * (m % 4)

/-- The letter of the lower row pair, outer row first. -/
def botL (c m : ℕ) : ℕ := c / 4 % 2 + 2 * (c / 2 % 2) + 4 * (c / 32 % 2) + 8 * (c / 16 % 2) + 16 * (m / 4 % 2) + 32 * (m / 2 % 2)

theorem udN_bits (g : ℕ) : udN g / 2 % 2 = g % 2 ∧ udN g / 8 % 2 = g / 4 % 2 ∧ udN g / 32 % 2 = g / 16 % 2 := by
  unfold udN
  have h0 : g % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h1 : g / 2 % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h2 : g / 4 % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h3 : g / 8 % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h4 : g / 16 % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h5 : g / 32 % 2 < 2 := Nat.mod_lt _ (by norm_num)
  generalize g % 2 = b0 at *; generalize g / 2 % 2 = b1 at *; generalize g / 4 % 2 = b2 at *
  generalize g / 8 % 2 = b3 at *; generalize g / 16 % 2 = b4 at *; generalize g / 32 % 2 = b5 at *
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem jc_eq (e e' : ℕ) : jc e e' = joinC e (udN e') := by
  unfold jc joinC; rw [(udN_bits e').1, (udN_bits e').2.1]

theorem jm_eq (e e' : ℕ) : jm e e' = joinM e (udN e') := by
  unfold jm joinM; rw [(udN_bits e').2.2]

theorem top_bot : ∀ e e' : Fin 64, fits e (udL e') = true → topL (jc e e') (jm e e') = e ∧ botL (jc e e') (jm e e') = e' := by decide +kernel

/-! ### The letters that may come next -/

/-- The bytes of a mask of 64 bits, joined. -/
def or8 (w : ℕ) : ℕ := (List.range 8).foldr (fun z acc => Nat.lor (Nat.shiftRight w (8 * z)) acc) 0

/-- Every bit of a byte, eight times. -/
def spread (y : ℕ) : ℕ := (List.range 8).foldr (fun b acc => Nat.lor (if y.testBit b then Nat.shiftLeft 255 (8 * b) else 0) acc) 0

/-- The windows as a set. -/
def Win (w : ℕ × ℕ × ℕ) : Bool := decide (w.1 < 64) && decide (w.2.1 < 64) && decide (w.2.2 < 64) && (N.wm w.1 w.2.1).testBit w.2.2

/-- The letters `c + 64 m` after three columns `c0, c1, c2` of `(y, life y)` with the marks `m0, m1` on the first two. -/
def allowed (c0 c1 c2 m0 m1 : ℕ) : ℕ :=
  (List.range 8).foldr (fun m acc => Nat.lor (if (N.wm (upC c0 m0) (upC c1 m1)).testBit (upC c2 m) then
    Nat.shiftLeft (Nat.land (N.wm c1 c2) (spread (or8 (N.wm (upC c1 m1) (upC c2 m))))) (64 * m) else 0) acc) 0

/-- The letters `c + 64 m` that a state of kind `κ` reads, as the upper (`topL`) or the lower (`botL`) state. -/
def reads (L : ℕ → ℕ → ℕ) (κ : ℕ) : ℕ :=
  lmask ((List.range 512).filter fun x => decide (allow κ (L (x % 64) (x / 64)) ≠ 0) && decide (allow κ (L (x % 64) (x / 64)) < 64))

theorem testBit_foldr {f : ℕ → ℕ} {n : ℕ} : ∀ {l : List ℕ} {z : ℕ}, z ∈ l → (f z).testBit n = true →
    (l.foldr (fun z acc => Nat.lor (f z) acc) 0).testBit n = true := by
  intro l
  induction l with
  | nil => intro z hz; simp at hz
  | cons a l ih =>
    intro z hz h
    show ((f a) ||| (l.foldr (fun z acc => Nat.lor (f z) acc) 0)).testBit n = true
    rw [Nat.testBit_or]
    rcases List.mem_cons.mp hz with rfl | hz
    · rw [h]; rfl
    · rw [ih hz h]; simp

theorem testBit_or8 {w y z : ℕ} (hz : z < 8) (h : w.testBit (y + 8 * z) = true) : (or8 w).testBit y = true := by
  refine testBit_foldr (f := fun z => Nat.shiftRight w (8 * z)) (List.mem_range.mpr hz) ?_
  show (w >>> (8 * z)).testBit y = true
  rw [Nat.testBit_shiftRight, Nat.add_comm]; exact h

theorem testBit_spread {y b x : ℕ} (hb : b < 8) (hx : x < 8) (h : y.testBit b = true) : (spread y).testBit (x + 8 * b) = true := by
  refine testBit_foldr (f := fun b => if y.testBit b then Nat.shiftLeft 255 (8 * b) else 0) (List.mem_range.mpr hb) ?_
  rw [ite_eq_left h]
  show (255 <<< (8 * b)).testBit (x + 8 * b) = true
  rw [Nat.testBit_shiftLeft]
  have e : x + 8 * b - 8 * b = x := by omega
  rw [e]
  have h255 : ∀ x < 8, Nat.testBit 255 x = true := by decide
  simp [h255 x hx]

variable {N}

theorem testBit_allowed {c0 c1 c2 m0 m1 c m : ℕ} (hc : c < 64) (hm : m < 8) (h1 : (N.wm c1 c2).testBit c = true)
    (h2 : (N.wm (upC c0 m0) (upC c1 m1)).testBit (upC c2 m) = true)
    (h3 : ∃ z < 8, (N.wm (upC c1 m1) (upC c2 m)).testBit (c / 8 + 8 * z) = true) :
    (N.allowed c0 c1 c2 m0 m1).testBit (c + 64 * m) = true := by
  refine testBit_foldr (f := fun m => if (N.wm (upC c0 m0) (upC c1 m1)).testBit (upC c2 m) then
    Nat.shiftLeft (Nat.land (N.wm c1 c2) (spread (or8 (N.wm (upC c1 m1) (upC c2 m))))) (64 * m) else 0) (List.mem_range.mpr hm) ?_
  rw [ite_eq_left h2]
  show ((N.wm c1 c2 &&& spread (or8 (N.wm (upC c1 m1) (upC c2 m)))) <<< (64 * m)).testBit (c + 64 * m) = true
  rw [Nat.testBit_shiftLeft]
  have e : c + 64 * m - 64 * m = c := by omega
  rw [e, Nat.testBit_and, h1]
  obtain ⟨z, hz, h⟩ := h3
  have hs := testBit_spread (x := c % 8) (b := c / 8) (by omega) (by omega) (testBit_or8 hz h)
  have e2 : c % 8 + 8 * (c / 8) = c := by omega
  rw [e2] at hs
  simp [hs]

theorem testBit_reads {L : ℕ → ℕ → ℕ} {κ c m : ℕ} (hc : c < 64) (hm : m < 8) (h0 : allow κ (L c m) ≠ 0) (h1 : allow κ (L c m) < 64) :
    (reads L κ).testBit (c + 64 * m) = true := by
  unfold reads
  rw [testBit_lmask, List.mem_filter]
  have a : (c + 64 * m) % 64 = c := by omega
  have b : (c + 64 * m) / 64 = m := by omega
  refine ⟨List.mem_range.mpr (by omega), ?_⟩
  rw [a, b]
  simp [h0, h1]

/-! ### The test of a vertex -/

variable (N)

/-- The excess of the middle cell of a column letter. -/
def chiN (c : ℕ) : ℤ := if bitk c 1 = 1 ∧ bitk c 4 = 1 then 1 else if bitk c 1 = 0 ∧ bitk c 4 = 0 then -1 else 0

/-- What is paid for the middle cell of a window, times `D`. -/
def payN (w w' : ℕ × ℕ × ℕ) : ℤ := N.D * chiN w.2.1 + (N.blk w w' + (N.tie w - N.tie w'))

/-- The vertex `j` is the pair `a, b` or `b, a`. -/
def isAt (j a b : ℕ) : Bool := Nat.blt j N.nv && ((Nat.beq (N.vt j) a && Nat.beq (N.vb j) b) || (Nat.beq (N.vt j) b && Nat.beq (N.vb j) a))

/-- The vertices are stored once, in order. -/
def orderOK (i : ℕ) : Bool :=
  Nat.ble (N.vt i) (N.vb i) && Nat.blt (N.vb i) N.K && (Nat.ble N.nv (i + 1) ||
    (Nat.blt (N.vt i) (N.vt (i + 1)) || (Nat.beq (N.vt i) (N.vt (i + 1)) && Nat.blt (N.vb i) (N.vb (i + 1)))))

/-- The silent step `s` of the upper state leads to the vertex `j`. -/
def silT (i s j : ℕ) : Bool := N.isAt j (N.tab (N.vt i) s - 1) (N.vb i) && decide (N.hv j + N.phi (N.vt i) s ≤ N.hv i)

/-- The silent step `s` of the lower state. -/
def silB (i s j : ℕ) : Bool := N.isAt j (N.vt i) (N.tab (N.vb i) s - 1) && decide (N.hv j + N.phi (N.vb i) s ≤ N.hv i)

/-- All silent steps of the vertex `i`; `sil i 0, …, sil i 3` name their targets. -/
def silOK (i : ℕ) : Bool :=
  (if N.kind (N.vt i) = 2 then N.silT i 51 (N.sil i 0) && N.silT i 60 (N.sil i 1) else if N.kind (N.vt i) = 3 then N.silT i 48 (N.sil i 0) else true) &&
  (if N.kind (N.vb i) = 2 then N.silB i 51 (N.sil i 2) && N.silB i 60 (N.sil i 3) else if N.kind (N.vb i) = 3 then N.silB i 48 (N.sil i 2) else true)

/-- The column letter `t` (`0` the oldest) of the vertex, and the marks read with it. -/
def colAt (i t : ℕ) : ℕ := jc (N.last (N.vt i) / 64 ^ (2 - t) % 64) (N.last (N.vb i) / 64 ^ (2 - t) % 64)

def markAt (i t : ℕ) : ℕ := jm (N.last (N.vt i) / 64 ^ (2 - t) % 64) (N.last (N.vb i) / 64 ^ (2 - t) % 64)

/-- What the vertex `i` pays when the next letters bring the marks `m`. -/
def payAtN (i m : ℕ) : ℤ :=
  N.payN (N.colAt i 0, N.colAt i 1, N.colAt i 2) (upC (N.colAt i 0) (N.markAt i 1), upC (N.colAt i 1) (N.markAt i 2), upC (N.colAt i 2) m)

/-- The letter `x = c + 64 m` leads to the vertex `j`. -/
def edgeOK (i : ℕ) (e : ℕ × ℕ) : Bool :=
  N.isAt e.2 (N.tab (N.vt i) (topL (e.1 % 64) (e.1 / 64)) - 1) (N.tab (N.vb i) (botL (e.1 % 64) (e.1 / 64)) - 1) &&
    decide (N.payAtN i (e.1 / 64) - N.eta + N.hv e.2 + N.phi (N.vt i) (topL (e.1 % 64) (e.1 / 64)) + N.phi (N.vb i) (botL (e.1 % 64) (e.1 / 64)) ≤ N.hv i)

/-- All letters that may come next are in the list of the vertex, and lead on. -/
def readOK (i : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.land (N.allowed (N.colAt i 0) (N.colAt i 1) (N.colAt i 2) (N.markAt i 1) (N.markAt i 2)) (reads topL (N.kind (N.vt i))))
    (reads botL (N.kind (N.vb i)))) (lmask ((N.succ i).map Prod.fst)) && (N.succ i).all (N.edgeOK i)

/-- The test of the vertex `i`. -/
def vertexOK (i : ℕ) : Bool := N.orderOK i && N.silOK i && N.readOK i

/-! ### From the tests to the hypotheses -/

variable {N}
variable (hK : 0 < N.K) (hst : ∀ k < N.K, N.stateOK k = true) (hv : ∀ i < N.nv, N.vertexOK i = true)

theorem order_spec {i : ℕ} (h : N.vertexOK i = true) : N.vt i ≤ N.vb i ∧ N.vb i < N.K ∧
    (i + 1 < N.nv → N.vt i < N.vt (i + 1) ∨ (N.vt i = N.vt (i + 1) ∧ N.vb i < N.vb (i + 1))) := by
  unfold vertexOK orderOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, _⟩ := h
  refine ⟨h1, h2, fun hi => ?_⟩
  rcases h3 with h3 | h3 | h3
  · omega
  · exact Or.inl h3
  · exact Or.inr h3

include hv in
/-- The vertices are in strictly increasing order. -/
theorem order_lt {i j : ℕ} (hij : i < j) (hj : j < N.nv) : N.vt i < N.vt j ∨ (N.vt i = N.vt j ∧ N.vb i < N.vb j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h := (order_spec (hv j (by omega))).2.2 hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h' | h'
    · have := ih h' (by omega); omega
    · subst h'; exact h

/-- The vertex `i` is the pair `a, b` in one of the two orders. -/
def At (N : MNum) (i a b : ℕ) : Prop := i < N.nv ∧ ((N.vt i = a ∧ N.vb i = b) ∨ (N.vt i = b ∧ N.vb i = a))

theorem isAt_iff {j a b : ℕ} : N.isAt j a b = true ↔ N.At j a b := by
  unfold isAt At
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq]

theorem At.symm {i a b : ℕ} (h : N.At i a b) : N.At i b a := ⟨h.1, h.2.symm⟩

include hv in
theorem At.unique {i j a b : ℕ} (hi : N.At i a b) (hj : N.At j a b) : i = j := by
  have h1 := (order_spec (hv i hi.1)).1; have h2 := (order_spec (hv j hj.1)).1
  have e : N.vt i = N.vt j ∧ N.vb i = N.vb j := by
    rcases hi.2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hj.2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> omega
  rcases lt_trichotomy i j with h | h | h
  · have := order_lt hv h hj.1; omega
  · exact h
  · have := order_lt hv h hi.1; omega

/-- The stored pairs. -/
def Stored (N : MNum) (k q : Fin N.K) : Prop := ∃ i < N.nv, N.vt i = k ∧ N.vb i = q

open Classical in
/-- The potential of a pair. -/
noncomputable def pot (N : MNum) (k q : Fin N.K) : ℝ := if h : ∃ i, N.At i k q then (N.hv h.choose : ℝ) / N.D else 0

include hv in
theorem pot_at {i : ℕ} {k q : Fin N.K} (h : N.At i k q) : N.pot k q = (N.hv i : ℝ) / N.D := by
  have hex : ∃ i, N.At i k q := ⟨i, h⟩
  unfold pot
  rw [dite_eq_left hex, At.unique hv hex.choose_spec h]

include hv in
theorem pot_symm (k q : Fin N.K) : N.pot k q = N.pot q k := by
  by_cases hex : ∃ i, N.At i k q
  · obtain ⟨i, h⟩ := hex
    rw [pot_at hv h, pot_at hv h.symm]
  · have hex' : ¬ ∃ i, N.At i q k := fun ⟨i, h⟩ => hex ⟨i, h.symm⟩
    unfold pot
    rw [dite_eq_right hex, dite_eq_right hex']

theorem stored_of_at {i : ℕ} {k q : Fin N.K} (h : N.At i k q) : N.Stored k q ∨ N.Stored q k := by
  rcases h.2 with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨i, h.1, a, b⟩
  · exact Or.inr ⟨i, h.1, a, b⟩

theorem div_le_of {a b : ℤ} (hD : 0 < N.D) (h : a ≤ b) : (a : ℝ) / N.D ≤ (b : ℝ) / N.D := by
  have : (0 : ℝ) < N.D := by exact_mod_cast hD
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) this.le

/-- What the rule does in a kind: which silent letter, and that it is tested. -/
theorem quiet_cases (κ g g' : ℕ) (h : quiet κ g g' ≠ 0) :
    (κ = 2 ∧ (quiet κ g g' = 51 ∨ quiet κ g g' = 60)) ∨ (κ = 3 ∧ quiet κ g g' = 48) := by
  unfold quiet at h ⊢
  split_ifs at h ⊢ with h1 h2 h3
  · exact Or.inl ⟨h1, Or.inl rfl⟩
  · exact Or.inl ⟨h1, Or.inr rfl⟩
  · exact Or.inr ⟨h3.1, rfl⟩
  · exact absurd rfl h

/-- A silent step of the table is an entry. -/
theorem rule_some {k : Fin N.K} {g g' : Fin 64} {t : Fin N.K} (hst : ∀ k < N.K, N.stateOK k = true) (h : (N.table hK).rule k g g' = some t) :
    quiet (N.kind k) g g' ≠ 0 ∧ N.tab k (quiet (N.kind k) g g') = t + 1 := by
  change (if _ then _ else _) = _ at h
  split_ifs at h with hq
  exact ⟨hq, (go_some (hK := hK) ((state_spec (hst k k.isLt)).2.2.2.2.2 _ (quiet_lt _ _ _)).1 h).1⟩

include hst hv in
theorem silent_top (hD : 0 < N.D) (k q : Fin N.K) (g g' : Fin 64) (t : Fin N.K) (hR : N.Stored k q) (hr : (N.table hK).rule k g g' = some t) :
    (N.Stored t q ∨ N.Stored q t) ∧ N.pot t q + (N.table hK).ψ k g g' ≤ N.pot k q := by
  obtain ⟨i, hi, a, b⟩ := hR
  obtain ⟨hq, ht⟩ := rule_some hK hst hr
  have hs := hv i hi
  unfold vertexOK silOK at hs
  simp only [Bool.and_eq_true] at hs
  have hs := hs.1.2.1
  have key : ∀ s j, quiet (N.kind k) g g' = s → N.silT i s j = true → (N.Stored t q ∨ N.Stored q t) ∧ N.pot t q + (N.table hK).ψ k g g' ≤ N.pot k q := by
    intro s j e h
    unfold silT at h
    rw [Bool.and_eq_true, isAt_iff, decide_eq_true_eq, a, b, ← e, ht, Nat.add_sub_cancel] at h
    refine ⟨stored_of_at h.1, ?_⟩
    rw [pot_at hv h.1, pot_at hv (i := i) ⟨hi, Or.inl ⟨a, b⟩⟩]
    show _ + (if quiet (N.kind k) g g' = 0 then (0 : ℝ) else (N.phi k (quiet (N.kind k) g g') : ℝ) / N.D) ≤ _
    rw [ite_eq_right hq, ← add_div]
    have := div_le_of hD h.2
    push_cast at this
    exact this
  rw [a] at hs
  rcases quiet_cases _ _ _ hq with ⟨c, e | e⟩ | ⟨c, e⟩
  · rw [ite_eq_left c, Bool.and_eq_true] at hs; exact key 51 _ e hs.1
  · rw [ite_eq_left c, Bool.and_eq_true] at hs; exact key 60 _ e hs.2
  · rw [ite_eq_right (by omega), ite_eq_left c] at hs; exact key 48 _ e hs

include hst hv in
theorem silent_bot (hD : 0 < N.D) (k q : Fin N.K) (g g' : Fin 64) (t : Fin N.K) (hR : N.Stored k q) (hr : (N.table hK).rule q g g' = some t) :
    (N.Stored k t ∨ N.Stored t k) ∧ N.pot k t + (N.table hK).ψ q g g' ≤ N.pot k q := by
  obtain ⟨i, hi, a, b⟩ := hR
  obtain ⟨hq, ht⟩ := rule_some hK hst hr
  have hs := hv i hi
  unfold vertexOK silOK at hs
  simp only [Bool.and_eq_true] at hs
  have hs := hs.1.2.2
  have key : ∀ s j, quiet (N.kind q) g g' = s → N.silB i s j = true → (N.Stored k t ∨ N.Stored t k) ∧ N.pot k t + (N.table hK).ψ q g g' ≤ N.pot k q := by
    intro s j e h
    unfold silB at h
    rw [Bool.and_eq_true, isAt_iff, decide_eq_true_eq, a, b, ← e, ht, Nat.add_sub_cancel] at h
    refine ⟨stored_of_at h.1, ?_⟩
    rw [pot_at hv h.1, pot_at hv (i := i) ⟨hi, Or.inl ⟨a, b⟩⟩]
    show _ + (if quiet (N.kind q) g g' = 0 then (0 : ℝ) else (N.phi q (quiet (N.kind q) g g') : ℝ) / N.D) ≤ _
    rw [ite_eq_right hq, ← add_div]
    have := div_le_of hD h.2
    push_cast at this
    exact this
  rw [b] at hs
  rcases quiet_cases _ _ _ hq with ⟨c, e | e⟩ | ⟨c, e⟩
  · rw [ite_eq_left c, Bool.and_eq_true] at hs; exact key 51 _ e hs.1
  · rw [ite_eq_left c, Bool.and_eq_true] at hs; exact key 60 _ e hs.2
  · rw [ite_eq_right (by omega), ite_eq_left c] at hs; exact key 48 _ e hs

/-! ### Letters read -/

theorem lastT_top (k : ℕ) : (((N.lastT k).1 : ℕ) = N.last k / 64 ^ (2 - 0) % 64) ∧ (((N.lastT k).2.1 : ℕ) = N.last k / 64 ^ (2 - 1) % 64) ∧
    (((N.lastT k).2.2 : ℕ) = N.last k / 64 ^ (2 - 2) % 64) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [lastT]

theorem seen1_num (i : ℕ) : seen1 (N.lastT (N.vt i)) (udT (N.lastT (N.vb i))) = (N.colAt i 0, N.colAt i 1, N.colAt i 2) := by
  obtain ⟨a0, a1, a2⟩ := lastT_top (N := N) (N.vt i)
  obtain ⟨b0, b1, b2⟩ := lastT_top (N := N) (N.vb i)
  unfold seen1 udT colAt
  rw [jc_eq, jc_eq, jc_eq, ← a0, ← a1, ← a2, ← b0, ← b1, ← b2]
  rfl

theorem seen2_num (i : ℕ) (e e' : Fin 64) : seen2 (N.lastT (N.vt i)) (udT (N.lastT (N.vb i))) e (udL e') =
    (upC (N.colAt i 0) (N.markAt i 1), upC (N.colAt i 1) (N.markAt i 2), upC (N.colAt i 2) (jm e e')) := by
  obtain ⟨a0, a1, a2⟩ := lastT_top (N := N) (N.vt i)
  obtain ⟨b0, b1, b2⟩ := lastT_top (N := N) (N.vb i)
  unfold seen2 udT colAt markAt
  rw [jc_eq, jc_eq, jc_eq, jm_eq, jm_eq, jm_eq, ← a0, ← a1, ← a2, ← b0, ← b1, ← b2]
  rfl

theorem win_bit {a b c : ℕ} (h : N.Win (a, b, c) = true) : (N.wm a b).testBit c = true := by
  unfold Win at h
  rw [Bool.and_eq_true] at h
  exact h.2

/-- A letter read is an entry that the kind allows. -/
theorem step_some {k t : Fin N.K} {g : Fin 64} (hst : ∀ k < N.K, N.stateOK k = true) (h : (N.table hK).step k g = some t) :
    N.tab k g = t + 1 ∧ allow (N.kind k) g ≠ 0 ∧ allow (N.kind k) g < 64 := by
  obtain ⟨h1, h2, h3, _⟩ := go_some (hK := hK) ((state_spec (hst k k.isLt)).2.2.2.2.2 g g.isLt).1 h
  refine ⟨h1, fun h0 => ?_, by simpa using h2⟩
  rw [h0] at h3
  simp at h3

/-- The block term and the tie of a numbered certificate. -/
noncomputable def blkR (N : MNum) (w w' : ℕ × ℕ × ℕ) : ℝ := (N.blk w w' : ℝ) / N.D

noncomputable def tieR (N : MNum) (w : ℕ × ℕ × ℕ) : ℝ := (N.tie w : ℝ) / N.D

theorem pay_num (hD : 0 < N.D) (w w' : ℕ × ℕ × ℕ) : payAt N.blkR N.tieR w w' = (N.payN w w' : ℝ) / N.D := by
  have h : (N.D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  unfold payAt payN blkR tieR chiN
  push_cast
  field_simp

include hst hv in
theorem read_rows (hD : 0 < N.D) (k q k' q' : Fin N.K) (e e' : Fin 64) (hR : N.Stored k q)
    (hsh : showsOK N.Win (N.lastT k) (udT (N.lastT q)) e (udL e') = true) (hk : (N.table hK).step k e = some k')
    (hq : (N.table hK).step q e' = some q') :
    (N.Stored k' q' ∨ N.Stored q' k') ∧
      payAt N.blkR N.tieR (seen1 (N.lastT k) (udT (N.lastT q))) (seen2 (N.lastT k) (udT (N.lastT q)) e (udL e')) - (N.eta : ℝ) / N.D +
        N.pot k' q' + (N.table hK).φ k e + (N.table hK).φ q e' ≤ N.pot k q := by
  obtain ⟨i, hi, a, b⟩ := hR
  obtain ⟨t1, t2, t3⟩ := step_some hK hst hk
  obtain ⟨u1, u2, u3⟩ := step_some hK hst hq
  have hs := hv i hi
  unfold vertexOK readOK at hs
  simp only [Bool.and_eq_true, Nat.beq_eq] at hs
  obtain ⟨_, hmask, hall⟩ := hs
  rw [← a, ← b] at hsh ⊢
  rw [seen1_num, seen2_num]
  unfold showsOK at hsh
  rw [seen1_num, seen2_num] at hsh
  simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range] at hsh
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hfit⟩, w1⟩, w2⟩, w3⟩, z, hz, w4⟩ := hsh
  obtain ⟨tb1, tb2⟩ := top_bot e e' hfit
  have hjc : joinC e (udL e') = jc e e' := (jc_eq _ _).symm
  rw [hjc] at w2 w4
  have hc : jc e e' < 64 := by rw [jc_eq]; exact joinC_lt _ _
  have hm : jm e e' < 8 := by rw [jm_eq]; exact joinM_lt _ _
  -- the letter is in the mask, so in the list
  have hin : (jc e e' + 64 * jm e e') ∈ (N.succ i).map Prod.fst := by
    rw [← testBit_lmask, ← hmask]
    change Nat.testBit ((N.allowed _ _ _ _ _ &&& reads topL _) &&& reads botL _) _ = true
    rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨testBit_allowed hc hm (win_bit w2) (win_bit w3) ⟨Nat.xor (jc e e' % 8) z, ?_, win_bit w4⟩, ?_⟩, ?_⟩
    · exact Nat.xor_lt_two_pow (n := 3) (by omega) (by omega)
    · exact testBit_reads hc hm (by rw [tb1, a]; exact t2) (by rw [tb1, a]; exact t3)
    · exact testBit_reads hc hm (by rw [tb2, b]; exact u2) (by rw [tb2, b]; exact u3)
  obtain ⟨⟨x, j⟩, hxj, hx⟩ := List.mem_map.mp hin
  simp only at hx
  subst hx
  have hed := List.all_eq_true.mp hall _ hxj
  have x1 : (jc e e' + 64 * jm e e') % 64 = jc e e' := by omega
  have x2 : (jc e e' + 64 * jm e e') / 64 = jm e e' := by omega
  unfold edgeOK at hed
  rw [Bool.and_eq_true, isAt_iff, decide_eq_true_eq] at hed
  dsimp only at hed
  rw [x1, x2, tb1, tb2, a, b, t1, u1, Nat.add_sub_cancel, Nat.add_sub_cancel] at hed
  refine ⟨stored_of_at hed.1, ?_⟩
  rw [pot_at hv hed.1, pot_at hv (i := i) ⟨hi, Or.inl ⟨a, b⟩⟩, pay_num hD]
  show (N.payN _ _ : ℝ) / N.D - _ + _ + (N.phi k e : ℝ) / N.D + (N.phi q e' : ℝ) / N.D ≤ _
  have := div_le_of hD hed.2
  unfold payAtN at this
  push_cast at this
  rw [add_div, add_div, add_div, sub_div] at this
  exact this

/-! ### The start -/

/-- The first three columns `c0, c1, c2` with the marks `m0, m1` of the first two lead to the vertex `j`. -/
def firstOK (N : MNum) (c0 c1 c2 m0 m1 j : ℕ) : Bool :=
  N.isAt j (N.tab (N.tab (N.tab 0 (topL c0 0) - 1) (topL c1 m0) - 1) (topL c2 m1) - 1)
    (N.tab (N.tab (N.tab 0 (botL c0 0) - 1) (botL c1 m0) - 1) (botL c2 m1) - 1)

theorem top_bot_first : ∀ e e' : Fin 64, fits (noMarks e) (noMarks (udL e')) = true →
    topL (jc e e') 0 = noMarks e ∧ botL (jc e e') 0 = noMarks e' := by decide +kernel

include hst in
theorem start_rows (hfirst : ∀ c0 < 64, ∀ c1 < 64, ∀ c2 < 64, (N.wm c0 c1).testBit c2 = true → ∀ m0 < 8, ∀ m1 < 8, ∃ j, N.firstOK c0 c1 c2 m0 m1 j = true)
    (e e' : Three) (k1 k2 k3 q1 q2 q3 : Fin N.K) (he : startsOK N.Win e e' = true)
    (a1 : (N.table hK).step (N.table hK).s0 (noMarks e.1) = some k1) (a2 : (N.table hK).step k1 e.2.1 = some k2)
    (a3 : (N.table hK).step k2 e.2.2 = some k3) (b1 : (N.table hK).step (N.table hK).s0 (noMarks (udL e'.1)) = some q1)
    (b2 : (N.table hK).step q1 (udL e'.2.1) = some q2) (b3 : (N.table hK).step q2 (udL e'.2.2) = some q3) :
    N.Stored k3 q3 ∨ N.Stored q3 k3 := by
  obtain ⟨l0, l1, l2⟩ := e
  obtain ⟨r0, r1, r2⟩ := e'
  unfold startsOK at he
  simp only [Bool.and_eq_true] at he a1 a2 a3 b1 b2 b3
  obtain ⟨⟨⟨f0, f1⟩, f2⟩, w⟩ := he
  have u : ∀ r : Fin 64, udL (udL r) = r := udL_udL
  have t0 := top_bot_first l0 (udL r0) (by rw [u]; exact f0)
  have t1 := top_bot l1 (udL r1) (by rw [u]; exact f1)
  have t2 := top_bot l2 (udL r2) (by rw [u]; exact f2)
  have c : ∀ x r : Fin 64, joinC x r = jc x (udL r) := by
    intro x r
    have := jc_eq x (udL r)
    rw [this]
    show joinC x r = joinC x (udL (udL r))
    rw [u]
  have w' : N.Win (jc l0 (udL r0), jc l1 (udL r1), jc l2 (udL r2)) = true := by
    have := w; unfold seen1 at this; rwa [c, c, c] at this
  have lt : ∀ x r : Fin 64, jc x r < 64 := fun x r => by rw [jc_eq]; exact joinC_lt _ _
  have ltm : ∀ x r : Fin 64, jm x r < 8 := fun x r => by rw [jm_eq]; exact joinM_lt _ _
  obtain ⟨j, hj⟩ := hfirst _ (lt l0 (udL r0)) _ (lt l1 (udL r1)) _ (lt l2 (udL r2)) (win_bit w') _ (ltm l1 (udL r1)) _ (ltm l2 (udL r2))
  unfold firstOK at hj
  rw [t0.1, t0.2, t1.1, t1.2, t2.1, t2.2, isAt_iff] at hj
  have x1 := (step_some hK hst a1).1; have x2 := (step_some hK hst a2).1; have x3 := (step_some hK hst a3).1
  have y1 := (step_some hK hst b1).1; have y2 := (step_some hK hst b2).1; have y3 := (step_some hK hst b3).1
  have z : (((N.table hK).s0 : Fin N.K) : ℕ) = 0 := rfl
  rw [z] at x1 y1
  rw [x1, y1, Nat.add_sub_cancel, Nat.add_sub_cancel, x2, y2, Nat.add_sub_cancel, Nat.add_sub_cancel, x3, y3, Nat.add_sub_cancel, Nat.add_sub_cancel] at hj
  exact stored_of_at hj

theorem quiet_none {κ : ℕ} (h2 : κ ≠ 2) (h3 : κ ≠ 3) (g g' : ℕ) : quiet κ g g' = 0 := by
  unfold quiet
  rw [ite_eq_right h2, ite_eq_right (by omega)]

/-- **Density of every oscillator from a numbered marked certificate.**  All hypotheses are finite tests of the data: the start, every state,
every vertex, the first three columns, and the block terms.  The bound holds for every oscillator whose windows, in all generations and all
eight images, lie in the certificate's set. -/
theorem density_of_numbered (N : MNum) (hK : 0 < N.K) (hD : 0 < N.D) (hS : N.startOK = true) (hst : ∀ k < N.K, N.stateOK k = true)
    (hv : ∀ i < N.nv, N.vertexOK i = true)
    (hfirst : ∀ c0 < 64, ∀ c1 < 64, ∀ c2 < 64, (N.wm c0 c1).testBit c2 = true → ∀ m0 < 8, ∀ m1 < 8, ∃ j, N.firstOK c0 c1 c2 m0 m1 j = true)
    (hW : ∀ w, N.Win w = true → N.Win (udW w) = true)
    (hf : ∀ w w', N.Win w = true → N.Win w' = true → Follows w w' → ∑ s : Bool × Bool × Bool, N.blk (mv3 s w) (mv3 s w') = 0)
    (hff : ∀ w w', N.Win w = true → N.Win w' = true → Follows w w' → N.blk (udW w) (udW w') = N.blk w w')
    (hΘ : ∀ w, N.Win w = true → N.tie (udW w) = N.tie w)
    (p : ℕ) (hp : 0 < p) (x : Config) (hx : life^[p] x = x) (hwin : ∀ t s u, N.Win (W3 (life^[t] x ∘ lmap s) u) = true) :
    ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, ∀ v : ℤ × ℤ, phaseAvgDensity x p v n ≤ 1 / 2 + (N.eta : ℝ) / N.D / 2 + ε := by
  unfold startOK at hS
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at hS
  obtain ⟨⟨⟨_, hk0⟩, hu0⟩, hS⟩ := hS
  -- the first two letters lead to states of kind 0
  have small : ∀ (e : Fin 64) (k : Fin N.K), (N.table hK).step (N.table hK).s0 e = some k → (e : ℕ) < 16 ∧ N.tab 0 e = k + 1 := by
    intro e k h
    obtain ⟨h1, h2, _⟩ := step_some hK hst h
    refine ⟨?_, h1⟩
    by_contra hc
    apply h2
    show allow (N.kind 0) e = 0
    rw [hk0]
    exact ite_eq_right hc
  have k1 : ∀ (e : Fin 64) (k : Fin N.K), (N.table hK).step (N.table hK).s0 e = some k → N.kind k = 0 := by
    intro e k h
    obtain ⟨h1, h2⟩ := small e k h
    have := (hS e h1).1
    rwa [h2, Nat.add_sub_cancel] at this
  have k2 : ∀ (e e' : Fin 64) (k k' : Fin N.K), (N.table hK).step (N.table hK).s0 e = some k → (N.table hK).step k e' = some k' → N.kind k' = 0 := by
    intro e e' k k' h h'
    obtain ⟨h1, h2⟩ := small e k h
    have := (hS e h1).2 e' e'.isLt
    rwa [h2, Nat.add_sub_cancel, (step_some hK hst h').1, Nat.add_sub_cancel] at this
  refine density_of_folded_certificate (N.table hK) N.Win (good hK hst hk0) (remembers hK hst) (udF hK) (udF_udF hK hst) ?_
    (step_ud hK hst) (rule_ud hK hst) (phi_ud hK hst) (psi_ud hK hst) (last_ud hK hst) hW N.blkR N.tieR ((N.eta : ℝ) / N.D)
    (fun w w' h1 h2 h3 => ?_) (fun w w' h1 h2 h3 => ?_) (fun w h1 => ?_) N.Stored N.pot (pot_symm hv) ?_ ?_ ?_
    (start_rows hK hst hfirst) (silent_top hK hst hv hD) (silent_bot hK hst hv hD) (read_rows hK hst hv hD) p hp x hx hwin
  · apply Fin.ext
    rw [udF_val hK hst]
    exact hu0
  · unfold blkR
    rw [← Finset.sum_div]
    have := hf w w' h1 h2 h3
    have h : (∑ s : Bool × Bool × Bool, (N.blk (mv3 s w) (mv3 s w') : ℝ)) = 0 := by exact_mod_cast this
    rw [h, zero_div]
  · unfold blkR; rw [hff w w' h1 h2 h3]
  · unfold tieR; rw [hΘ w h1]
  · intro g g'
    refine rule_none hK _ g g' (quiet_none ?_ ?_ _ _)
    · show N.kind 0 ≠ 2; omega
    · show N.kind 0 ≠ 3; omega
  · intro e k h g g'
    have := k1 e k h
    exact rule_none hK _ g g' (quiet_none (by omega) (by omega) _ _)
  · intro e e' k k' h h' g g'
    have := k2 e e' k k' h h'
    exact rule_none hK _ g g' (quiet_none (by omega) (by omega) _ _)

end MNum

end StripRegular
