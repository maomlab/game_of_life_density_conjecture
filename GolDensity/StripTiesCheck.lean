import GolDensity.StripMarkedCheck
import GolDensity.StripTiesFold

/-!
# The vertex test of a numbered marked certificate with both ties on four columns (2026-12-30)

`density_of_numbered` for certificates whose rows also pay `ψ` (`Ties4.ps`) and the odd term (`Ties4.g`).  Only the test of a row changes (`edgeOK4`).
Order, silent steps and start are those of the certificate without the ties and a larger `eta` (`slack`), so their proofs are used as they are.
-/

open Finset

namespace StripRegular

/-- The two ties: `ps w z` with `w` a window of `(y, life y)` and `z` the cells of `y` in the column after it; `g` on four column letters. -/
structure Ties4 where
  ps : ℕ × ℕ × ℕ → ℕ → ℤ
  g : ℕ → ℕ → ℕ → ℕ → ℤ

theorem udC_udC : ∀ c < 64, udC (udC c) = c := by decide +kernel

/-- A window read backwards. -/
def mirW (w : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (w.2.2, w.2.1, w.1)

namespace MNum

variable (N : MNum) (T4 : Ties4)

/-- What the ties pay, times `D`, when the column letter `d` is read. -/
def tie4 (_ : MNum) (T4 : Ties4) (w w' : ℕ × ℕ × ℕ) (d : ℕ) : ℤ := (T4.ps w (d % 8) - T4.ps w' (d / 8)) + T4.g w.1 w.2.1 w.2.2 d

/-- The same at the vertex `i` for the letter `x = c + 64 m`. -/
def tie4At (i x : ℕ) : ℤ :=
  N.tie4 T4 (N.colAt i 0, N.colAt i 1, N.colAt i 2)
    (upC (N.colAt i 0) (N.markAt i 1), upC (N.colAt i 1) (N.markAt i 2), upC (N.colAt i 2) (x / 64)) (x % 64)

/-- The letter `x = c + 64 m` leads to the vertex `j`: `edgeOK` with the ties. -/
def edgeOK4 (i : ℕ) (e : ℕ × ℕ) : Bool :=
  N.isAt e.2 (N.tab (N.vt i) (topL (e.1 % 64) (e.1 / 64)) - 1) (N.tab (N.vb i) (botL (e.1 % 64) (e.1 / 64)) - 1) &&
    decide (N.payAtN i (e.1 / 64) + N.tie4At T4 i e.1 - N.eta + N.hv e.2 + N.phi (N.vt i) (topL (e.1 % 64) (e.1 / 64)) +
      N.phi (N.vb i) (botL (e.1 % 64) (e.1 / 64)) ≤ N.hv i)

def readOK4 (i : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.land (N.allowed (N.colAt i 0) (N.colAt i 1) (N.colAt i 2) (N.markAt i 1) (N.markAt i 2)) (reads topL (N.kind (N.vt i))))
    (reads botL (N.kind (N.vb i)))) (lmask ((N.succ i).map Prod.fst)) && (N.succ i).all (N.edgeOK4 T4 i)

/-- The test of the vertex `i`. -/
def vertexOK4 (i : ℕ) : Bool := N.orderOK i && N.silOK i && N.readOK4 T4 i

/-! ### The certificate without the ties and a larger `eta` -/

def slack (L : ℤ) : MNum := { N with eta := N.eta + L }

variable {N T4}

theorem slack_ok (hv : ∀ i < N.nv, N.vertexOK4 T4 i = true) : ∃ L : ℤ, ∀ i < N.nv, (N.slack L).vertexOK i = true := by
  obtain ⟨l, hl⟩ := ((range N.nv).biUnion fun i => ((N.succ i).map fun e => N.tie4At T4 i e.1).toFinset).finite_toSet.bddBelow
  refine ⟨-l, fun i hi => ?_⟩
  have h := hv i hi
  unfold vertexOK4 readOK4 at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have h1' : (N.slack (-l)).orderOK i = true := h1
  have h2' : (N.slack (-l)).silOK i = true := h2
  have h3' : Nat.beq (Nat.land (Nat.land ((N.slack (-l)).allowed ((N.slack (-l)).colAt i 0) ((N.slack (-l)).colAt i 1) ((N.slack (-l)).colAt i 2)
      ((N.slack (-l)).markAt i 1) ((N.slack (-l)).markAt i 2)) (reads topL ((N.slack (-l)).kind ((N.slack (-l)).vt i))))
      (reads botL ((N.slack (-l)).kind ((N.slack (-l)).vb i)))) (lmask (((N.slack (-l)).succ i).map Prod.fst)) = true := h3
  unfold vertexOK readOK
  rw [h1', h2', h3']
  simp only [Bool.true_and, List.all_eq_true]
  intro e he
  have h5 := h4 e he
  have hb : l ≤ N.tie4At T4 i e.1 := hl (by
    simp only [coe_biUnion, Set.mem_iUnion, mem_coe, List.mem_toFinset, List.mem_map, mem_range]
    exact ⟨i, hi, e, he, rfl⟩)
  unfold edgeOK4 at h5
  rw [Bool.and_eq_true, decide_eq_true_eq] at h5
  unfold edgeOK
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨h5.1, ?_⟩
  show N.payAtN i (e.1 / 64) - (N.eta + -l) + N.hv e.2 + N.phi (N.vt i) (topL (e.1 % 64) (e.1 / 64)) + N.phi (N.vb i) (botL (e.1 % 64) (e.1 / 64)) ≤ N.hv i
  linarith [h5.2]

/-! ### The ties as real functions -/

noncomputable def psiR (N : MNum) (T4 : Ties4) (z : (ℕ × ℕ × ℕ) × ℕ) : ℝ := (T4.ps z.1 z.2 : ℝ) / N.D

/-- Four column letters whose two windows are in the set, read forwards and backwards. -/
def In4 (N : MNum) (q : ℕ × ℕ × ℕ × ℕ) : Prop :=
  N.Win (q.1, q.2.1, q.2.2.1) = true ∧ N.Win (q.2.1, q.2.2.1, q.2.2.2) = true ∧ N.Win (q.2.2.2, q.2.2.1, q.2.1) = true ∧ N.Win (q.2.2.1, q.2.1, q.1) = true

open Classical in
/-- The odd term, `0` where a window is not in the set. -/
noncomputable def gR (N : MNum) (T4 : Ties4) (q : ℕ × ℕ × ℕ × ℕ) : ℝ := if N.In4 q then (T4.g q.1 q.2.1 q.2.2.1 q.2.2.2 : ℝ) / N.D else 0

theorem gR_odd (hg : ∀ a b c d, N.Win (a, b, c) = true → N.Win (b, c, d) = true → T4.g d c b a = -T4.g a b c d) (a b c d : ℕ) :
    N.gR T4 (d, c, b, a) = -N.gR T4 (a, b, c, d) := by
  have e : N.In4 (d, c, b, a) ↔ N.In4 (a, b, c, d) := ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h3, h4, h1, h2⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h3, h4, h1, h2⟩⟩
  unfold gR
  by_cases h : N.In4 (a, b, c, d)
  · rw [ite_eq_left h, ite_eq_left (e.mpr h)]
    show (T4.g d c b a : ℝ) / N.D = -((T4.g a b c d : ℝ) / N.D)
    rw [hg a b c d h.1 h.2.1]; push_cast; ring
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (e.mp h')), neg_zero]

theorem gR_flip (hW : ∀ w, N.Win w = true → N.Win (udW w) = true)
    (hgu : ∀ a b c d, N.Win (a, b, c) = true → N.Win (b, c, d) = true → T4.g (udC a) (udC b) (udC c) (udC d) = T4.g a b c d) (a b c d : ℕ)
    (h1 : N.Win (a, b, c) = true) (h2 : N.Win (b, c, d) = true) : N.gR T4 (udC a, udC b, udC c, udC d) = N.gR T4 (a, b, c, d) := by
  have lt : ∀ {u v w : ℕ}, N.Win (u, v, w) = true → u < 64 ∧ v < 64 ∧ w < 64 := by
    intro u v w h
    unfold Win at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
  have back : ∀ u v w, u < 64 → v < 64 → w < 64 → (N.Win (udC u, udC v, udC w) = true ↔ N.Win (u, v, w) = true) := by
    intro u v w hu hv hw
    refine ⟨fun h => ?_, fun h => hW (u, v, w) h⟩
    have := hW (udC u, udC v, udC w) h
    unfold udW at this
    dsimp only at this
    rwa [udC_udC u hu, udC_udC v hv, udC_udC w hw] at this
  obtain ⟨la, lb, lc⟩ := lt h1
  obtain ⟨_, _, ld⟩ := lt h2
  have e : N.In4 (udC a, udC b, udC c, udC d) ↔ N.In4 (a, b, c, d) := by
    unfold In4
    dsimp only
    rw [back a b c la lb lc, back b c d lb lc ld, back d c b ld lc lb, back c b a lc lb la]
  unfold gR
  by_cases h : N.In4 (a, b, c, d)
  · rw [ite_eq_left h, ite_eq_left (e.mpr h)]
    show (T4.g (udC a) (udC b) (udC c) (udC d) : ℝ) / N.D = (T4.g a b c d : ℝ) / N.D
    rw [hgu a b c d h1 h2]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (e.mp h'))]

theorem payAt4_num (hD : 0 < N.D) (hmir : ∀ w, N.Win w = true → N.Win (mirW w) = true) {w w' : ℕ × ℕ × ℕ} {d : ℕ}
    (h1 : N.Win w = true) (h2 : N.Win (w.2.1, w.2.2, d) = true) :
    payAt4 N.blkR N.tieR (N.psiR T4) (N.gR T4) w w' d = ((N.payN w w' + N.tie4 T4 w w' d : ℤ) : ℝ) / N.D := by
  have h : N.In4 (w.1, w.2.1, w.2.2, d) := ⟨h1, h2, hmir _ h2, hmir _ h1⟩
  unfold payAt4 gR psiR tie4
  rw [pay_num hD, ite_eq_left h]
  push_cast
  ring

variable (hK : 0 < N.K) (hst : ∀ k < N.K, N.stateOK k = true) (hv : ∀ i < N.nv, N.vertexOK4 T4 i = true)

include hst hv in
theorem read_rows4 (hD : 0 < N.D) (hmir : ∀ w, N.Win w = true → N.Win (mirW w) = true) (k q k' q' : Fin N.K) (e e' : Fin 64) (hR : N.Stored k q)
    (hsh : showsOK N.Win (N.lastT k) (udT (N.lastT q)) e (udL e') = true) (hk : (N.table hK).step k e = some k')
    (hq : (N.table hK).step q e' = some q') :
    (N.Stored k' q' ∨ N.Stored q' k') ∧
      payAt4 N.blkR N.tieR (N.psiR T4) (N.gR T4) (seen1 (N.lastT k) (udT (N.lastT q))) (seen2 (N.lastT k) (udT (N.lastT q)) e (udL e'))
        (joinC e (udL e')) - (N.eta : ℝ) / N.D +
        N.pot k' q' + (N.table hK).φ k e + (N.table hK).φ q e' ≤ N.pot k q := by
  obtain ⟨L, hL⟩ := slack_ok (T4 := T4) hv
  obtain ⟨i, hi, a, b⟩ := hR
  obtain ⟨t1, t2, t3⟩ := step_some hK hst hk
  obtain ⟨u1, u2, u3⟩ := step_some hK hst hq
  have hs := hv i hi
  unfold vertexOK4 readOK4 at hs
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
  rw [hjc] at w2 w4 ⊢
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
  unfold edgeOK4 at hed
  rw [Bool.and_eq_true, isAt_iff, decide_eq_true_eq] at hed
  dsimp only at hed
  rw [x1, x2, tb1, tb2, a, b, t1, u1, Nat.add_sub_cancel, Nat.add_sub_cancel] at hed
  refine ⟨stored_of_at hed.1, ?_⟩
  have p1 : N.pot k' q' = (N.hv j : ℝ) / N.D := pot_at (N := N.slack L) hL hed.1
  have p2 : N.pot k q = (N.hv i : ℝ) / N.D := pot_at (N := N.slack L) hL (i := i) ⟨hi, Or.inl ⟨a, b⟩⟩
  rw [p1, p2, payAt4_num hD hmir w1 w2]
  show ((N.payN _ _ + N.tie4 T4 _ _ _ : ℤ) : ℝ) / N.D - _ + _ + (N.phi k e : ℝ) / N.D + (N.phi q e' : ℝ) / N.D ≤ _
  have := div_le_of hD hed.2
  unfold payAtN tie4At at this
  rw [x1, x2] at this
  push_cast at this ⊢
  rw [add_div, add_div, add_div, sub_div] at this
  exact this

/-- **Density of every oscillator from a numbered marked certificate with both ties on four columns.**  As `density_of_numbered`; the ties do not change
when a window is turned upside down, and `g` changes its sign when four columns are read backwards. -/
theorem density_of_numbered_ties (N : MNum) (T4 : Ties4) (hK : 0 < N.K) (hD : 0 < N.D) (hS : N.startOK = true) (hst : ∀ k < N.K, N.stateOK k = true)
    (hv : ∀ i < N.nv, N.vertexOK4 T4 i = true)
    (hfirst : ∀ c0 < 64, ∀ c1 < 64, ∀ c2 < 64, (N.wm c0 c1).testBit c2 = true → ∀ m0 < 8, ∀ m1 < 8, ∃ j, N.firstOK c0 c1 c2 m0 m1 j = true)
    (hW : ∀ w, N.Win w = true → N.Win (udW w) = true)
    (hf : ∀ w w', N.Win w = true → N.Win w' = true → Follows w w' → ∑ s : Bool × Bool × Bool, N.blk (mv3 s w) (mv3 s w') = 0)
    (hff : ∀ w w', N.Win w = true → N.Win w' = true → Follows w w' → N.blk (udW w) (udW w') = N.blk w w')
    (hΘ : ∀ w, N.Win w = true → N.tie (udW w) = N.tie w)
    (hmir : ∀ w, N.Win w = true → N.Win (mirW w) = true)
    (hψu : ∀ w, N.Win w = true → ∀ z < 8, T4.ps (udW w) (udM z) = T4.ps w z)
    (hg : ∀ a b c d, N.Win (a, b, c) = true → N.Win (b, c, d) = true → T4.g d c b a = -T4.g a b c d)
    (hgu : ∀ a b c d, N.Win (a, b, c) = true → N.Win (b, c, d) = true → T4.g (udC a) (udC b) (udC c) (udC d) = T4.g a b c d)
    (p : ℕ) (hp : 0 < p) (x : Config) (hx : life^[p] x = x) (hwin : ∀ t s u, N.Win (W3 (life^[t] x ∘ lmap s) u) = true) :
    ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, ∀ v : ℤ × ℤ, phaseAvgDensity x p v n ≤ 1 / 2 + (N.eta : ℝ) / N.D / 2 + ε := by
  obtain ⟨L, hL⟩ := slack_ok (T4 := T4) hv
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
  refine density_of_folded_certificate_ties (N.table hK) N.Win (good hK hst hk0) (remembers hK hst) (udF hK) (udF_udF hK hst) ?_
    (step_ud hK hst) (rule_ud hK hst) (phi_ud hK hst) (psi_ud hK hst) (last_ud hK hst) hW N.blkR N.tieR ((N.eta : ℝ) / N.D)
    (fun w w' h1 h2 h3 => ?_) (fun w w' h1 h2 h3 => ?_) (fun w h1 => ?_) (N.psiR T4) (N.gR T4) (gR_odd hg) (fun w h1 z hz => ?_)
    (gR_flip hW hgu) N.Stored N.pot (pot_symm (N := N.slack L) hL) ?_ ?_ ?_
    (start_rows hK hst hfirst) (silent_top (N := N.slack L) hK hst hL hD) (silent_bot (N := N.slack L) hK hst hL hD) (read_rows4 hK hst hv hD hmir) p hp x hx hwin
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
  · show (T4.ps (udW w) (udM z) : ℝ) / N.D = (T4.ps w z : ℝ) / N.D
    rw [hψu w h1 z hz]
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

#print axioms StripRegular.MNum.density_of_numbered_ties
