import GolDensity.StripBlocks

/-!
# A certificate whose pairs of states may be stored more than once, in any order (2026-12-31, ROADMAP I.3)

`RowsOK` asks for the pairs of states in order, each once.  When the vertices are numbered block by block they are in no simple order.  It is enough that every vertex is
tested (`VertOK`): among the vertices with the same pair one with the smallest potential is taken, and these are put in order (`exists_sorted`).  A row of such a vertex holds,
and its target may be replaced by the smallest one with the same pair.
-/

open Finset

namespace StripRegular
namespace MNum

variable (N : MNum) (T4 : Ties4)

/-- The vertices `σ 0, …, σ (n - 1)` of a certificate. -/
def renum (σ : ℕ → ℕ) (n : ℕ) : MNum :=
  { N with nv := n, vt := fun k => N.vt (σ k), vb := fun k => N.vb (σ k), hv := fun k => N.hv (σ k), sil := fun k => N.sil (σ k), succ := fun k => N.succ (σ k) }

/-- What is asked of a vertex apart from the order. -/
def VertOK (i : ℕ) : Prop :=
  (N.vt i ≤ N.vb i ∧ N.vb i < N.K) ∧ (∃ s : ℕ → ℕ, (N.withRows (fun _ => s) N.succ).silOK i = true) ∧
    ∀ x < 512, (N.lettersAt i).testBit x = true → ∃ j, N.edgeOK4 T4 i (x, j) = true

variable {N T4}

theorem exists_sorted (h : ∀ i < N.nv, N.VertOK T4 i) :
    ∃ (σ : ℕ → ℕ) (n : ℕ), (N.renum σ n).RowsOK T4 ∧ ∀ i a b, N.isAt i a b = true → ∃ k, (N.renum σ n).isAt k a b = true := by
  classical
  let pr : ℕ → ℕ ×ₗ ℕ := fun i => toLex (N.vt i, N.vb i)
  let T : Finset (ℕ ×ₗ ℕ) := (range N.nv).image pr
  have rep : ∀ q ∈ T, ∃ i < N.nv, pr i = q ∧ ∀ j < N.nv, pr j = q → N.hv i ≤ N.hv j := by
    intro q hq
    obtain ⟨i, hi, e⟩ := mem_image.mp hq
    have hne : ((range N.nv).filter fun j => pr j = q).Nonempty := ⟨i, mem_filter.mpr ⟨hi, e⟩⟩
    obtain ⟨m, hm, hmin⟩ := exists_min_image _ N.hv hne
    rw [mem_filter, mem_range] at hm
    exact ⟨m, hm.1, hm.2, fun j hj ej => hmin j (mem_filter.mpr ⟨mem_range.mpr hj, ej⟩)⟩
  let e : Fin T.card ↪o ℕ ×ₗ ℕ := T.orderEmbOfFin rfl
  have he : ∀ k, e k ∈ T := fun k => T.orderEmbOfFin_mem rfl k
  let σ : ℕ → ℕ := fun k => if hk : k < T.card then (rep (e ⟨k, hk⟩) (he _)).choose else 0
  have hσ : ∀ k (hk : k < T.card), σ k < N.nv ∧ pr (σ k) = e ⟨k, hk⟩ ∧ ∀ j < N.nv, pr j = e ⟨k, hk⟩ → N.hv (σ k) ≤ N.hv j := by
    intro k hk
    have := (rep (e ⟨k, hk⟩) (he _)).choose_spec
    simp only [σ, dite_eq_left hk]
    exact this
  have hρ : ∀ i, ∃ k, i < N.nv → k < T.card ∧ N.vt (σ k) = N.vt i ∧ N.vb (σ k) = N.vb i ∧ N.hv (σ k) ≤ N.hv i := by
    intro i
    by_cases hi : i < N.nv
    · have hq : pr i ∈ T := mem_image_of_mem _ (mem_range.mpr hi)
      have : pr i ∈ Set.range e := by rw [T.range_orderEmbOfFin rfl]; exact hq
      obtain ⟨⟨k, hk⟩, ek⟩ := this
      obtain ⟨_, h2, h3⟩ := hσ k hk
      have h4 : pr (σ k) = pr i := h2.trans ek
      have h5 : (N.vt (σ k), N.vb (σ k)) = (N.vt i, N.vb i) := toLex.injective h4
      exact ⟨k, fun _ => ⟨hk, congrArg Prod.fst h5, congrArg Prod.snd h5, h3 i hi ek.symm⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose ρ hρ using hρ
  have hat : ∀ i a b, N.isAt i a b = true → (N.renum σ T.card).isAt (ρ i) a b = true ∧ N.hv (σ (ρ i)) ≤ N.hv i := by
    intro i a b hi
    rw [isAt_iff] at hi
    obtain ⟨h1, h2, h3, h4⟩ := hρ i hi.1
    refine ⟨isAt_iff.mpr ⟨h1, ?_⟩, h4⟩
    show (N.vt (σ (ρ i)) = a ∧ N.vb (σ (ρ i)) = b) ∨ (N.vt (σ (ρ i)) = b ∧ N.vb (σ (ρ i)) = a)
    rw [h2, h3]; exact hi.2
  refine ⟨σ, T.card, ⟨?_, ?_, ?_⟩, fun i a b hi => ⟨_, (hat i a b hi).1⟩⟩
  · -- the order
    intro k hk
    obtain ⟨h1, h2, _⟩ := hσ k hk
    obtain ⟨⟨o1, o2⟩, _⟩ := h _ h1
    unfold orderOK
    rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
    refine ⟨⟨o1, o2⟩, ?_⟩
    by_cases hk1 : k + 1 < T.card
    · obtain ⟨_, h3, _⟩ := hσ (k + 1) hk1
      have hlt : pr (σ k) < pr (σ (k + 1)) := by
        rw [h2, h3]; exact e.strictMono (show (⟨k, hk⟩ : Fin T.card) < ⟨k + 1, hk1⟩ from Nat.lt_succ_self k)
      rw [Bool.or_eq_true]; right
      rw [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, Nat.beq_eq]
      exact (Prod.Lex.lt_iff ..).mp hlt
    · rw [Bool.or_eq_true]; left
      exact Nat.ble_eq.mpr (by show T.card ≤ k + 1; omega)
  · -- the silent steps
    intro k hk
    obtain ⟨h1, _⟩ := hσ k hk
    obtain ⟨_, ⟨s, hs⟩, _⟩ := h _ h1
    refine ⟨fun n => ρ (s n), ?_⟩
    have tT : ∀ g j, N.silT (σ k) g j = true → (N.renum σ T.card).silT k g (ρ j) = true := by
      intro g j hj
      unfold silT at hj ⊢
      rw [Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
      obtain ⟨q1, q2⟩ := hat _ _ _ hj.1
      exact ⟨q1, le_trans (add_le_add_left q2 _) hj.2⟩
    have tB : ∀ g j, N.silB (σ k) g j = true → (N.renum σ T.card).silB k g (ρ j) = true := by
      intro g j hj
      unfold silB at hj ⊢
      rw [Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
      obtain ⟨q1, q2⟩ := hat _ _ _ hj.1
      exact ⟨q1, le_trans (add_le_add_left q2 _) hj.2⟩
    have hs' : ((if N.kind (N.vt (σ k)) = 2 then N.silT (σ k) 51 (s 0) && N.silT (σ k) 60 (s 1) else if N.kind (N.vt (σ k)) = 3 then N.silT (σ k) 48 (s 0) else true) &&
      (if N.kind (N.vb (σ k)) = 2 then N.silB (σ k) 51 (s 2) && N.silB (σ k) 60 (s 3) else if N.kind (N.vb (σ k)) = 3 then N.silB (σ k) 48 (s 2) else true)) = true := hs
    show ((if N.kind (N.vt (σ k)) = 2 then (N.renum σ T.card).silT k 51 (ρ (s 0)) && (N.renum σ T.card).silT k 60 (ρ (s 1))
        else if N.kind (N.vt (σ k)) = 3 then (N.renum σ T.card).silT k 48 (ρ (s 0)) else true) &&
      (if N.kind (N.vb (σ k)) = 2 then (N.renum σ T.card).silB k 51 (ρ (s 2)) && (N.renum σ T.card).silB k 60 (ρ (s 3))
        else if N.kind (N.vb (σ k)) = 3 then (N.renum σ T.card).silB k 48 (ρ (s 2)) else true)) = true
    rw [Bool.and_eq_true] at hs' ⊢
    refine ⟨?_, ?_⟩
    · have := hs'.1
      split_ifs at this ⊢
      · rw [Bool.and_eq_true] at this ⊢; exact ⟨tT _ _ this.1, tT _ _ this.2⟩
      · exact tT _ _ this
      · rfl
    · have := hs'.2
      split_ifs at this ⊢
      · rw [Bool.and_eq_true] at this ⊢; exact ⟨tB _ _ this.1, tB _ _ this.2⟩
      · exact tB _ _ this
      · rfl
  · -- the letters
    intro k hk x hx hbit
    obtain ⟨h1, _⟩ := hσ k hk
    obtain ⟨_, _, hr⟩ := h _ h1
    obtain ⟨j, hj⟩ := hr x hx hbit
    refine ⟨ρ j, ?_⟩
    unfold edgeOK4 at hj ⊢
    rw [Bool.and_eq_true, decide_eq_true_eq] at hj ⊢
    obtain ⟨q1, q2⟩ := hat _ _ _ hj.1
    refine ⟨q1, le_trans ?_ hj.2⟩
    exact add_le_add_left (add_le_add_left (add_le_add_right q2 _) _) _

end MNum

namespace MPack

variable {P : MPack} {X : TPack}

theorem next_ok (hx : ∀ a < 64, P.fNext a = true) : ∀ a < 64, ∀ b < 64, P.nx a b = MNum.spread (MNum.or8 (P.wm a b)) := by
  intro a ha b hb
  have := hx a ha
  unfold fNext at this
  rw [List.all_eq_true] at this
  exact Nat.beq_eq.mp (this b (List.mem_range.mpr hb))

/-- What the blocks give: a certificate in order, with tables of targets. -/
theorem sorted_of_blocks (hv : BUpTo P X P.nv) (hS : P.num.startOK = true) (hw : ∀ n < 4096, P.fPair n = true) (ht : ∀ n < 4096, P.fTie X n = true) :
    ∃ σ n sil succ, (∀ i < n, (((P.num.renum σ n).withRows sil succ)).vertexOK4 X.t4 i = true) ∧
      ∀ c0 < 64, ∀ c1 < 64, ∀ c2 < 64, (P.num.wm c0 c1).testBit c2 = true → ∀ m0 < 8, ∀ m1 < 8, ∃ j, ((P.num.renum σ n).withRows sil succ).firstOK c0 c1 c2 m0 m1 j = true := by
  obtain ⟨σ, n, hr, hat⟩ := MNum.exists_sorted (T4 := X.t4) (N := P.num) hv
  obtain ⟨sil, succ, ho⟩ := MNum.exists_tables hr
  obtain ⟨f1, _⟩ := window_facts hS hw ht
  refine ⟨σ, n, sil, succ, ho, fun c0 h0 c1 h1 c2 h2 hb m0 g0 m1 g1 => ?_⟩
  obtain ⟨j, hj⟩ := f1 c0 h0 c1 h1 c2 h2 hb m0 g0 m1 g1
  exact hat _ _ _ hj

/-- **Density of the oscillators all of whose windows lie in the set of the certificate**, from the tests of the blocks. -/
theorem density_of_blocks (P : MPack) (X : TPack) (hK : 0 < P.K) (hD : 0 < P.D) (hS : P.num.startOK = true) (hst : ∀ k < P.K, P.fSt k = true)
    (hv : BUpTo P X P.nv) (hw : ∀ n < 4096, P.fPair n = true) (ht : ∀ n < 4096, P.fTie X n = true)
    (p : ℕ) (hp : 0 < p) (x : Config) (hper : life^[p] x = x) (hwin : ∀ t u, P.num.Win (W3 (life^[t] x) u) = true) :
    ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, ∀ v : ℤ × ℤ, phaseAvgDensity x p v n ≤ 1 / 2 + (P.eta : ℝ) / P.D / 2 + ε := by
  obtain ⟨σ, n, sil, succ, hr, f1⟩ := sorted_of_blocks hv hS hw ht
  obtain ⟨_, f2, f3, f4, f5, f6, f7⟩ := window_facts hS hw ht
  have h := MNum.density_of_numbered_ties ((P.num.renum σ n).withRows sil succ) X.t4 hK hD hS (fun k hk => P.state_of_fast (hst k hk)) hr f1 f2
    (sums_zero hw) (flip_same hw) f3 f4 f5 f6 f7 p hp x hper ?_
  · rw [← eta_num P]
    exact h
  · intro t s u
    rw [W3_lmap]
    exact (im_spec (pair_spec hw (hwin t _)).1 s).1

/-- **Density of every oscillator, of any period**, from the tests of the blocks, over all windows. -/
theorem oscillator_density_of_blocks (P : MPack) (X : TPack) (hK : 0 < P.K) (hD : 0 < P.D) (hS : P.num.startOK = true) (hst : ∀ k < P.K, P.fSt k = true)
    (hv : BUpTo P X P.nv) (hw : ∀ n < 4096, P.fPair n = true) (ht : ∀ n < 4096, P.fTie X n = true)
    (hall : ∀ n < 4096, P.fFull n = true) (p : ℕ) (hp : 0 < p) (x : Config) (hper : life^[p] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n ≥ n0, ∀ v : ℤ × ℤ, phaseAvgDensity x p v n ≤ 1 / 2 + (P.eta : ℝ) / P.D / 2 + ε :=
  density_of_blocks P X hK hD hS hst hv hw ht p hp x hper fun t u => P.win_of_full hall (life^[t] x) u

/-- **Every configuration, periodic or not**, from the tests of the blocks, over all windows. -/
theorem longtime_of_blocks (P : MPack) (X : TPack) (hK : 0 < P.K) (hD : 0 < P.D) (hS : P.num.startOK = true) (hst : ∀ k < P.K, P.fSt k = true)
    (hv : BUpTo P X P.nv) (hw : ∀ n < 4096, P.fPair n = true) (ht : ∀ n < 4096, P.fTie X n = true)
    (hall : ∀ n < 4096, P.fFull n = true) : LongTimeLe (1 / 2 + (P.eta : ℝ) / P.D / 2) := by
  obtain ⟨σ, n, sil, succ, hr, f1⟩ := sorted_of_blocks hv hS hw ht
  obtain ⟨_, f2, f3, f4, f5, f6, f7⟩ := window_facts hS hw ht
  have h := MNum.longtime_of_numbered_ties ((P.num.renum σ n).withRows sil succ) X.t4 hK hD hS (fun k hk => P.state_of_fast (hst k hk)) hr f1 f2
    (sums_zero hw) (flip_same hw) f3 f4 f5 f6 f7 (P.win_of_full hall)
  rw [← eta_num P]
  exact h

end MPack
end StripRegular

#print axioms StripRegular.MPack.blk_ok
#print axioms StripRegular.MPack.oscillator_density_of_blocks
#print axioms StripRegular.MPack.longtime_of_blocks
