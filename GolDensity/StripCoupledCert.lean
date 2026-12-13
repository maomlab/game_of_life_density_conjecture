import GolDensity.StripCoupled

/-!
# Coupled strip certificates: window-valued excess and the numbered checker (ROADMAP B.10)

`CertW` is `StripRegular.Cert` with the excess a function of the whole window `(a, b, d)` (left,
middle, right column letters) instead of the middle letter; `word_boundW` is `word_bound` for it, by
the same induction.  `TabCert2C` is the numbered checker `TabCert2` with one more table, the coupling
term `cpl a b d` of every window (in units of `1/D`), which enters every edge that reads the window.
-/

open Finset

namespace StripRegular

variable {Λ Γ σ : Type*}

/-- A strip certificate whose excess is a function of the window. -/
structure CertW (Λ Γ σ : Type*) where
  top : Λ → Γ
  bot : Λ → Γ
  chi : Λ → Λ → Λ → ℝ
  valid : Λ → Λ → Λ → Prop
  step : σ → Γ → σ
  s0 : σ
  φ : σ → Γ → ℝ
  ψ : σ → ℝ
  η : ℝ
  C : ℝ
  R1 : Λ → σ → σ → Prop
  h1 : Λ → σ → σ → ℝ
  R2 : Bool → Λ → Λ → σ → σ → Prop
  h2 : Bool → Λ → Λ → σ → σ → ℝ
  alive : σ → Prop

/-- The edge inequalities (as `Edges`; the window edge reads the excess of its window). -/
structure EdgesW (c : CertW Λ Γ σ) : Prop where
  start : ∀ d0, c.alive (c.step c.s0 (c.top d0)) → c.alive (c.step c.s0 (c.bot d0)) →
    c.R1 d0 (c.step c.s0 (c.top d0)) (c.step c.s0 (c.bot d0)) ∧
    c.h1 d0 (c.step c.s0 (c.top d0)) (c.step c.s0 (c.bot d0)) ≤
      c.φ c.s0 (c.bot d0) - c.φ c.s0 (c.top d0)
  first : ∀ d0 d1 r k kk, c.R1 d0 k kk → c.valid d0 d1 r →
    c.alive (c.step k (c.top d1)) → c.alive (c.step kk (c.bot d1)) →
    c.R2 false d0 d1 (c.step k (c.top d1)) (c.step kk (c.bot d1)) ∧
    c.h2 false d0 d1 (c.step k (c.top d1)) (c.step kk (c.bot d1)) ≤
      c.h1 d0 k kk + c.φ kk (c.bot d1) - c.φ k (c.top d1)
  next : ∀ f a b d k kk, c.R2 f a b k kk → c.valid a b d →
    c.alive (c.step k (c.top d)) → c.alive (c.step kk (c.bot d)) →
    c.R2 true b d (c.step k (c.top d)) (c.step kk (c.bot d)) ∧
    c.h2 true b d (c.step k (c.top d)) (c.step kk (c.bot d)) ≤
      c.h2 f a b k kk + c.φ kk (c.bot d) - c.φ k (c.top d) + c.η - c.chi a b d
  term : ∀ a b k kk, c.R2 true a b k kk → -c.C ≤ c.h2 true a b k kk + c.ψ kk - c.ψ k

section abstractW

variable (c : CertW Λ Γ σ) (col : ℕ → Λ)

noncomputable def DW (n : ℕ) : ℝ :=
  ∑ j ∈ range n, (c.φ (run c.step c.s0 (c.bot ∘ col) j) (c.bot (col j)) -
    c.φ (run c.step c.s0 (c.top ∘ col) j) (c.top (col j)))

theorem DW_succ (n : ℕ) : DW c col (n + 1) = DW c col n +
    (c.φ (run c.step c.s0 (c.bot ∘ col) n) (c.bot (col n)) -
      c.φ (run c.step c.s0 (c.top ∘ col) n) (c.top (col n))) := by
  unfold DW; rw [sum_range_succ]

theorem invariantW (hc : EdgesW c) (w : ℕ)
    (hv : ∀ j, 1 ≤ j → j ≤ w + 1 → c.valid (col (j - 1)) (col j) (col (j + 1)))
    (hal : ∀ n, n ≤ w + 3 → c.alive (run c.step c.s0 (c.top ∘ col) n) ∧
      c.alive (run c.step c.s0 (c.bot ∘ col) n)) :
    ∀ m, m ≤ w → ∃ f, c.R2 f (col m) (col (m + 1)) (run c.step c.s0 (c.top ∘ col) (m + 2))
        (run c.step c.s0 (c.bot ∘ col) (m + 2)) ∧
      c.h2 f (col m) (col (m + 1)) (run c.step c.s0 (c.top ∘ col) (m + 2))
          (run c.step c.s0 (c.bot ∘ col) (m + 2)) ≤
        DW c col (m + 2) + ∑ j ∈ Ico 1 (m + 1), (c.η - c.chi (col (j - 1)) (col j) (col (j + 1))) := by
  intro m
  induction m with
  | zero =>
    intro _
    obtain ⟨hR1, hh1⟩ := hc.start (col 0) (hal 1 (by omega)).1 (hal 1 (by omega)).2
    have hv1 := hv 1 le_rfl (by omega)
    simp only [Nat.sub_self, Nat.reduceAdd] at hv1
    obtain ⟨hR2, hh2⟩ := hc.first (col 0) (col 1) (col 2) _ _ hR1 hv1 (hal 2 (by omega)).1
      (hal 2 (by omega)).2
    refine ⟨false, ?_, ?_⟩
    · simpa [run] using hR2
    · have : DW c col 2 = (c.φ c.s0 (c.bot (col 0)) - c.φ c.s0 (c.top (col 0))) +
          (c.φ (c.step c.s0 (c.bot (col 0))) (c.bot (col 1)) -
            c.φ (c.step c.s0 (c.top (col 0))) (c.top (col 1))) := by
        simp [DW, sum_range_succ, run]; ring
      simp only [Ico_self, sum_empty, add_zero, zero_add, this]
      simp only [run, Function.comp]
      linarith
  | succ m ih =>
    intro hm
    obtain ⟨f, hR, hh⟩ := ih (by omega)
    have hvm := hv (m + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hvm
    obtain ⟨hR', hh'⟩ := hc.next f _ _ _ _ _ hR hvm (hal (m + 3) (by omega)).1 (hal (m + 3) (by omega)).2
    refine ⟨true, ?_, ?_⟩
    · simpa [run] using hR'
    · have e1 : run c.step c.s0 (c.top ∘ col) (m + 1 + 2) =
          c.step (run c.step c.s0 (c.top ∘ col) (m + 2)) (c.top (col (m + 2))) := rfl
      have e2 : run c.step c.s0 (c.bot ∘ col) (m + 1 + 2) =
          c.step (run c.step c.s0 (c.bot ∘ col) (m + 2)) (c.bot (col (m + 2))) := rfl
      rw [e1, e2, show m + 1 + 2 = (m + 2) + 1 by ring, DW_succ,
        sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
      simp only [Nat.add_sub_cancel]
      linarith

/-- **Soundness for every width** (window-valued excess). -/
theorem word_boundW (hc : EdgesW c) (w : ℕ)
    (hv : ∀ j, 1 ≤ j → j ≤ w + 1 → c.valid (col (j - 1)) (col j) (col (j + 1)))
    (hal : ∀ n, n ≤ w + 3 → c.alive (run c.step c.s0 (c.top ∘ col) n) ∧
      c.alive (run c.step c.s0 (c.bot ∘ col) n)) :
    ∑ j ∈ Ico 1 (w + 2), (c.chi (col (j - 1)) (col j) (col (j + 1)) - c.η) ≤
      pot c.step c.s0 c.φ c.ψ (c.bot ∘ col) (w + 3) -
        pot c.step c.s0 c.φ c.ψ (c.top ∘ col) (w + 3) + c.C := by
  obtain ⟨f, hR, hh⟩ := invariantW c col hc w hv hal w le_rfl
  have hvw := hv (w + 1) (by omega) le_rfl
  simp only [Nat.add_sub_cancel] at hvw
  obtain ⟨hR', hh'⟩ := hc.next f _ _ _ _ _ hR hvw (hal (w + 3) le_rfl).1 (hal (w + 3) le_rfl).2
  have ht := hc.term _ _ _ _ hR'
  have e1 : run c.step c.s0 (c.top ∘ col) (w + 3) =
      c.step (run c.step c.s0 (c.top ∘ col) (w + 2)) (c.top (col (w + 2))) := rfl
  have e2 : run c.step c.s0 (c.bot ∘ col) (w + 3) =
      c.step (run c.step c.s0 (c.bot ∘ col) (w + 2)) (c.bot (col (w + 2))) := rfl
  have hD : DW c col (w + 3) = pot c.step c.s0 c.φ c.ψ (c.bot ∘ col) (w + 3) -
      pot c.step c.s0 c.φ c.ψ (c.top ∘ col) (w + 3) -
      (c.ψ (run c.step c.s0 (c.bot ∘ col) (w + 3)) - c.ψ (run c.step c.s0 (c.top ∘ col) (w + 3))) := by
    unfold DW pot; rw [sum_sub_distrib]; simp only [Function.comp]; ring
  have h3 : ∑ j ∈ Ico 1 (w + 2), (c.η - c.chi (col (j - 1)) (col j) (col (j + 1))) =
      ∑ j ∈ Ico 1 (w + 1), (c.η - c.chi (col (j - 1)) (col j) (col (j + 1))) +
        (c.η - c.chi (col w) (col (w + 1)) (col (w + 2))) := by
    rw [sum_Ico_succ_top (by omega : 1 ≤ w + 1)]
    simp only [Nat.add_sub_cancel]
  have h4 : ∑ j ∈ Ico 1 (w + 2), (c.chi (col (j - 1)) (col j) (col (j + 1)) - c.η) =
      -∑ j ∈ Ico 1 (w + 2), (c.η - c.chi (col (j - 1)) (col j) (col (j + 1))) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring
  have hD2 : DW c col (w + 3) = DW c col (w + 2) +
      (c.φ (run c.step c.s0 (c.bot ∘ col) (w + 2)) (c.bot (col (w + 2))) -
        c.φ (run c.step c.s0 (c.top ∘ col) (w + 2)) (c.top (col (w + 2)))) := DW_succ c col (w + 2)
  simp only [show w + 1 + 1 = w + 2 from rfl] at hh' ht
  rw [← e1, ← e2] at hh' ht
  rw [h4]
  linarith

end abstractW

/-! ### The numbered checker with a coupling table -/

/-- A numbered certificate (`TabCert2`) with the coupling term `cpl a b d` of every window, in units
of `1/D`. -/
structure TabCert2C extends TabCert2 where
  cpl : ℕ → ℕ → ℕ → ℤ

namespace TabCert2C

variable (T : TabCert2C)

/-- The test at vertex `i`: as `TabCert2.vertOK`, the window edge `(a, b, d)` carrying `cpl a b d`. -/
def vertOK (i : ℕ) : Bool :=
  (decide (T.nv ≤ i + 1) || decide (T.key i < T.key (i + 1))) &&
  ((T.succ i).map Prod.fst == T.conts (T.ka i) (T.kb i) (T.kk1 i) (T.kk2 i)) &&
  (T.succ i).all (fun dj => T.stepOK (T.kb i) (T.kk1 i) (T.kk2 i) (T.hv i) true
      (T.eta - (T.D : ℤ) * TabCert.chiN (T.kb i) - T.cpl (T.ka i) (T.kb i) dj.1) dj) &&
  (!T.kf i || decide (-T.C ≤ T.hv i + T.psi (T.kk2 i) - T.psi (T.kk1 i)))

open Classical in
/-- The real-valued certificate. -/
noncomputable def cert : CertW (Fin 64) (Fin 16) (Option ℕ) where
  top := top64
  bot := bot64
  chi := fun a b d => (chi64 b : ℝ) + (T.cpl a b d : ℝ) / T.D
  valid := fun a b d => T.valid a b d = true
  step := fun s g => s.bind fun k => T.step k g
  s0 := some 0
  φ := fun s g => match s with | some k => (T.phi k g : ℝ) / T.D | none => 0
  ψ := fun s => match s with | some k => (T.psi k : ℝ) / T.D | none => 0
  η := (T.eta : ℝ) / T.D
  C := (T.C : ℝ) / T.D
  R1 := fun d0 s ss => ∃ k kk, s = some k ∧ ss = some kk ∧ ((d0 : ℕ), k, kk) ∈ T.R1
  h1 := fun d0 s ss => match s, ss with | some k, some kk => (T.h1 d0 k kk : ℝ) / T.D | _, _ => 0
  R2 := fun f a b s ss => ∃ k kk i, s = some k ∧ ss = some kk ∧ T.Matches i f a b k kk
  h2 := fun f a b s ss => match s, ss with
    | some k, some kk => if h : ∃ i, T.Matches i f a b k kk then (T.hv (Nat.find h) : ℝ) / T.D else 0
    | _, _ => 0
  alive := fun s => s.isSome

theorem keys_strict (hv : TabCert2.UpTo T.vertOK T.nv) :
    ∀ i j, i < j → j < T.nv → T.key i < T.key j := by
  have step : ∀ i, i + 1 < T.nv → T.key i < T.key (i + 1) := by
    intro i hi
    have h := hv i (by omega)
    simp only [vertOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h.1.1.1 with h' | h'
    · omega
    · exact h'
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
    · exact lt_trans (ih h (by omega)) (step j hj)
    · subst h; exact step i hj

theorem matches_unique (hv : TabCert2.UpTo T.vertOK T.nv) {i j : ℕ} {f : Bool} {a b k kk : ℕ}
    (hi : T.Matches i f a b k kk) (hj : T.Matches j f a b k kk) : i = j := by
  have key_eq : T.key i = T.key j := by rw [hi.2.1, hj.2.1]
  rcases lt_trichotomy i j with h | h | h
  · exact absurd key_eq (ne_of_lt (T.keys_strict hv i j h hj.1))
  · exact h
  · exact absurd key_eq.symm (ne_of_lt (T.keys_strict hv j i h hi.1))

open Classical in
theorem dite_eq (hv : TabCert2.UpTo T.vertOK T.nv) {i : ℕ} {f : Bool} {a b k kk : ℕ}
    (hi : T.Matches i f a b k kk) :
    (if h : ∃ i, T.Matches i f a b k kk then (T.hv (Nat.find h) : ℝ) / T.D else 0) = (T.hv i : ℝ) / T.D := by
  have hex : ∃ i, T.Matches i f a b k kk := ⟨i, hi⟩
  rw [dif_pos hex, T.matches_unique hv (Nat.find_spec hex) hi]

open Classical in
/-- **Soundness of the coupled numbered checker.** -/
theorem edges_of_vert (hD : 0 < T.D) (hs : T.checkStart = true) (hf : T.checkFirst = true)
    (hv : TabCert2.UpTo T.vertOK T.nv) : EdgesW T.cert := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d0 ha hb
    simp only [cert, Option.bind_some] at ha hb ⊢
    obtain ⟨k, hk'⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨kk, hkk⟩ := Option.isSome_iff_exists.mp hb
    have hs' := (List.all_eq_true.mp hs) d0 (List.mem_range.mpr d0.isLt)
    rw [TabCert.topN_eq, TabCert.botN_eq, hk', hkk] at hs'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs'
    rw [hk', hkk]
    refine ⟨⟨k, kk, rfl, rfl, hs'.1⟩, ?_⟩
    have := TabCert.div_le_div_D hD hs'.2
    push_cast at this ⊢
    rw [sub_div] at this
    exact this
  · intro d0 d1 r s ss hR hval ha hb
    obtain ⟨k, kk, rfl, rfl, hmem⟩ := hR
    simp only [cert, Option.bind_some] at ha hb hval ⊢
    obtain ⟨k2, hk2⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨kk2, hkk2⟩ := Option.isSome_iff_exists.mp hb
    obtain ⟨n, hn1, hn2⟩ := List.getElem_of_mem hmem
    have hf' := (List.all_eq_true.mp hf) n (List.mem_range.mpr hn1)
    rw [List.getElem?_eq_getElem hn1, hn2] at hf'
    simp only [Bool.and_eq_true, beq_iff_eq] at hf'
    obtain ⟨⟨_, hlist⟩, hall⟩ := hf'
    have hd1 : (d1 : ℕ) ∈ T.firsts d0 k kk :=
      T.mem_firsts d1.isLt hval (by rw [TabCert.topN_eq, hk2]; rfl) (by rw [TabCert.botN_eq, hkk2]; rfl)
    rw [← hlist] at hd1
    obtain ⟨⟨d1', j⟩, hdj, hd1'⟩ := List.mem_map.mp hd1
    simp only at hd1'
    subst hd1'
    have hok := (List.all_eq_true.mp hall) (d1, j) hdj
    obtain ⟨hm, hineq⟩ := T.stepOK_spec d0.isLt d1.isLt hok (by rw [TabCert.topN_eq]; exact hk2)
      (by rw [TabCert.botN_eq]; exact hkk2)
    rw [hk2, hkk2]
    refine ⟨⟨k2, kk2, j, rfl, rfl, hm⟩, ?_⟩
    dsimp only
    rw [T.dite_eq hv hm]
    have := TabCert.div_le_div_D hD hineq
    rw [TabCert.topN_eq, TabCert.botN_eq] at this
    push_cast at this ⊢
    rw [add_zero, sub_div, add_div] at this
    exact this
  · intro f a b d s ss hR hval ha hb
    obtain ⟨k, kk, i, rfl, rfl, hm⟩ := hR
    simp only [cert, Option.bind_some] at ha hb hval ⊢
    obtain ⟨k2, hk2⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨kk2, hkk2⟩ := Option.isSome_iff_exists.mp hb
    have hvi := hv i hm.1
    obtain ⟨hf', ha', hb', hk', hkk'⟩ := T.decode hm
    simp only [vertOK, Bool.and_eq_true, beq_iff_eq] at hvi
    obtain ⟨⟨⟨_, hlist⟩, hall⟩, _⟩ := hvi
    rw [ha', hb', hk', hkk'] at hlist
    rw [ha', hb', hk', hkk'] at hall
    have hd : (d : ℕ) ∈ T.conts a b k kk :=
      T.mem_conts hval (by rw [TabCert.topN_eq, hk2]; rfl) (by rw [TabCert.botN_eq, hkk2]; rfl)
    rw [← hlist] at hd
    obtain ⟨⟨d', j⟩, hdj, hd'⟩ := List.mem_map.mp hd
    simp only at hd'
    subst hd'
    have hok := (List.all_eq_true.mp hall) (d, j) hdj
    obtain ⟨hmj, hineq⟩ := T.stepOK_spec b.isLt d.isLt hok (by rw [TabCert.topN_eq]; exact hk2)
      (by rw [TabCert.botN_eq]; exact hkk2)
    rw [hk2, hkk2]
    refine ⟨⟨k2, kk2, j, rfl, rfl, hmj⟩, ?_⟩
    dsimp only
    rw [T.dite_eq hv hmj, T.dite_eq hv hm]
    have := TabCert.div_le_div_D hD hineq
    rw [TabCert.topN_eq, TabCert.botN_eq, TabCert.chiN_eq] at this
    push_cast at this ⊢
    have e : ((T.hv i : ℝ) + T.phi kk (bot64 d) - T.phi k (top64 d) +
        (T.eta - T.D * chi64 b - T.cpl a b d)) / T.D =
        (T.hv i : ℝ) / T.D + T.phi kk (bot64 d) / T.D - T.phi k (top64 d) / T.D + T.eta / T.D -
          (chi64 b + T.cpl a b d / T.D) := by
      have : (T.D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
      field_simp
      ring
    rw [e] at this
    exact this
  · intro a b s ss hR
    obtain ⟨k, kk, i, rfl, rfl, hm⟩ := hR
    have hvi := hv i hm.1
    obtain ⟨hf', _, _, hk', hkk'⟩ := T.decode hm
    simp only [vertOK, Bool.and_eq_true] at hvi
    have ht' := hvi.2
    rw [hf', hk', hkk'] at ht'
    simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at ht'
    show -((T.C : ℝ) / T.D) ≤ T.cert.h2 true a b (some k) (some kk) + (T.psi kk : ℝ) / T.D - (T.psi k : ℝ) / T.D
    show _ ≤ (if h : ∃ i, T.Matches i true a b k kk then (T.hv (Nat.find h) : ℝ) / T.D else 0) + _ - _
    rw [T.dite_eq hv hm]
    have := TabCert.div_le_div_D hD ht'
    push_cast at this ⊢
    rw [sub_div, add_div, neg_div] at this
    exact this

/-- The whole check in one computation (for small certificates). -/
def check : Bool := T.checkStart && T.checkFirst && (List.range T.nv).all T.vertOK

theorem edges_of_check (hD : 0 < T.D) (h : T.check = true) : EdgesW T.cert := by
  simp only [check, Bool.and_eq_true] at h
  exact T.edges_of_vert hD h.1.1 h.1.2 fun i hi => (List.all_eq_true.mp h.2) i (List.mem_range.mpr hi)

end TabCert2C

/-! ### The symmetries on windows -/

/-- Bit `(v + 1) + 3 t` of the column letter at column offset `u` of the window `(a, b, c)` moved by
`lmap s`: the window's bit at `lmap s (u, v)`. -/
def mvBit (s : Bool × Bool × Bool) (a b c : ℕ) (u v : ℤ) (t : ℕ) : ℕ :=
  wbit a b c (lmap s (u, v)).1 (lmap s (u, v)).2 t

/-- The column letter at column offset `u` of the moved window. -/
def mvL (s : Bool × Bool × Bool) (a b c : ℕ) (u : ℤ) : ℕ :=
  mvBit s a b c u (-1) 0 + 2 * mvBit s a b c u 0 0 + 4 * mvBit s a b c u 1 0 +
    8 * mvBit s a b c u (-1) 1 + 16 * mvBit s a b c u 0 1 + 32 * mvBit s a b c u 1 1

/-- The window `(a, b, c)` moved by `lmap s`: the window of `y ∘ lmap s` at `q` is the moved window of
`y` at `lmap s q` (`W3_lmap`). -/
def mv3 (s : Bool × Bool × Bool) (w : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (mvL s w.1 w.2.1 w.2.2 (-1), mvL s w.1 w.2.1 w.2.2 0, mvL s w.1 w.2.1 w.2.2 1)

theorem lmap_small (s : Bool × Bool × Bool) (u v : ℤ) (hu : -1 ≤ u ∧ u ≤ 1) (hv : -1 ≤ v ∧ v ≤ 1) :
    (-1 ≤ (lmap s (u, v)).1 ∧ (lmap s (u, v)).1 ≤ 1) ∧
      (-1 ≤ (lmap s (u, v)).2 ∧ (lmap s (u, v)).2 ≤ 1) := by
  obtain ⟨p, a, b⟩ := s
  cases p <;> cases a <;> cases b <;> simp [lmap] <;> omega

theorem phase_lmap (y : Config) (s : Bool × Bool × Bool) (t : ℕ) (p : ℤ × ℤ) :
    phase (y ∘ lmap s) t p = phase y t (lmap s p) := by
  unfold phase
  split_ifs
  · rfl
  · rw [life_lmap]; rfl

/-- One bit of a moved window. -/
theorem bit_lmap (y : Config) (s : Bool × Bool × Bool) (q : ℤ × ℤ) (u v : ℤ) (t : ℕ)
    (hu : -1 ≤ u ∧ u ≤ 1) (hv : -1 ≤ v ∧ v ≤ 1) (ht : t < 2) (p : ℤ × ℤ) (hp : p = (q.1 + u, q.2 + v)) :
    b2n (phase (y ∘ lmap s) t p) =
      mvBit s (colCode y ((lmap s q).1 - 1) (lmap s q).2) (colCode y (lmap s q).1 (lmap s q).2)
        (colCode y ((lmap s q).1 + 1) (lmap s q).2) u v t := by
  subst hp
  obtain ⟨h1, h2⟩ := lmap_small s u v hu hv
  unfold mvBit
  rw [wbit_colCode y _ _ _ _ t h1 h2 ht, phase_lmap]
  have e : lmap s (q.1 + u, q.2 + v) = lmap s q + lmap s (u, v) := lmap_add s q (u, v)
  rw [e]
  rfl

theorem colCode_lmap (y : Config) (s : Bool × Bool × Bool) (q : ℤ × ℤ) (u : ℤ) (hu : -1 ≤ u ∧ u ≤ 1)
    (j : ℤ) (hj : j = q.1 + u) :
    (colCode (y ∘ lmap s) j q.2 : ℕ) = mvL s (colCode y ((lmap s q).1 - 1) (lmap s q).2)
      (colCode y (lmap s q).1 (lmap s q).2) (colCode y ((lmap s q).1 + 1) (lmap s q).2) u := by
  subst hj
  have b1 := bit_lmap y s q u (-1) 0 hu (by norm_num) (by norm_num) (q.1 + u, q.2 - 1)
    (Prod.ext rfl (by simp; ring))
  have b2 := bit_lmap y s q u 0 0 hu (by norm_num) (by norm_num) (q.1 + u, q.2) (Prod.ext rfl (by simp))
  have b3 := bit_lmap y s q u 1 0 hu (by norm_num) (by norm_num) (q.1 + u, q.2 + 1) rfl
  have b4 := bit_lmap y s q u (-1) 1 hu (by norm_num) (by norm_num) (q.1 + u, q.2 - 1)
    (Prod.ext rfl (by simp; ring))
  have b5 := bit_lmap y s q u 0 1 hu (by norm_num) (by norm_num) (q.1 + u, q.2) (Prod.ext rfl (by simp))
  have b6 := bit_lmap y s q u 1 1 hu (by norm_num) (by norm_num) (q.1 + u, q.2 + 1) rfl
  simp only [phase, ↓reduceIte, one_ne_zero] at b1 b2 b3 b4 b5 b6
  unfold mvL
  rw [← b1, ← b2, ← b3, ← b4, ← b5, ← b6]
  rfl

/-- **The window of an image.** -/
theorem W3_lmap (y : Config) (s : Bool × Bool × Bool) (q : ℤ × ℤ) :
    W3 (y ∘ lmap s) q = mv3 s (W3 y (lmap s q)) := by
  have h1 := colCode_lmap y s q (-1) (by norm_num) (q.1 - 1) (by ring)
  have h2 := colCode_lmap y s q 0 (by norm_num) q.1 (by ring)
  have h3 := colCode_lmap y s q 1 (by norm_num) (q.1 + 1) rfl
  simp only [W3, mv3]
  rw [h1, h2, h3]

/-- The coupling term in terms of the window. -/
theorem cplAt_eq (G : Bool → ℕ × ℕ × ℕ → ℝ) (y : Config) (u : ℤ × ℤ) :
    cplAt G y u = (G true (mv3 sR (W3 y u)) - G true (W3 y u)) +
      (G false (mv3 sF (W3 y u)) - G false (W3 y u)) := by
  unfold cplAt
  rw [W3_lmap, W3_lmap, lmap_linv, lmap_linv]

/-- The eight signed permutations. -/
def allS : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
    (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

theorem mem_allS (s : Bool × Bool × Bool) : s ∈ allS := by
  obtain ⟨p, a, b⟩ := s
  cases p <;> cases a <;> cases b <;> decide

/-- The windows with first letter `a` stay in the lists under the eight symmetries. -/
def closedRow (vl : ℕ → ℕ → List ℕ) (a : ℕ) : Bool :=
  (List.range 64).all fun b => (vl a b).all fun d =>
    allS.all fun s => (vl (mv3 s (a, b, d)).1 (mv3 s (a, b, d)).2.1).contains (mv3 s (a, b, d)).2.2

/-- The window lists are closed under the eight symmetries. -/
def closedOK (vl : ℕ → ℕ → List ℕ) : Bool := (List.range 64).all (closedRow vl)

/-- A check over the 64 first letters, in eight blocks (separate kernel computations). -/
theorem all64_of_blocks (X : Bool) (f : ℕ → Bool) (hX : X = (List.range 64).all f)
    (h0 : (List.range' 0 8).all f = true) (h8 : (List.range' 8 8).all f = true)
    (h16 : (List.range' 16 8).all f = true) (h24 : (List.range' 24 8).all f = true)
    (h32 : (List.range' 32 8).all f = true) (h40 : (List.range' 40 8).all f = true)
    (h48 : (List.range' 48 8).all f = true) (h56 : (List.range' 56 8).all f = true) : X = true := by
  subst hX
  rw [List.all_eq_true]
  intro a ha
  have ha' := List.mem_range.mp ha
  have key : ∀ a0, (List.range' a0 8).all f = true → a0 ≤ a → a < a0 + 8 → f a = true :=
    fun a0 h h1 h2 => List.all_eq_true.mp h a (List.mem_range'_1.mpr ⟨h1, h2⟩)
  rcases Nat.lt_or_ge a 8 with h | h; · exact key 0 h0 (by omega) (by omega)
  rcases Nat.lt_or_ge a 16 with h' | h'; · exact key 8 h8 h (by omega)
  rcases Nat.lt_or_ge a 24 with h'' | h''; · exact key 16 h16 h' (by omega)
  rcases Nat.lt_or_ge a 32 with h3 | h3; · exact key 24 h24 h'' (by omega)
  rcases Nat.lt_or_ge a 40 with h4 | h4; · exact key 32 h32 h3 (by omega)
  rcases Nat.lt_or_ge a 48 with h5 | h5; · exact key 40 h40 h4 (by omega)
  rcases Nat.lt_or_ge a 56 with h6 | h6; · exact key 48 h48 h5 (by omega)
  exact key 56 h56 h6 (by omega)

theorem winOK_lmap {vl : ℕ → ℕ → List ℕ} (hcl : closedOK vl = true) {y : Config} (hy : WinOK vl y)
    (s : Bool × Bool × Bool) : WinOK vl (y ∘ lmap s) := by
  intro j i
  show (vl (W3 (y ∘ lmap s) (j, i)).1 (W3 (y ∘ lmap s) (j, i)).2.1).contains
    (W3 (y ∘ lmap s) (j, i)).2.2 = true
  rw [W3_lmap]
  set p := lmap s (j, i)
  have hv := hy p.1 p.2
  have hmem : (colCode y (p.1 + 1) p.2 : ℕ) ∈ vl (colCode y (p.1 - 1) p.2) (colCode y p.1 p.2) :=
    List.contains_iff_mem.mp hv
  have h := List.all_eq_true.mp hcl _ (List.mem_range.mpr (colCode y (p.1 - 1) p.2).isLt)
  have h' := List.all_eq_true.mp h _ (List.mem_range.mpr (colCode y p.1 p.2).isLt)
  have h'' := List.all_eq_true.mp h' _ hmem
  exact List.all_eq_true.mp h'' s (mem_allS s)

/-- The windows with first letter `a` stay in the lists under the two generators `τR`, `τF`. -/
def closedGenRow (vl : ℕ → ℕ → List ℕ) (a : ℕ) : Bool :=
  (List.range 64).all fun b => (vl a b).all fun d =>
    (vl (mv3 sR (a, b, d)).1 (mv3 sR (a, b, d)).2.1).contains (mv3 sR (a, b, d)).2.2 &&
    (vl (mv3 sF (a, b, d)).1 (mv3 sF (a, b, d)).2.1).contains (mv3 sF (a, b, d)).2.2

/-- The window lists are closed under `τR` and `τF` (hence under the group they generate). -/
def closedGen (vl : ℕ → ℕ → List ℕ) : Bool := (List.range 64).all (closedGenRow vl)

/-- A check over `List.range n` from checks of its entries (one kernel computation each). -/
theorem all_range_of_forall (f : ℕ → Bool) (n : ℕ) (h : ∀ a < n, f a = true) :
    (List.range n).all f = true :=
  List.all_eq_true.mpr fun a ha => h a (List.mem_range.mp ha)

theorem winOK_gen {vl : ℕ → ℕ → List ℕ} (hcl : closedGen vl = true) {y : Config} (hy : WinOK vl y)
    (t : Bool × Bool × Bool) (ht : t = sR ∨ t = sF) : WinOK vl (y ∘ lmap t) := by
  intro j i
  show (vl (W3 (y ∘ lmap t) (j, i)).1 (W3 (y ∘ lmap t) (j, i)).2.1).contains
    (W3 (y ∘ lmap t) (j, i)).2.2 = true
  rw [W3_lmap]
  set p := lmap t (j, i)
  have hv := hy p.1 p.2
  have hmem : (colCode y (p.1 + 1) p.2 : ℕ) ∈ vl (colCode y (p.1 - 1) p.2) (colCode y p.1 p.2) :=
    List.contains_iff_mem.mp hv
  have h := List.all_eq_true.mp hcl _ (List.mem_range.mpr (colCode y (p.1 - 1) p.2).isLt)
  have h' := List.all_eq_true.mp h _ (List.mem_range.mpr (colCode y p.1 p.2).isLt)
  have h'' := List.all_eq_true.mp h' _ hmem
  rw [Bool.and_eq_true] at h''
  rcases ht with rfl | rfl
  · exact h''.1
  · exact h''.2

/-- Closure under the generators gives closure under all eight signed permutations: they are
`τR^i` and `τR^i τF` (`mulR`, `mulF`). -/
theorem winOK_lmap_gen {vl : ℕ → ℕ → List ℕ} (hcl : closedGen vl = true) {y : Config}
    (hy : WinOK vl y) (s : Bool × Bool × Bool) : WinOK vl (y ∘ lmap s) := by
  have stepR : ∀ s, (∀ z, WinOK vl z → WinOK vl (z ∘ lmap s)) →
      ∀ z, WinOK vl z → WinOK vl (z ∘ lmap (mulR s)) := by
    intro s hs z hz
    have e : z ∘ lmap (mulR s) = (z ∘ lmap s) ∘ lmap sR := by
      funext u; simp only [Function.comp, lmap_mulR]
    rw [e]; exact winOK_gen hcl (hs z hz) sR (Or.inl rfl)
  have stepF : ∀ s, (∀ z, WinOK vl z → WinOK vl (z ∘ lmap s)) →
      ∀ z, WinOK vl z → WinOK vl (z ∘ lmap (mulF s)) := by
    intro s hs z hz
    have e : z ∘ lmap (mulF s) = (z ∘ lmap s) ∘ lmap sF := by
      funext u; simp only [Function.comp, lmap_mulF]
    rw [e]; exact winOK_gen hcl (hs z hz) sF (Or.inr rfl)
  have h0 : ∀ z, WinOK vl z → WinOK vl (z ∘ lmap (false, false, false)) := by
    intro z hz
    have e : z ∘ lmap (false, false, false) = z := by funext u; simp [lmap]
    rw [e]; exact hz
  have r1 := stepR _ h0
  have r2 := stepR _ r1
  have r3 := stepR _ r2
  have f0 := stepF _ h0
  have f1 := stepR _ f0
  have f2 := stepR _ f1
  have f3 := stepR _ f2
  obtain ⟨p, a, b⟩ := s
  cases p <;> cases a <;> cases b
  · exact h0 y hy
  · exact f2 y hy
  · exact f0 y hy
  · exact r2 y hy
  · exact f3 y hy
  · exact r1 y hy
  · exact r3 y hy
  · exact f1 y hy

/-! ### The coupling table -/

namespace TabCert2C

variable (T : TabCert2C)

/-- The coupling terms of the windows with first letter `a`. -/
def cplRow (G : Bool → ℕ × ℕ × ℕ → ℤ) (a : ℕ) : Bool :=
  (List.range 64).all fun b => (T.vlist a b).all fun d =>
    T.cpl a b d == (G true (mv3 sR (a, b, d)) - G true (a, b, d)) +
      (G false (mv3 sF (a, b, d)) - G false (a, b, d))

/-- Every window's coupling term is `G_R (R w) - G_R w + G_F (F w) - G_F w`. -/
def cplOK (G : Bool → ℕ × ℕ × ℕ → ℤ) : Bool := (List.range 64).all (T.cplRow G)

def cplMaxRow (cmax : ℤ) (a : ℕ) : Bool :=
  (List.range 64).all fun b => (T.vlist a b).all fun d => decide (T.cpl a b d ≤ cmax)

/-- The coupling terms are at most `cmax`. -/
def cplMaxOK (cmax : ℤ) : Bool := (List.range 64).all (T.cplMaxRow cmax)

theorem run_eq (g : ℕ → Fin 16) (n : ℕ) :
    run T.cert.step T.cert.s0 g n = orun T.step (fun m => (g m : ℕ)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (run T.cert.step T.cert.s0 g n).bind (fun k => T.step k (g n)) = _
    rw [ih]; rfl

/-- The coupling term of a window of a configuration, from the table. -/
theorem cplAt_of_window (G : Bool → ℕ × ℕ × ℕ → ℤ) (hcpl : T.cplOK G = true) (y : Config)
    (hy : WinOK T.vlist y) (u : ℤ × ℤ) :
    cplAt (fun b w => (G b w : ℝ) / T.D) y u =
      (T.cpl (colCode y (u.1 - 1) u.2) (colCode y u.1 u.2) (colCode y (u.1 + 1) u.2) : ℝ) / T.D := by
  rw [cplAt_eq]
  have hv := hy u.1 u.2
  have hmem := List.contains_iff_mem.mp hv
  have h := List.all_eq_true.mp hcpl _ (List.mem_range.mpr (colCode y (u.1 - 1) u.2).isLt)
  have h' := List.all_eq_true.mp h _ (List.mem_range.mpr (colCode y u.1 u.2).isLt)
  have h'' := List.all_eq_true.mp h' _ hmem
  rw [beq_iff_eq] at h''
  rw [h'']
  simp only [W3]
  push_cast
  ring

theorem cpl_le (cmax : ℤ) (hcm : T.cplMaxOK cmax = true) (y : Config) (hy : WinOK T.vlist y)
    (u : ℤ × ℤ) : T.cpl (colCode y (u.1 - 1) u.2) (colCode y u.1 u.2) (colCode y (u.1 + 1) u.2) ≤ cmax := by
  have hv := hy u.1 u.2
  have hmem := List.contains_iff_mem.mp hv
  have h := List.all_eq_true.mp hcm _ (List.mem_range.mpr (colCode y (u.1 - 1) u.2).isLt)
  have h' := List.all_eq_true.mp h _ (List.mem_range.mpr (colCode y u.1 u.2).isLt)
  exact of_decide_eq_true (List.all_eq_true.mp h' _ hmem)

end TabCert2C

/-! ### The density bound -/

namespace TabCert2C

variable (T : TabCert2C)

/-- The certificate's potential of the strip `{a, …, a + w}` of `y` at row pair `(i - 1, i)`. -/
noncomputable def potW (y : Config) (w : ℕ) (a i : ℤ) : ℝ :=
  pot T.cert.step T.cert.s0 T.cert.φ T.cert.ψ (fun n => pairCode y (a - 1 + n) i) (w + 3)

/-- **The coupled strip inequality** for a configuration whose windows lie in the window set. -/
theorem row_bound (hE : EdgesW T.cert) (hS : Sound T.vlist T.step) (G : Bool → ℕ × ℕ × ℕ → ℤ)
    (hcpl : T.cplOK G = true) (y : Config) (hy : WinOK T.vlist y) (w : ℕ) (a i : ℤ) :
    ∑ j ∈ Ico a (a + ((w + 1 : ℕ) : ℤ)),
        ((StripBound.excess y (j, i) : ℝ) + cplAt (fun b q => (G b q : ℝ) / T.D) y (j, i)) ≤
      T.potW y w a (i + 1) - T.potW y w a i + (T.cert.C + T.cert.η * (w + 1)) := by
  set col : ℕ → Fin 64 := fun n => colCode y (a - 1 + n) i with hcol
  have e1 : ∀ j : ℕ, 1 ≤ j → a - 1 + ((j - 1 : ℕ) : ℤ) = a - 1 + (j : ℤ) - 1 := by
    intro j hj; push_cast [Nat.cast_sub hj]; ring
  have e2 : ∀ j : ℕ, a - 1 + ((j + 1 : ℕ) : ℤ) = a - 1 + (j : ℤ) + 1 := by intro j; push_cast; ring
  have hv : ∀ j, 1 ≤ j → j ≤ w + 1 → T.cert.valid (col (j - 1)) (col j) (col (j + 1)) := by
    intro j hj _
    show T.valid _ _ _ = true
    simp only [hcol, e1 j hj, e2 j]
    exact hy (a - 1 + (j : ℤ)) i
  have hal : ∀ n, n ≤ w + 3 → T.cert.alive (run T.cert.step T.cert.s0 (T.cert.top ∘ col) n) ∧
      T.cert.alive (run T.cert.step T.cert.s0 (T.cert.bot ∘ col) n) := by
    intro n _
    have et : (T.cert.top ∘ col) = fun m : ℕ => pairCode y (a - 1 + (m : ℤ)) i := by
      funext m; simp [cert, hcol, top64_colCode]
    have eb : (T.cert.bot ∘ col) = fun m : ℕ => pairCode y (a - 1 + (m : ℤ)) (i + 1) := by
      funext m; simp [cert, hcol, bot64_colCode]
    rw [et, eb]
    show (run T.cert.step T.cert.s0 _ n).isSome ∧ (run T.cert.step T.cert.s0 _ n).isSome
    rw [T.run_eq, T.run_eq]
    exact ⟨hS y hy a i n, hS y hy a (i + 1) n⟩
  have hb := word_boundW T.cert col hE w hv hal
  have hchi : ∀ j ∈ Ico 1 (w + 2), T.cert.chi (col (j - 1)) (col j) (col (j + 1)) - T.cert.η =
      ((StripBound.excess y (a - 1 + (j : ℤ), i) : ℝ) +
        cplAt (fun b q => (G b q : ℝ) / T.D) y (a - 1 + (j : ℤ), i)) - T.cert.η := by
    intro j hj
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    rw [T.cplAt_of_window G hcpl y hy]
    simp only [cert, hcol, e1 j hj1, e2 j, chi64_colCode]
  rw [sum_congr rfl hchi, sum_sub_distrib,
    sum_reindex (fun j => (StripBound.excess y (j, i) : ℝ) + cplAt (fun b q => (G b q : ℝ) / T.D) y (j, i)) a w]
    at hb
  have hp1 : pot T.cert.step T.cert.s0 T.cert.φ T.cert.ψ (T.cert.bot ∘ col) (w + 3) = T.potW y w a (i + 1) := by
    unfold potW; congr 1; funext n; simp [cert, hcol, bot64_colCode]
  have hp2 : pot T.cert.step T.cert.s0 T.cert.φ T.cert.ψ (T.cert.top ∘ col) (w + 3) = T.potW y w a i := by
    unfold potW; congr 1; funext n; simp [cert, hcol, top64_colCode]
  rw [hp1, hp2] at hb
  simp only [sum_const, Nat.card_Ico, nsmul_eq_mul] at hb
  push_cast at hb ⊢
  have : ((w + 2 - 1 : ℕ) : ℝ) = (w : ℝ) + 1 := by push_cast [Nat.add_sub_cancel]; ring
  linarith [this]

/-- **The density bound of a coupled numbered certificate.**  If the window lists are closed under
the eight symmetries, the coupling table is `G_R ∘ R - G_R + G_F ∘ F - G_F` on every window and the
skeleton is sound, then every configuration with windows in the lists has phase-averaged density
eventually at most `1/2 + η/2 + ε` (`η = eta / D`, of either sign). -/
theorem density (hD : 0 < T.D) (hE : EdgesW T.cert) (hS : Sound T.vlist T.step)
    (G : Bool → ℕ × ℕ × ℕ → ℤ) (hcpl : T.cplOK G = true) (hcl : closedGen T.vlist = true)
    (cmax : ℤ) (hcm : T.cplMaxOK cmax = true) (B : ℝ) (hφ : ∀ k g, |(T.phi k g : ℝ)| ≤ B)
    (hψ : ∀ k, |(T.psi k : ℝ)| ≤ B) (x : Config) (hx : WinOK T.vlist x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 2 v n ≤ 1 / 2 + (T.eta : ℝ) / (2 * T.D) + ε := by
  intro ε hε
  have hD' : (0 : ℝ) < T.D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) ≤ T.D := by exact_mod_cast hD
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hφ 0 0)
  have hdiv : ∀ z : ℤ, |(z : ℝ)| ≤ B → |(z : ℝ) / T.D| ≤ B := by
    intro z hz
    rw [abs_div, abs_of_pos hD']
    calc |(z : ℝ)| / T.D ≤ |(z : ℝ)| := div_le_self (abs_nonneg _) hD1
      _ ≤ B := hz
  have hBφ : ∀ (s : Option ℕ) (a : Fin 16), |T.cert.φ s a| ≤ B := by
    intro s a
    cases s with
    | none => show |(0 : ℝ)| ≤ B; simpa using hB0
    | some k => exact hdiv _ (hφ k a)
  have hBψ : ∀ s : Option ℕ, |T.cert.ψ s| ≤ B := by
    intro s
    cases s with
    | none => show |(0 : ℝ)| ≤ B; simpa using hB0
    | some k => exact hdiv _ (hψ k)
  set Cr : ℝ := T.cert.C with hCr
  set ηr : ℝ := T.cert.η with hηr
  obtain ⟨w, hw⟩ := exists_nat_gt (|Cr| / ε)
  have hw1 : (0 : ℝ) < (w : ℝ) + 1 := by positivity
  set Gr : Bool → ℕ × ℕ × ℕ → ℝ := fun b q => (G b q : ℝ) / T.D with hGr
  set Bc : ℝ := 1 + (max cmax 0 : ℤ) / T.D with hBc
  have hBc0 : 0 ≤ Bc := by
    have : (0 : ℝ) ≤ ((max cmax 0 : ℤ) : ℝ) / T.D := div_nonneg (by exact_mod_cast le_max_right _ _) hD'.le
    linarith
  have hf : ∀ s u, (StripBound.excess (x ∘ lmap s) u : ℝ) + cplAt Gr (x ∘ lmap s) u ≤ Bc := by
    intro s u
    have hy := winOK_lmap_gen hcl hx s
    have h1 : (StripBound.excess (x ∘ lmap s) u : ℝ) ≤ 1 := by
      exact_mod_cast StripBound.excess_le_one _ _
    rw [T.cplAt_of_window G hcpl _ hy u]
    have h2 := T.cpl_le cmax hcm _ hy u
    have h3 : ((T.cpl (colCode (x ∘ lmap s) (u.1 - 1) u.2) (colCode (x ∘ lmap s) u.1 u.2)
        (colCode (x ∘ lmap s) (u.1 + 1) u.2) : ℤ) : ℝ) ≤ ((max cmax 0 : ℤ) : ℝ) := by
      exact_mod_cast h2.trans (le_max_left _ _)
    have h4 := div_le_div_of_nonneg_right h3 hD'.le
    linarith
  obtain ⟨N, hN⟩ := period2_density_of_coupled_strips x Gr (w + 1) (by omega) (Cr + ηr * (w + 1))
    ((w + 3 + 1) * B) Bc hBc0 hf (fun s => T.potW (x ∘ lmap s) w)
    (fun s a i => by
      have := abs_pot_le T.cert.step T.cert.s0 T.cert.φ T.cert.ψ
        (fun n => pairCode (x ∘ lmap s) (a - 1 + n) i) (w + 3) B hBφ hBψ
      unfold potW; push_cast at this ⊢; linarith)
    (fun s a i => T.row_bound hE hS G hcpl (x ∘ lmap s) (winOK_lmap_gen hcl hx s) w a i)
    (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn v => (hN n hn v).trans ?_⟩
  have hηe : ηr = (T.eta : ℝ) / T.D := rfl
  have hsplit : (Cr + ηr * ((w : ℝ) + 1)) / (2 * ((w + 1 : ℕ) : ℝ)) = Cr / (2 * ((w : ℝ) + 1)) + ηr / 2 := by
    push_cast; field_simp
  have hCsmall : Cr / (2 * ((w : ℝ) + 1)) ≤ ε / 2 := by
    have h1 : |Cr| < ε * ((w : ℝ) + 1) := by
      have := (div_lt_iff₀ hε).mp hw; nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith [le_abs_self Cr]
  have : (T.eta : ℝ) / (2 * T.D) = ηr / 2 := by rw [hηe]; field_simp
  push_cast at hsplit ⊢
  rw [hsplit, this]
  linarith

end TabCert2C

end StripRegular
