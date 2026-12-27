import GolDensity.StripCheck3C
import GolDensity.StripTimed

/-!
# Strip certificates for all periods: a coupling in time on wider blocks (2026-12-26)

`GolDensity/StripTimed.lean` couples the generations by `Ψ (block of y) - Ψ (block of life y)` on `3 × 3` blocks, which a window shows.
Any function of a `3 × (m + 1)` block telescopes in the same way.  A window shows only three of its columns, but an edge of the strip
graph knows the block if the states of the skeleton know the last `m` letters that they have read (`histOK`, checked once per state):
the top row pair gives two rows of every column, the bottom pair the third (`TIME_WIDTH=m+1` in `search/strip_fast_lp.py`).

* `EdgesX`, `word_boundX`: strip certificates whose excess also reads the two states before the last letter of the window.
* `TabCert2W`: a numbered certificate with the term `Θ`; `vertOKW`, `fastVertOKW` its vertex tests, `edges_of_fastW` their soundness.
* `hist_run`, `th_run`: after `m` columns the stored codes are those of the block, so the term of an edge is `timeW`.
* `TabCert2W.density_timedW`: the density bound for **every** oscillator.
-/

open Finset

namespace StripRegular

/-! ### The strip inequality with a term of the states -/

section abstractX

variable {Λ Γ σ : Type*}

/-- The edge inequalities with a further excess `τ k kk d`, read from the two states before the letter `d`. -/
structure EdgesX (c : CertW Λ Γ σ) (τ : σ → σ → Λ → ℝ) : Prop where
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
      c.h2 f a b k kk + c.φ kk (c.bot d) - c.φ k (c.top d) + c.η - c.chi a b d - τ k kk d
  term : ∀ a b k kk, c.R2 true a b k kk → -c.C ≤ c.h2 true a b k kk + c.ψ kk - c.ψ k

variable (c : CertW Λ Γ σ) (τ : σ → σ → Λ → ℝ) (col : ℕ → Λ)

theorem invariantX (hc : EdgesX c τ) (w : ℕ)
    (hv : ∀ j, 1 ≤ j → j ≤ w + 1 → c.valid (col (j - 1)) (col j) (col (j + 1)))
    (hal : ∀ n, n ≤ w + 3 → c.alive (run c.step c.s0 (c.top ∘ col) n) ∧
      c.alive (run c.step c.s0 (c.bot ∘ col) n)) :
    ∀ m, m ≤ w → ∃ f, c.R2 f (col m) (col (m + 1)) (run c.step c.s0 (c.top ∘ col) (m + 2))
        (run c.step c.s0 (c.bot ∘ col) (m + 2)) ∧
      c.h2 f (col m) (col (m + 1)) (run c.step c.s0 (c.top ∘ col) (m + 2))
          (run c.step c.s0 (c.bot ∘ col) (m + 2)) ≤
        DW c col (m + 2) + ∑ j ∈ Ico 1 (m + 1), (c.η - c.chi (col (j - 1)) (col j) (col (j + 1)) - τ (run c.step c.s0 (c.top ∘ col) (j + 1)) (run c.step c.s0 (c.bot ∘ col) (j + 1)) (col (j + 1))) := by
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

/-- **Soundness for every width** (excess of the window and of the two states before its last letter). -/
theorem word_boundX (hc : EdgesX c τ) (w : ℕ)
    (hv : ∀ j, 1 ≤ j → j ≤ w + 1 → c.valid (col (j - 1)) (col j) (col (j + 1)))
    (hal : ∀ n, n ≤ w + 3 → c.alive (run c.step c.s0 (c.top ∘ col) n) ∧
      c.alive (run c.step c.s0 (c.bot ∘ col) n)) :
    ∑ j ∈ Ico 1 (w + 2), (c.chi (col (j - 1)) (col j) (col (j + 1)) + τ (run c.step c.s0 (c.top ∘ col) (j + 1)) (run c.step c.s0 (c.bot ∘ col) (j + 1)) (col (j + 1)) - c.η) ≤
      pot c.step c.s0 c.φ c.ψ (c.bot ∘ col) (w + 3) -
        pot c.step c.s0 c.φ c.ψ (c.top ∘ col) (w + 3) + c.C := by
  obtain ⟨f, hR, hh⟩ := invariantX c τ col hc w hv hal w le_rfl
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
  have h3 : ∑ j ∈ Ico 1 (w + 2), (c.η - c.chi (col (j - 1)) (col j) (col (j + 1)) - τ (run c.step c.s0 (c.top ∘ col) (j + 1)) (run c.step c.s0 (c.bot ∘ col) (j + 1)) (col (j + 1))) =
      ∑ j ∈ Ico 1 (w + 1), (c.η - c.chi (col (j - 1)) (col j) (col (j + 1)) - τ (run c.step c.s0 (c.top ∘ col) (j + 1)) (run c.step c.s0 (c.bot ∘ col) (j + 1)) (col (j + 1))) +
        (c.η - c.chi (col w) (col (w + 1)) (col (w + 2)) - τ (run c.step c.s0 (c.top ∘ col) (w + 2)) (run c.step c.s0 (c.bot ∘ col) (w + 2)) (col (w + 2))) := by
    rw [sum_Ico_succ_top (by omega : 1 ≤ w + 1)]
    simp only [Nat.add_sub_cancel]
  have h4 : ∑ j ∈ Ico 1 (w + 2), (c.chi (col (j - 1)) (col j) (col (j + 1)) + τ (run c.step c.s0 (c.top ∘ col) (j + 1)) (run c.step c.s0 (c.bot ∘ col) (j + 1)) (col (j + 1)) - c.η) =
      -∑ j ∈ Ico 1 (w + 2), (c.η - c.chi (col (j - 1)) (col j) (col (j + 1)) - τ (run c.step c.s0 (c.top ∘ col) (j + 1)) (run c.step c.s0 (c.bot ∘ col) (j + 1)) (col (j + 1))) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring
  have hD2 : DW c col (w + 3) = DW c col (w + 2) +
      (c.φ (run c.step c.s0 (c.bot ∘ col) (w + 2)) (c.bot (col (w + 2))) -
        c.φ (run c.step c.s0 (c.top ∘ col) (w + 2)) (c.top (col (w + 2)))) := DW_succ c col (w + 2)
  simp only [show w + 1 + 1 = w + 2 from rfl] at hh' ht
  rw [← e1, ← e2] at hh' ht
  rw [h4]
  linarith

end abstractX

/-! ### The numbered certificate -/

/-- A numbered certificate with the coupling in time on `3 × (m + 1)` blocks.  `AX k`: the last `m` columns of `y` that the state `k` has
read as a top row pair, in base 8, the oldest first (rows `i - 1, i`: bits 0, 1); `BX k`: as a bottom row pair (row `i + 1`: bit 2);
`AY`, `BY`: of `life y`.  `Θ q c`: the term of the block with the columns `q` and then `c`, over `D`. -/
structure TabCert2W extends TabCert2C where
  m : ℕ
  AX : ℕ → ℕ
  AY : ℕ → ℕ
  BX : ℕ → ℕ
  BY : ℕ → ℕ
  Θ : ℕ → ℕ → ℤ

namespace TabCert2W

variable (T : TabCert2W)

/-- The term in time of an edge with the letter `d` from the states `k` (top) and `kk` (bottom). -/
def th (k kk d : ℕ) : ℤ := T.Θ (T.AX k + T.BX kk) (d % 8) - T.Θ (T.AY k + T.BY kk) (d / 8)

noncomputable def tau (s ss : Option ℕ) (d : Fin 64) : ℝ :=
  match s, ss with
  | some k, some kk => (T.th k kk d : ℝ) / T.D
  | _, _ => 0

/-- The test at vertex `i`: as `TabCert2C.vertOK` with the term `th`. -/
def vertOKW (i : ℕ) : Bool :=
  (decide (T.nv ≤ i + 1) || decide (T.key i < T.key (i + 1))) &&
  ((T.succ i).map Prod.fst == T.conts (T.ka i) (T.kb i) (T.kk1 i) (T.kk2 i)) &&
  (T.succ i).all (fun dj => T.stepOK (T.kb i) (T.kk1 i) (T.kk2 i) (T.hv i) true
      (T.eta - (T.D : ℤ) * TabCert.chiN (T.kb i) - T.cpl (T.ka i) (T.kb i) dj.1 - T.th (T.kk1 i) (T.kk2 i) dj.1) dj) &&
  (!T.kf i || decide (-T.C ≤ T.hv i + T.psi (T.kk2 i) - T.psi (T.kk1 i)))

theorem keys_strict (hv : TabCert2.UpTo T.vertOKW T.nv) :
    ∀ i j, i < j → j < T.nv → T.key i < T.key j := by
  have step : ∀ i, i + 1 < T.nv → T.key i < T.key (i + 1) := by
    intro i hi
    have h := hv i (by omega)
    simp only [vertOKW, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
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

theorem matches_unique (hv : TabCert2.UpTo T.vertOKW T.nv) {i j : ℕ} {f : Bool} {a b k kk : ℕ}
    (hi : T.Matches i f a b k kk) (hj : T.Matches j f a b k kk) : i = j := by
  have key_eq : T.key i = T.key j := by rw [hi.2.1, hj.2.1]
  rcases lt_trichotomy i j with h | h | h
  · exact absurd key_eq (ne_of_lt (T.keys_strict hv i j h hj.1))
  · exact h
  · exact absurd key_eq.symm (ne_of_lt (T.keys_strict hv j i h hi.1))

open Classical in
theorem dite_eq (hv : TabCert2.UpTo T.vertOKW T.nv) {i : ℕ} {f : Bool} {a b k kk : ℕ}
    (hi : T.Matches i f a b k kk) :
    (if h : ∃ i, T.Matches i f a b k kk then (T.hv (Nat.find h) : ℝ) / T.D else 0) = (T.hv i : ℝ) / T.D := by
  have hex : ∃ i, T.Matches i f a b k kk := ⟨i, hi⟩
  rw [dite_eq_left hex, T.matches_unique hv (Nat.find_spec hex) hi]

open Classical in
/-- **Soundness of the numbered checker with the wider term in time.** -/
theorem edges_of_vert (hD : 0 < T.D) (hs : T.checkStart = true) (hf : T.checkFirst = true)
    (hv : TabCert2.UpTo T.vertOKW T.nv) : EdgesX T.cert T.tau := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d0 ha hb
    simp only [TabCert2C.cert, Option.bind_some] at ha hb ⊢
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
    simp only [TabCert2C.cert, Option.bind_some] at ha hb hval ⊢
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
    simp only [TabCert2C.cert, Option.bind_some] at ha hb hval ⊢
    obtain ⟨k2, hk2⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨kk2, hkk2⟩ := Option.isSome_iff_exists.mp hb
    have hvi := hv i hm.1
    obtain ⟨hf', ha', hb', hk', hkk'⟩ := T.decode hm
    simp only [vertOKW, Bool.and_eq_true, beq_iff_eq] at hvi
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
        (T.eta - T.D * chi64 b - T.cpl a b d - T.th k kk d)) / T.D =
        (T.hv i : ℝ) / T.D + T.phi kk (bot64 d) / T.D - T.phi k (top64 d) / T.D + T.eta / T.D -
          (chi64 b + T.cpl a b d / T.D) - T.th k kk d / T.D := by
      have : (T.D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
      field_simp
      ring
    rw [e] at this
    exact this
  · intro a b s ss hR
    obtain ⟨k, kk, i, rfl, rfl, hm⟩ := hR
    have hvi := hv i hm.1
    obtain ⟨hf', _, _, hk', hkk'⟩ := T.decode hm
    simp only [vertOKW, Bool.and_eq_true] at hvi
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


/-! ### The fast form of the vertex test -/

/-- The constant of the window edge `(a, b, d)` at a vertex with the block codes `hx`, `hy`. -/
def xW (hx hy a b d : ℕ) : ℤ := T.xC a b d - (T.Θ hx (d % 8) - T.Θ hy (d / 8))

/-- `TabCert2C.fastVertOK2C` with the term in time; the two block codes are read once per vertex. -/
def fastVertOKW (vm : ℕ → ℕ → ℕ) (tm bm : ℕ → ℕ) (K : ℕ) (hN : ℕ → ℕ) (pN : ℕ → ℕ → ℕ)
    (i : ℕ) : Bool :=
  (decide (T.nv ≤ i + 1) || decide (T.key i < T.key (i + 1))) &&
  (Nat.blt (T.kk1 i) K && Nat.blt (T.kk2 i) K && incr ((T.succ i).map Prod.fst) &&
    Nat.beq (lmask ((T.succ i).map Prod.fst)) (Nat.land (Nat.land (vm (T.ka i) (T.kb i)) (tm (T.kk1 i)))
      (bm (T.kk2 i)))) &&
  (T.succ i).all (fun dj => T.toTabCert2.stepN hN pN (T.kb i) (T.kk1 i) (T.kk2 i) (hN i)
      (Int.toNat (-(T.xW (T.AX (T.kk1 i) + T.BX (T.kk2 i)) (T.AY (T.kk1 i) + T.BY (T.kk2 i)) (T.ka i) (T.kb i) dj.1)))
      (Int.toNat (T.xW (T.AX (T.kk1 i) + T.BX (T.kk2 i)) (T.AY (T.kk1 i) + T.BY (T.kk2 i)) (T.ka i) (T.kb i) dj.1)) dj) &&
  (!T.kf i || decide (-T.C ≤ T.hv i + T.psi (T.kk2 i) - T.psi (T.kk1 i)))

variable {T}

theorem vertOKW_of_fast {vm : ℕ → ℕ → ℕ} {tm bm : ℕ → ℕ} {K : ℕ} {hN : ℕ → ℕ} {pN : ℕ → ℕ → ℕ}
    {Bh Bp : ℤ} (hh : ∀ i, T.hv i = (hN i : ℤ) - Bh) (hp : ∀ k g, T.phi k g = (pN k g : ℤ) - Bp)
    (hvl : T.toTabCert2.vlistOK vm = true) (hst : TabCert2.UpTo (T.toTabCert2.stateOK tm bm) K) {i : ℕ}
    (h : T.fastVertOKW vm tm bm K hN pN i = true) : T.vertOKW i = true := by
  simp only [fastVertOKW, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨h1, ⟨⟨⟨hk, hkk⟩, hinc⟩, hm⟩⟩, h3⟩, h4⟩ := h
  have hl := TabCert2.conts_of_mask hvl (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
    (hst _ hk) (hst _ hkk) hinc hm
  simp only [vertOKW, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨h1, hl⟩, List.all_eq_true.mpr fun dj hdj => ?_⟩, h4⟩
  have hd : dj.1 < 64 := by
    have hm : dj.1 ∈ T.conts (T.ka i) (T.kb i) (T.kk1 i) (T.kk2 i) := hl ▸ List.mem_map_of_mem hdj
    exact (TabCert2.vlist_spec hvl (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))).2.1 _
      (List.mem_filter.mp hm).1
  exact TabCert2.stepOK_of_stepN hh hp hd ((List.all_eq_true.mp h3) dj hdj)

/-- **Soundness of the fast checker with the wider term in time.** -/
theorem edges_of_fastW {vm : ℕ → ℕ → ℕ} {tm bm : ℕ → ℕ} {K : ℕ} {hN : ℕ → ℕ} {pN : ℕ → ℕ → ℕ}
    {Bh Bp : ℤ} (hD : 0 < T.D) (hs : T.checkStart = true) (hf : T.checkFirst = true)
    (hh : ∀ i, T.hv i = (hN i : ℤ) - Bh) (hp : ∀ k g, T.phi k g = (pN k g : ℤ) - Bp)
    (hvl : T.toTabCert2.vlistOK vm = true) (hst : TabCert2.UpTo (T.toTabCert2.stateOK tm bm) K)
    (hv : TabCert2.UpTo (T.fastVertOKW vm tm bm K hN pN) T.nv) : EdgesX T.cert T.tau :=
  T.edges_of_vert hD hs hf fun i hi => vertOKW_of_fast hh hp hvl hst (hv i hi)

/-! ### What the states remember -/

/-- One letter pushes its column into the stored codes and drops the column `m` before it. -/
def histOK (T : TabCert2W) (K k : ℕ) : Bool :=
  (List.range 16).all fun g => match T.step k g with
    | none => true
    | some t => Nat.blt t K && Nat.beq (T.AX t) ((T.AX k * 8 + g % 4) % 8 ^ T.m) &&
        Nat.beq (T.AY t) ((T.AY k * 8 + g / 4) % 8 ^ T.m) &&
        Nat.beq (T.BX t) ((T.BX k * 8 + 4 * (g / 2 % 2)) % 8 ^ T.m) &&
        Nat.beq (T.BY t) ((T.BY k * 8 + 4 * (g / 8)) % 8 ^ T.m)

/-- The last `q` of the columns `f 0, …, f (n - 1)` in base 8, the oldest first. -/
def lastC (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | q + 1, n + 1 => lastC f q n * 8 + f n

theorem lastC_add (f g : ℕ → ℕ) (q n : ℕ) : lastC (fun i => f i + g i) q n = lastC f q n + lastC g q n := by
  induction q generalizing n with
  | zero => rfl
  | succ q ih =>
    cases n with
    | zero => rfl
    | succ n => simp only [lastC, ih]; ring

/-- A code that is pushed and cut to `m` columns holds the last `m` columns once `m` have been read. -/
theorem push_eq (f s : ℕ → ℕ) (hf : ∀ n, f n < 8) (m N : ℕ) (hs : ∀ n, n < N → s (n + 1) = (s n * 8 + f n) % 8 ^ m) :
    ∀ n, n ≤ N → 1 ≤ n → m ≤ n → s n = lastC f m n := by
  have key : ∀ q, q ≤ m → ∀ n, n ≤ N → q ≤ n → s n % 8 ^ q = lastC f q n := by
    intro q
    induction q with
    | zero => intro _ n _ _; simp [lastC, Nat.mod_one]
    | succ q ih =>
      intro hq n hn hqn
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have hi := ih (by omega) n (by omega) (by omega)
      rw [hs n (by omega), Nat.mod_mod_of_dvd _ (pow_dvd_pow 8 hq)]
      show _ = lastC f q n * 8 + f n
      rw [← hi]
      have h8 := hf n
      have hp : (8 : ℕ) ^ (q + 1) = 8 ^ q * 8 := pow_succ _ _
      have hpos : 0 < (8 : ℕ) ^ q := by positivity
      have hlt := Nat.mod_lt (s n) hpos
      have hdiv := Nat.div_add_mod (s n) (8 ^ q)
      have e : s n * 8 + f n = 8 ^ (q + 1) * (s n / 8 ^ q) + (s n % 8 ^ q * 8 + f n) := by
        rw [hp]; nlinarith
      rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [hp]; omega)]
  intro n hn h1 hm
  rw [← key m le_rfl n hn hm]
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [Nat.mod_eq_of_lt]
  rw [hs n (by omega)]
  exact Nat.mod_lt _ (by positivity)

/-- The `q` columns that end at the column `j`, in base 8, the oldest first. -/
def blkC (f : ℤ → ℕ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | q + 1, j => blkC f q (j - 1) * 8 + f j

theorem lastC_eq_blkC (f : ℤ → ℕ) (a : ℤ) (q n : ℕ) (h : q ≤ n) :
    lastC (fun i => f (a + (i : ℤ))) q n = blkC f q (a + (n : ℤ) - 1) := by
  induction q generalizing n with
  | zero => rfl
  | succ q ih =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [lastC, blkC]
    rw [ih n (by omega)]
    congr 2 <;> · push_cast; ring_nf

/-- The `m` columns of `y` that end at the cell `u`, and the column after it. -/
def blockW (m : ℕ) (y : Config) (u : ℤ × ℤ) : ℕ × ℕ :=
  (blkC (fun j => (colCode y j u.2 : ℕ) % 8) m u.1, (colCode y (u.1 + 1) u.2 : ℕ) % 8)

/-- The wider term in time at the cell `u` of `y`. -/
noncomputable def timeW (T : TabCert2W) (y : Config) (u : ℤ × ℤ) : ℝ :=
  (T.Θ (blockW T.m y u).1 (blockW T.m y u).2 : ℝ) / T.D -
    (T.Θ (blockW T.m (life y) u).1 (blockW T.m (life y) u).2 : ℝ) / T.D

theorem sum_timeW_generations (T : TabCert2W) (p : ℕ) (x : Config) (hx : life^[p] x = x) (s : Bool × Bool × Bool)
    (u : ℤ × ℤ) : ∑ t ∈ range p, timeW T (life^[t] x ∘ lmap s) u = 0 := by
  set F : ℕ → ℝ := fun t => (T.Θ (blockW T.m (life^[t] x ∘ lmap s) u).1 (blockW T.m (life^[t] x ∘ lmap s) u).2 : ℝ) / T.D
  have h : ∀ t : ℕ, timeW T (life^[t] x ∘ lmap s) u = F t - F (t + 1) := by
    intro t
    simp only [timeW, F]
    rw [life_lmap, Function.iterate_succ_apply']
  rw [Finset.sum_congr rfl fun t _ => h t, Finset.sum_range_sub']
  simp only [F]
  rw [hx]; simp

theorem pair_col (y : Config) (j i : ℤ) :
    (pairCode y j i : ℕ) % 4 + 4 * ((pairCode y j (i + 1) : ℕ) / 2 % 2) = (colCode y j i : ℕ) % 8 ∧
    (pairCode y j i : ℕ) / 4 + 4 * ((pairCode y j (i + 1) : ℕ) / 8) = (colCode y j i : ℕ) / 8 := by
  simp only [colCode, pairCode, add_sub_cancel_right]
  cases y (j, i - 1) <;> cases y (j, i) <;> cases y (j, i + 1) <;>
    cases life y (j, i - 1) <;> cases life y (j, i) <;> cases life y (j, i + 1) <;> simp [b2n]

/-- After `n + 1 ≥ m` columns the edge with the next letter carries the term in time of its cell. -/
theorem th_run {K : ℕ} (hK : 0 < K) (hH : TabCert2.UpTo (T.histOK K) K) (y : Config) (a i : ℤ) (k kk : ℕ → ℕ) (N : ℕ)
    (hk0 : k 0 = 0) (hkk0 : kk 0 = 0)
    (hk : ∀ n < N, T.step (k n) (pairCode y (a + (n : ℤ)) i) = some (k (n + 1)))
    (hkk : ∀ n < N, T.step (kk n) (pairCode y (a + (n : ℤ)) (i + 1)) = some (kk (n + 1)))
    (n : ℕ) (hn : n + 1 ≤ N) (hm : T.m ≤ n + 1) :
    (T.th (k (n + 1)) (kk (n + 1)) (colCode y (a + (n : ℤ) + 1) i) : ℝ) / T.D = timeW T y (a + (n : ℤ), i) := by
  have hstep : ∀ q : ℕ → ℕ, ∀ r : ℤ, q 0 = 0 → (∀ n < N, T.step (q n) (pairCode y (a + (n : ℤ)) r) = some (q (n + 1))) →
      ∀ n ≤ N, q n < K := by
    intro q r h0 h n
    induction n with
    | zero => intro _; rw [h0]; exact hK
    | succ n ih =>
      intro hn
      have h1 := List.all_eq_true.mp (hH _ (ih (by omega))) _ (List.mem_range.mpr (pairCode y (a + (n : ℤ)) r).isLt)
      rw [h n (by omega)] at h1
      simp only [Bool.and_eq_true, Nat.blt_eq] at h1
      exact h1.1.1.1.1
  have hrec : ∀ q : ℕ → ℕ, ∀ r : ℤ, q 0 = 0 → (∀ n < N, T.step (q n) (pairCode y (a + (n : ℤ)) r) = some (q (n + 1))) →
      ∀ n < N, T.AX (q (n + 1)) = (T.AX (q n) * 8 + (pairCode y (a + (n : ℤ)) r : ℕ) % 4) % 8 ^ T.m ∧
        T.AY (q (n + 1)) = (T.AY (q n) * 8 + (pairCode y (a + (n : ℤ)) r : ℕ) / 4) % 8 ^ T.m ∧
        T.BX (q (n + 1)) = (T.BX (q n) * 8 + 4 * ((pairCode y (a + (n : ℤ)) r : ℕ) / 2 % 2)) % 8 ^ T.m ∧
        T.BY (q (n + 1)) = (T.BY (q n) * 8 + 4 * ((pairCode y (a + (n : ℤ)) r : ℕ) / 8)) % 8 ^ T.m := by
    intro q r h0 h n hn
    have h1 := List.all_eq_true.mp (hH _ (hstep q r h0 h n (by omega))) _
      (List.mem_range.mpr (pairCode y (a + (n : ℤ)) r).isLt)
    rw [h n hn] at h1
    simp only [Bool.and_eq_true, Nat.beq_eq] at h1
    exact ⟨h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩
  have r1 := hrec k i hk0 hk
  have r2 := hrec kk (i + 1) hkk0 hkk
  have b : ∀ j r, (pairCode y j r : ℕ) < 16 := fun j r => (pairCode y j r).isLt
  have eAX := push_eq (fun n => (pairCode y (a + (n : ℤ)) i : ℕ) % 4) (fun n => T.AX (k n)) (fun n => by omega)
    T.m N (fun n hn => (r1 n hn).1) (n + 1) hn (by omega) hm
  have eAY := push_eq (fun n => (pairCode y (a + (n : ℤ)) i : ℕ) / 4) (fun n => T.AY (k n))
    (fun n => by have := b (a + (n : ℤ)) i; omega) T.m N (fun n hn => (r1 n hn).2.1) (n + 1) hn (by omega) hm
  have eBX := push_eq (fun n => 4 * ((pairCode y (a + (n : ℤ)) (i + 1) : ℕ) / 2 % 2)) (fun n => T.BX (kk n))
    (fun n => by omega) T.m N (fun n hn => (r2 n hn).2.2.1) (n + 1) hn (by omega) hm
  have eBY := push_eq (fun n => 4 * ((pairCode y (a + (n : ℤ)) (i + 1) : ℕ) / 8)) (fun n => T.BY (kk n))
    (fun n => by have := b (a + (n : ℤ)) (i + 1); omega) T.m N (fun n hn => (r2 n hn).2.2.2) (n + 1) hn (by omega) hm
  have hX : T.AX (k (n + 1)) + T.BX (kk (n + 1)) = blkC (fun j => (colCode y j i : ℕ) % 8) T.m (a + (n : ℤ)) := by
    rw [eAX, eBX, ← lastC_add]
    simp only [(pair_col y _ i).1]
    rw [lastC_eq_blkC (fun j => (colCode y j i : ℕ) % 8) a T.m (n + 1) hm]
    congr 1; push_cast; ring
  have hY : T.AY (k (n + 1)) + T.BY (kk (n + 1)) = blkC (fun j => (colCode (life y) j i : ℕ) % 8) T.m (a + (n : ℤ)) := by
    rw [eAY, eBY, ← lastC_add]
    simp only [(pair_col y _ i).2, ← colCode_life]
    rw [lastC_eq_blkC (fun j => (colCode (life y) j i : ℕ) % 8) a T.m (n + 1) hm]
    congr 1; push_cast; ring
  unfold th timeW blockW
  rw [hX, hY]
  simp only [colCode_life]
  push_cast
  ring

/-! ### The density bound -/

theorem abs_timeW_le {T : TabCert2W} {B : ℝ} (hB : ∀ q c, |(T.Θ q c : ℝ) / T.D| ≤ B) (y : Config) (u : ℤ × ℤ) :
    |timeW T y u| ≤ 2 * B := by
  unfold timeW
  have h1 := abs_le.mp (hB (blockW T.m y u).1 (blockW T.m y u).2)
  have h2 := abs_le.mp (hB (blockW T.m (life y) u).1 (blockW T.m (life y) u).2)
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The strip inequality with the whole coupling: the first `m` cells of a strip, where the states have not read a whole block yet,
cost a constant. -/
theorem row_boundW {T : TabCert2W} (hE : EdgesX T.cert T.tau) (hS : Sound T.vlist T.step) {K : ℕ} (hK : 0 < K)
    (hH : TabCert2.UpTo (T.histOK K) K) (G : Bool → ℕ × ℕ × ℕ → ℤ) (Ψ : ℕ × ℕ × ℕ → ℤ)
    (hcpl : ∀ a < 64, T.cplRowT G Ψ a = true) {B : ℝ} (hB : ∀ q c, |(T.Θ q c : ℝ) / T.D| ≤ B)
    (y : Config) (hy : WinOK T.vlist y) (w : ℕ) (a i : ℤ) :
    ∑ j ∈ Ico a (a + ((w + 1 : ℕ) : ℤ)), ((StripBound.excess y (j, i) : ℝ) + (T.cAt G Ψ y (j, i) + timeW T y (j, i))) ≤
      T.potW y w a (i + 1) - T.potW y w a i + (T.cert.C + 4 * B * T.m + T.cert.η * (w + 1)) := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0 0)
  set col : ℕ → Fin 64 := fun n => colCode y (a - 1 + n) i with hcol
  have e1 : ∀ j : ℕ, 1 ≤ j → a - 1 + ((j - 1 : ℕ) : ℤ) = a - 1 + (j : ℤ) - 1 := by
    intro j hj; push_cast [Nat.cast_sub hj]; ring
  have e2 : ∀ j : ℕ, a - 1 + ((j + 1 : ℕ) : ℤ) = a - 1 + (j : ℤ) + 1 := by intro j; push_cast; ring
  have hv : ∀ j, 1 ≤ j → j ≤ w + 1 → T.cert.valid (col (j - 1)) (col j) (col (j + 1)) := by
    intro j hj _
    show T.valid _ _ _ = true
    simp only [hcol, e1 j hj, e2 j]
    exact hy (a - 1 + (j : ℤ)) i
  have et : (T.cert.top ∘ col) = fun m : ℕ => pairCode y (a - 1 + (m : ℤ)) i := by
    funext m; simp [TabCert2C.cert, hcol, top64_colCode]
  have eb : (T.cert.bot ∘ col) = fun m : ℕ => pairCode y (a - 1 + (m : ℤ)) (i + 1) := by
    funext m; simp [TabCert2C.cert, hcol, bot64_colCode]
  have hal' : ∀ r : ℤ, ∀ n, (run T.cert.step T.cert.s0 (fun m : ℕ => pairCode y (a - 1 + (m : ℤ)) r) n).isSome := by
    intro r n
    rw [T.run_eq]
    exact hS y hy a r n
  have hal : ∀ n, n ≤ w + 3 → T.cert.alive (run T.cert.step T.cert.s0 (T.cert.top ∘ col) n) ∧
      T.cert.alive (run T.cert.step T.cert.s0 (T.cert.bot ∘ col) n) := by
    intro n _
    rw [et, eb]
    exact ⟨hal' i n, hal' (i + 1) n⟩
  -- the runs as sequences of states
  have hseq : ∀ r : ℤ, ∃ q : ℕ → ℕ, q 0 = 0 ∧
      (∀ n, run T.cert.step T.cert.s0 (fun m : ℕ => pairCode y (a - 1 + (m : ℤ)) r) n = some (q n)) ∧
      ∀ n, T.step (q n) (pairCode y (a - 1 + (n : ℤ)) r) = some (q (n + 1)) := by
    intro r
    choose q hq using fun n => Option.isSome_iff_exists.mp (hal' r n)
    have h0 : some 0 = some (q 0) := hq 0
    refine ⟨q, (Option.some.inj h0).symm, hq, fun n => ?_⟩
    have h := hq (n + 1)
    change (run T.cert.step T.cert.s0 (fun m : ℕ => pairCode y (a - 1 + (m : ℤ)) r) n).bind
      (fun k => T.step k (pairCode y (a - 1 + (n : ℤ)) r)) = _ at h
    rw [hq n] at h
    exact h
  obtain ⟨k, hk0, hkr, hks⟩ := hseq i
  obtain ⟨kk, hkk0, hkkr, hkks⟩ := hseq (i + 1)
  have hb := word_boundX T.cert T.tau col hE w hv hal
  have hterm : ∀ j ∈ Ico 1 (w + 2),
      ((StripBound.excess y (a - 1 + (j : ℤ), i) : ℝ) + (T.cAt G Ψ y (a - 1 + (j : ℤ), i) + timeW T y (a - 1 + (j : ℤ), i))) -
          T.cert.η - (if j < T.m then 4 * B else 0) ≤
        T.cert.chi (col (j - 1)) (col j) (col (j + 1)) +
          T.tau (run T.cert.step T.cert.s0 (T.cert.top ∘ col) (j + 1)) (run T.cert.step T.cert.s0 (T.cert.bot ∘ col) (j + 1))
            (col (j + 1)) - T.cert.η := by
    intro j hj
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    have hc : T.cert.chi (col (j - 1)) (col j) (col (j + 1)) =
        (StripBound.excess y (a - 1 + (j : ℤ), i) : ℝ) + T.cAt G Ψ y (a - 1 + (j : ℤ), i) := by
      rw [TabCert2C.cAt_of_window G Ψ hcpl y hy]
      simp only [TabCert2C.cert, hcol, e1 j hj1, e2 j, chi64_colCode]
    rw [hc, et, eb, hkr, hkkr]
    show _ ≤ _ + (T.th (k (j + 1)) (kk (j + 1)) (col (j + 1)) : ℝ) / T.D - _
    by_cases hjm : j < T.m
    · rw [ite_eq_left hjm]
      have h1 := (abs_le.mp (abs_timeW_le hB y (a - 1 + (j : ℤ), i))).2
      have h2 := (abs_le.mp (hB (T.AX (k (j + 1)) + T.BX (kk (j + 1))) ((col (j + 1) : ℕ) % 8))).1
      have h3 := (abs_le.mp (hB (T.AY (k (j + 1)) + T.BY (kk (j + 1))) ((col (j + 1) : ℕ) / 8))).2
      have h4 : (T.th (k (j + 1)) (kk (j + 1)) (col (j + 1)) : ℝ) / T.D =
          (T.Θ (T.AX (k (j + 1)) + T.BX (kk (j + 1))) ((col (j + 1) : ℕ) % 8) : ℝ) / T.D -
            (T.Θ (T.AY (k (j + 1)) + T.BY (kk (j + 1))) ((col (j + 1) : ℕ) / 8) : ℝ) / T.D := by
        unfold th; push_cast; ring
      rw [h4]; linarith
    · rw [ite_eq_right hjm]
      have h := th_run hK hH y (a - 1) i k kk (j + 1) hk0 hkk0 (fun n _ => hks n) (fun n _ => hkks n) j le_rfl (by omega)
      have e : (col (j + 1)) = colCode y (a - 1 + (j : ℤ) + 1) i := by simp only [hcol, e2 j]
      rw [e, h]; linarith
  have hsum := Finset.sum_le_sum hterm
  have hfew : ∑ j ∈ Ico 1 (w + 2), (if j < T.m then 4 * B else 0) ≤ 4 * B * T.m := by
    rw [← Finset.sum_filter]
    calc ∑ _j ∈ (Ico 1 (w + 2)).filter (fun j => j < T.m), 4 * B ≤ ∑ _j ∈ range T.m, 4 * B := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => by positivity)
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      _ = 4 * B * T.m := by simp; ring
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    sum_reindex (fun j => (StripBound.excess y (j, i) : ℝ) + (T.cAt G Ψ y (j, i) + timeW T y (j, i))) a w] at hsum
  have hp1 : pot T.cert.step T.cert.s0 T.cert.φ T.cert.ψ (T.cert.bot ∘ col) (w + 3) = T.potW y w a (i + 1) := by
    unfold TabCert2C.potW; congr 1
  have hp2 : pot T.cert.step T.cert.s0 T.cert.φ T.cert.ψ (T.cert.top ∘ col) (w + 3) = T.potW y w a i := by
    unfold TabCert2C.potW; congr 1
  rw [hp1, hp2] at hb
  simp only [sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
  have : ((w + 2 - 1 : ℕ) : ℝ) = (w : ℝ) + 1 := by push_cast [Nat.add_sub_cancel]; ring
  rw [this] at hsum
  linarith

/-- **The density bound for every oscillator from a certificate with a term in time on `3 × (m + 1)` blocks.** -/
theorem density_timedW (T : TabCert2W) (hD : 0 < T.D) (hE : EdgesX T.cert T.tau) (hS : Sound T.vlist T.step)
    {K : ℕ} (hK : 0 < K) (hH : TabCert2.UpTo (T.histOK K) K)
    (G : Bool → ℕ × ℕ × ℕ → ℤ) (Ψ : ℕ × ℕ × ℕ → ℤ) (hcpl : ∀ a < 64, T.cplRowT G Ψ a = true)
    (hcov : ∀ a < 64, coverRow T.vlist a = true)
    (cmax : ℤ) (hcm : T.cplMaxOK cmax = true) (B : ℝ) (hφ : ∀ k g, |(T.phi k g : ℝ)| ≤ B)
    (hψ : ∀ k, |(T.psi k : ℝ)| ≤ B) (hΘ : ∀ q c, |(T.Θ q c : ℝ)| ≤ B) (p : ℕ) (hp : 0 < p) (x : Config) (hx : life^[p] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + (T.eta : ℝ) / (2 * T.D) + ε := by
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
  have hBΘ : ∀ q c, |(T.Θ q c : ℝ) / T.D| ≤ B := fun q c => hdiv _ (hΘ q c)
  have hwin : ∀ y : Config, WinOK T.vlist y := winOK_all _ hcov
  set Cr : ℝ := T.cert.C + 4 * B * T.m with hCr
  set ηr : ℝ := T.cert.η with hηr
  obtain ⟨w, hw⟩ := exists_nat_gt (|Cr| / ε)
  have hw1 : (0 : ℝ) < (w : ℝ) + 1 := by positivity
  set Bc : ℝ := 1 + (max cmax 0 : ℤ) / T.D + 2 * B with hBc
  have hBc0 : 0 ≤ Bc := by
    have : (0 : ℝ) ≤ ((max cmax 0 : ℤ) : ℝ) / T.D := div_nonneg (by exact_mod_cast le_max_right _ _) hD'.le
    linarith
  have hf : ∀ (y : Config) u, (StripBound.excess y u : ℝ) + (T.cAt G Ψ y u + timeW T y u) ≤ Bc := by
    intro y u
    have h1 : (StripBound.excess y u : ℝ) ≤ 1 := by exact_mod_cast StripBound.excess_le_one _ _
    rw [TabCert2C.cAt_of_window G Ψ hcpl y (hwin y) u]
    have h2 := T.cpl_le cmax hcm y (hwin y) u
    have h3 : ((T.cpl (colCode y (u.1 - 1) u.2) (colCode y u.1 u.2) (colCode y (u.1 + 1) u.2) : ℤ) : ℝ) ≤
        ((max cmax 0 : ℤ) : ℝ) := by exact_mod_cast h2.trans (le_max_left _ _)
    have h4 := div_le_div_of_nonneg_right h3 hD'.le
    have h5 := (abs_le.mp (abs_timeW_le hBΘ y u)).2
    linarith
  have hzero : ∀ (v : ℤ × ℤ) (n : ℕ), ∑ t ∈ range p, ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n,
      (T.cAt G Ψ (life^[t] x ∘ lmap s) u + timeW T (life^[t] x ∘ lmap s) u) = 0 := by
    intro v n
    have h1 := sum_timed_images (fun b w => (G b w : ℝ) / T.D) (fun q => (Ψ q : ℝ) / T.D) p x hx v n
    have h2 : ∑ t ∈ range p, ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n, timeW T (life^[t] x ∘ lmap s) u = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun u _ => sum_timeW_generations T p x hx s u
    simp only [Finset.sum_add_distrib] at h1 h2 ⊢
    unfold TabCert2C.cAt
    simp only [Finset.sum_add_distrib]
    rw [h1, h2, add_zero]
  obtain ⟨N, hN⟩ := density_of_timed_strips p hp x hx (fun y u => T.cAt G Ψ y u + timeW T y u) hzero (w + 1) (by omega)
    (Cr + ηr * (w + 1)) ((w + 3 + 1) * B) Bc hBc0 (fun t s u => hf _ u) (fun t s => T.potW (life^[t] x ∘ lmap s) w)
    (fun t s a i => by
      have := abs_pot_le T.cert.step T.cert.s0 T.cert.φ T.cert.ψ
        (fun n => pairCode (life^[t] x ∘ lmap s) (a - 1 + n) i) (w + 3) B hBφ hBψ
      unfold TabCert2C.potW; push_cast at this ⊢; linarith)
    (fun t s a i => row_boundW hE hS hK hH G Ψ hcpl hBΘ _ (hwin _) w a i)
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

end TabCert2W

end StripRegular
