import GolDensity.StripSymC

/-!
# Strip certificates for all periods: a coupling in time (2026-12-26)

The windows of a strip certificate read the pair `(y, life y)`.  Nothing in the strip inequality uses `life (life y) = y`; only the
last step from excess to density does.  For an oscillator `x` of any period `p` apply the strip inequality to every generation
`life^[t] x`, `t < p`, and sum: the excess terms give twice the live cells of all generations minus `p n²`, and a term
`Ψ (block of y) - Ψ (block of life y)` on the `3 × 3` blocks telescopes over the generations of the oscillator to `0`
(`search/strip_time_lp.py`, `ALL_PERIODS=1`).  So a certificate with this extra term bounds the density of **every** oscillator.

* `density_of_timed_strips`: strip potentials for the excess plus any cell term that sums to `0` over the generations and the eight images.
* `timeAt`, `sum_time_images`: the term in time and its sum.
* `winOK_all`: every window `(x, life x)` lies in `admAll`, whatever `x` is (the period-2 list `admList` asks for the step back in time too).
* `TabCert2C.density_timed`: the density bound for **every** oscillator from a numbered certificate whose lists contain `admAll`.
-/

open Finset

namespace StripRegular

/-! ### The arithmetic of the last step -/

/-- From a bound for the box to a bound for the density: `2 S ≤ n² + (n / w) (2 M + n C) + B w n`. -/
theorem density_arith (w : ℕ) (hw : 0 < w) (C M B : ℝ) (hM : 0 ≤ M) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ L : ℝ, 2 * L ≤ n * n + ((n / w : ℕ) * (2 * M + n * C) + B * w * n) →
      0 < (n : ℝ) ∧ L / (n : ℝ) ^ 2 ≤ 1 / 2 + C / (2 * w) + ε := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  set K : ℝ := M / w + B * w / 2 + |C| / 2 + M with hK
  obtain ⟨N, hN⟩ := exists_nat_gt (K / ε)
  refine ⟨N + 1, fun n hn L hL => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hnN : (N : ℝ) < n := by exact_mod_cast (by omega : N < n)
  refine ⟨hn0, ?_⟩
  have hq1 : ((n / w : ℕ) : ℝ) ≤ n / w := by
    rw [le_div_iff₀ hw']; exact_mod_cast Nat.div_mul_le_self n w
  have hq2 : (n : ℝ) / w - 1 ≤ ((n / w : ℕ) : ℝ) := by
    have h := Nat.lt_div_mul_add (a := n) hw
    have h' : (n : ℝ) < ((n / w : ℕ) : ℝ) * w + w := by exact_mod_cast h
    rw [sub_le_iff_le_add, div_le_iff₀ hw']; linarith
  have hZ : ((n / w : ℕ) : ℝ) * (2 * M + n * C) ≤ (n / w) * (2 * M + n * C) + (2 * M + n * |C|) := by
    have habs : |2 * M + n * C| ≤ 2 * M + n * |C| := by
      calc |2 * M + n * C| ≤ |2 * M| + |n * C| := abs_add_le _ _
        _ = 2 * M + n * |C| := by
            rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * M), abs_mul, abs_of_nonneg hn0.le]
    have hd : |((n / w : ℕ) : ℝ) - n / w| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h2 : (((n / w : ℕ) : ℝ) - n / w) * (2 * M + n * C) ≤ |2 * M + n * C| := by
      calc (((n / w : ℕ) : ℝ) - n / w) * (2 * M + n * C) ≤
          |(((n / w : ℕ) : ℝ) - n / w) * (2 * M + n * C)| := le_abs_self _
        _ = |((n / w : ℕ) : ℝ) - n / w| * |2 * M + n * C| := abs_mul _ _
        _ ≤ 1 * |2 * M + n * C| := mul_le_mul_of_nonneg_right hd (abs_nonneg _)
        _ = |2 * M + n * C| := one_mul _
    nlinarith
  have hεn : K < ε * n := by
    have := (div_lt_iff₀ hε).mp (lt_trans hN hnN); linarith
  rw [div_le_iff₀ (by positivity)]
  have e : (n : ℝ) * n + (n / w) * (2 * M + n * C) + (2 * M + n * |C|) + B * w * n =
      (2 * (n : ℝ) ^ 2) * (1 / 2 + C / (2 * w)) + 2 * n * (M / w + B * w / 2 + |C| / 2) + 2 * M := by
    field_simp; ring
  have key : (n : ℝ) * n + (n / w) * (2 * M + n * C) + (2 * M + n * |C|) + B * w * n ≤
      (2 * (n : ℝ) ^ 2) * (1 / 2 + C / (2 * w)) + 2 * n * K := by
    rw [e, hK]; nlinarith
  have : (2 * (n : ℝ) ^ 2) * (1 / 2 + C / (2 * w)) + 2 * n * K ≤ (2 * (n : ℝ) ^ 2) * (1 / 2 + C / (2 * w) + ε) := by
    nlinarith
  nlinarith

/-! ### Summing over the generations -/

/-- Twice the live cells of the generations of an oscillator are `p n²` plus their excess. -/
theorem sum_live_generations (p : ℕ) (x : Config) (hx : life^[p] x = x) (v : ℤ × ℤ) (n : ℕ) :
    2 * ∑ t ∈ range p, (liveCount (life^[t] x) (_root_.box v n) : ℝ) =
      p * ((n : ℝ) * n) + ∑ t ∈ range p, ∑ q ∈ _root_.box v n, (StripBound.excess (life^[t] x) q : ℝ) := by
  have h : ∀ t : ℕ, (liveCount (life^[t] x) (_root_.box v n) : ℝ) + liveCount (life^[t + 1] x) (_root_.box v n) =
      (n : ℝ) * n + ∑ q ∈ _root_.box v n, (StripBound.excess (life^[t] x) q : ℝ) := by
    intro t
    rw [Function.iterate_succ_apply']
    have := congrArg (fun z : ℤ => (z : ℝ)) (StripBound.live_box (life^[t] x) v n)
    push_cast at this
    exact this
  have hs := Finset.sum_congr rfl fun t (_ : t ∈ range p) => h t
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hs
  have hshift : ∑ t ∈ range p, (liveCount (life^[t + 1] x) (_root_.box v n) : ℝ) =
      ∑ t ∈ range p, (liveCount (life^[t] x) (_root_.box v n) : ℝ) := by
    have h1 := Finset.sum_range_succ (fun t => (liveCount (life^[t] x) (_root_.box v n) : ℝ)) p
    have h2 := Finset.sum_range_succ' (fun t => (liveCount (life^[t] x) (_root_.box v n) : ℝ)) p
    rw [hx] at h1
    simp only [Function.iterate_zero, id_eq] at h2
    linarith
  rw [hshift] at hs
  linarith

/-- **Density from strip bounds on every generation.**  `c y u` is any cell term whose sum over the generations and the eight images
vanishes on every box.  If each image of each generation has strip potentials (width `w`, level `C`, bounded by `M`) for its excess plus
`c`, then the phase-averaged density of the oscillator is eventually at most `1/2 + C/(2w) + ε`. -/
theorem density_of_timed_strips (p : ℕ) (hp : 0 < p) (x : Config) (hx : life^[p] x = x) (c : Config → ℤ × ℤ → ℝ)
    (hc : ∀ v n, ∑ t ∈ range p, ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n, c (life^[t] x ∘ lmap s) u = 0)
    (w : ℕ) (hw : 0 < w) (C M B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ t s u, (StripBound.excess (life^[t] x ∘ lmap s) u : ℝ) + c (life^[t] x ∘ lmap s) u ≤ B)
    (P : ℕ → (Bool × Bool × Bool) → ℤ → ℤ → ℝ) (hP : ∀ t s a i, |P t s a i| ≤ M)
    (hrow : ∀ t s a i, ∑ j ∈ Ico a (a + (w : ℤ)),
      ((StripBound.excess (life^[t] x ∘ lmap s) (j, i) : ℝ) + c (life^[t] x ∘ lmap s) (j, i)) ≤
        P t s a (i + 1) - P t s a i + C) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x p v n ≤ 1 / 2 + C / (2 * w) + ε := by
  intro ε hε
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hP 0 (true, true, true) 0 0)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨N, hN⟩ := density_arith w hw C M B hM ε hε
  refine ⟨N, fun n hn v => ?_⟩
  set Z : ℝ := (n / w : ℕ) * (2 * M + n * C) + B * w * n with hZ
  have himg : ∀ t ∈ range p, ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n,
      ((StripBound.excess (life^[t] x ∘ lmap s) u : ℝ) + c (life^[t] x ∘ lmap s) u) ≤ 8 * Z := by
    intro t _
    have h := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ : Finset (Bool × Bool × Bool))) =>
      box_sum_le _ B hB (hf t s) w hw C M (P t s) (hP t s) (hrow t s) (lcorner s v n) n
    have hcard : (Fintype.card (Bool × Bool × Bool) : ℝ) = 8 := by simp
    rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at h
  have hsum := Finset.sum_le_sum himg
  simp only [Finset.sum_add_distrib, sum_excess_image] at hsum
  rw [hc v n, add_zero] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Finset.card_range, nsmul_eq_mul] at hsum
  rw [← Finset.mul_sum] at hsum
  have hcard : (Fintype.card (Bool × Bool × Bool) : ℝ) = 8 := by simp
  rw [hcard] at hsum
  have hE : ∑ t ∈ range p, ∑ q ∈ _root_.box v n, (StripBound.excess (life^[t] x) q : ℝ) ≤ p * Z := by linarith
  have hlive := sum_live_generations p x hx v n
  have h2 : 2 * ((∑ t ∈ range p, (liveCount (life^[t] x) (_root_.box v n) : ℝ)) / p) ≤ n * n + Z := by
    rw [← mul_div_assoc, div_le_iff₀ hp', hlive]; nlinarith
  obtain ⟨-, h3⟩ := hN n hn _ h2
  unfold phaseAvgDensity
  rwa [← div_div]

/-! ### The term in time -/

/-- The `3 × 3` block of `y` at the cell `u`, a column of three bits per letter. -/
def B3 (y : Config) (u : ℤ × ℤ) : ℕ × ℕ × ℕ :=
  ((colCode y (u.1 - 1) u.2 : ℕ) % 8, (colCode y u.1 u.2 : ℕ) % 8, (colCode y (u.1 + 1) u.2 : ℕ) % 8)

/-- The upper half of a column letter of `y` is the lower half of the letter of `life y`. -/
theorem colCode_life (y : Config) (j i : ℤ) : (colCode (life y) j i : ℕ) % 8 = (colCode y j i : ℕ) / 8 := by
  have h : ∀ b : Bool, b2n b ≤ 1 := b2n_le
  show (b2n (life y (j, i - 1)) + 2 * b2n (life y (j, i)) + 4 * b2n (life y (j, i + 1)) +
      8 * b2n (life (life y) (j, i - 1)) + 16 * b2n (life (life y) (j, i)) + 32 * b2n (life (life y) (j, i + 1))) % 8 =
    (b2n (y (j, i - 1)) + 2 * b2n (y (j, i)) + 4 * b2n (y (j, i + 1)) +
      8 * b2n (life y (j, i - 1)) + 16 * b2n (life y (j, i)) + 32 * b2n (life y (j, i + 1))) / 8
  have := h (y (j, i - 1)); have := h (y (j, i)); have := h (y (j, i + 1))
  have := h (life y (j, i - 1)); have := h (life y (j, i)); have := h (life y (j, i + 1))
  omega

/-- The term in time at the cell `u` of `y`: `Ψ (block of y) - Ψ (block of life y)`. -/
noncomputable def timeAt (Ψ : ℕ × ℕ × ℕ → ℝ) (y : Config) (u : ℤ × ℤ) : ℝ := Ψ (B3 y u) - Ψ (B3 (life y) u)

theorem timeAt_eq (Ψ : ℕ × ℕ × ℕ → ℝ) (y : Config) (u : ℤ × ℤ) :
    timeAt Ψ y u = Ψ ((colCode y (u.1 - 1) u.2 : ℕ) % 8, (colCode y u.1 u.2 : ℕ) % 8, (colCode y (u.1 + 1) u.2 : ℕ) % 8) -
      Ψ ((colCode y (u.1 - 1) u.2 : ℕ) / 8, (colCode y u.1 u.2 : ℕ) / 8, (colCode y (u.1 + 1) u.2 : ℕ) / 8) := by
  unfold timeAt B3
  rw [colCode_life, colCode_life, colCode_life]

/-- The term in time sums to `0` over the generations of an oscillator, at every cell of every image. -/
theorem sum_time_generations (Ψ : ℕ × ℕ × ℕ → ℝ) (p : ℕ) (x : Config) (hx : life^[p] x = x) (s : Bool × Bool × Bool)
    (u : ℤ × ℤ) : ∑ t ∈ range p, timeAt Ψ (life^[t] x ∘ lmap s) u = 0 := by
  have h : ∀ t : ℕ, timeAt Ψ (life^[t] x ∘ lmap s) u =
      Ψ (B3 (life^[t] x ∘ lmap s) u) - Ψ (B3 (life^[t + 1] x ∘ lmap s) u) := by
    intro t
    unfold timeAt
    rw [life_lmap, Function.iterate_succ_apply']
  rw [Finset.sum_congr rfl fun t _ => h t, Finset.sum_range_sub' (fun t => Ψ (B3 (life^[t] x ∘ lmap s) u)), hx]
  simp

/-- The coupling over the symmetry group and the term in time together sum to `0` over the generations and the eight images. -/
theorem sum_timed_images (G : Bool → ℕ × ℕ × ℕ → ℝ) (Ψ : ℕ × ℕ × ℕ → ℝ) (p : ℕ) (x : Config) (hx : life^[p] x = x)
    (v : ℤ × ℤ) (n : ℕ) :
    ∑ t ∈ range p, ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n,
      (cplAt G (life^[t] x ∘ lmap s) u + timeAt Ψ (life^[t] x ∘ lmap s) u) = 0 := by
  simp only [sum_add_distrib, sum_cpl_images, zero_add]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun u _ => sum_time_generations Ψ p x hx s u

/-! ### Every window of a pair `(x, life x)` -/

/-- Admissibility of a window for the step forwards in time only. -/
def admOKAll (a b c : ℕ) : Bool :=
  [(-1 : ℤ), 0, 1].all fun u => [(-1 : ℤ), 0, 1].all fun v => cellAdm a b c u v 0

/-- The windows that a pair `(x, life x)` can show, as a window list (`search/strip_bf_implicit.py: all_period_windows`, 94 592 windows). -/
def admAll (a b : ℕ) : List ℕ := (List.range 64).filter fun c => admOKAll a b c

/-- `cellAdm_of_period2` for the step forwards in time: no period is needed. -/
theorem cellAdm_zero (x : Config) (j i u v : ℤ) (hu : -1 ≤ u ∧ u ≤ 1) (hv : -1 ≤ v ∧ v ≤ 1) :
    cellAdm (colCode x (j - 1) i) (colCode x j i) (colCode x (j + 1) i) u v 0 = true := by
  set p : ℤ × ℤ := (j + u, i + v)
  set P : ℤ × ℤ → Bool := fun d => inWin (u + d.1, v + d.2)
  have hsplit := sum_filter_split offsetList P (fun d => bit (x (p + d)))
  rw [← liveNeighbors_eq] at hsplit
  have hvis : ((offsetList.filter P).map fun d => bit (x (p + d))) =
      (offsetList.filter P).map fun d => wbit (colCode x (j - 1) i) (colCode x j i) (colCode x (j + 1) i)
        (u + d.1) (v + d.2) 0 := by
    refine List.map_congr_left fun ⟨d1, d2⟩ hd => ?_
    have hP := (List.mem_filter.mp hd).2
    simp only [P, inWin, decide_eq_true_eq] at hP
    rw [wbit_colCode x j i _ _ 0 ⟨hP.1, hP.2.1⟩ ⟨hP.2.2.1, hP.2.2.2⟩ (by omega)]
    simp only [phase, p, Prod.mk_add_mk, add_assoc, ite_true]
  have hhid := sum_bit_le (offsetList.filter fun d => !P d) fun d => x (p + d)
  have hlen : (offsetList.filter P).length + (offsetList.filter fun d => !P d).length = 8 := by
    rw [← offsetList_length]
    have := List.length_eq_length_filter_add (l := offsetList) P
    omega
  have hcur := wbit_colCode x j i u v 0 hu hv (by omega)
  have hnxt := wbit_colCode x j i u v 1 hu hv (by omega)
  have hP : (offsetList.filter fun d => inWin (u + d.1, v + d.2)) = offsetList.filter P := rfl
  have hbeq : ∀ b : Bool, (bit b == 1) = b := fun b => by cases b <;> rfl
  unfold cellAdm
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
  rw [hP]
  refine ⟨((offsetList.filter fun d => !P d).map fun d => bit (x (p + d))).sum, by omega, ?_⟩
  rw [hcur, show (1 - 0 : ℕ) = 1 from rfl, hnxt, ← hvis, ← hsplit, hbeq, hbeq]
  rfl

theorem winOK_admAll (x : Config) : WinOK admAll x := by
  intro j i
  unfold admAll
  rw [List.contains_iff_mem, List.mem_filter, List.mem_range]
  refine ⟨(colCode x (j + 1) i).isLt, ?_⟩
  unfold admOKAll
  simp only [List.all_eq_true, List.mem_cons, List.mem_nil_iff, or_false]
  intro u hu v hv
  exact cellAdm_zero x j i u v (by omega) (by omega)

/-- Every window of `admAll` with first letter `a` lies in `V`. -/
def coverRow (V : ℕ → ℕ → List ℕ) (a : ℕ) : Bool :=
  (List.range 64).all fun b => (admAll a b).all fun c => (V a b).contains c

/-- Every configuration has its windows in lists that contain `admAll`. -/
theorem winOK_all (V : ℕ → ℕ → List ℕ) (h : ∀ a < 64, coverRow V a = true) (x : Config) : WinOK V x := by
  intro j i
  have h1 := List.all_eq_true.mp (h _ (colCode x (j - 1) i).isLt) _ (List.mem_range.mpr (colCode x j i).isLt)
  exact List.all_eq_true.mp h1 _ (List.contains_iff_mem.mp (winOK_admAll x j i))

/-! ### The numbered certificates -/

namespace TabCert2C

variable {T : TabCert2C}

/-- The coupling terms of the windows with first letter `a`: over the symmetry group, and in time. -/
def cplRowT (T : TabCert2C) (G : Bool → ℕ × ℕ × ℕ → ℤ) (Ψ : ℕ × ℕ × ℕ → ℤ) (a : ℕ) : Bool :=
  (List.range 64).all fun b => (T.vlist a b).all fun d =>
    T.cpl a b d == (G true (mv3 sR (a, b, d)) - G true (a, b, d)) +
      (G false (mv3 sF (a, b, d)) - G false (a, b, d)) + (Ψ (a % 8, b % 8, d % 8) - Ψ (a / 8, b / 8, d / 8))

/-- The whole coupling of a cell, over `D`. -/
noncomputable def cAt (T : TabCert2C) (G : Bool → ℕ × ℕ × ℕ → ℤ) (Ψ : ℕ × ℕ × ℕ → ℤ) (y : Config) (u : ℤ × ℤ) : ℝ :=
  cplAt (fun b w => (G b w : ℝ) / T.D) y u + timeAt (fun q => (Ψ q : ℝ) / T.D) y u

/-- The coupling of a window of a configuration, from the table. -/
theorem cAt_of_window (G : Bool → ℕ × ℕ × ℕ → ℤ) (Ψ : ℕ × ℕ × ℕ → ℤ) (hcpl : ∀ a < 64, T.cplRowT G Ψ a = true)
    (y : Config) (hy : WinOK T.vlist y) (u : ℤ × ℤ) :
    T.cAt G Ψ y u =
      (T.cpl (colCode y (u.1 - 1) u.2) (colCode y u.1 u.2) (colCode y (u.1 + 1) u.2) : ℝ) / T.D := by
  unfold cAt
  rw [cplAt_eq, timeAt_eq]
  have h := hcpl _ (colCode y (u.1 - 1) u.2).isLt
  have h' := List.all_eq_true.mp h _ (List.mem_range.mpr (colCode y u.1 u.2).isLt)
  have h'' := List.all_eq_true.mp h' _ (List.contains_iff_mem.mp (hy u.1 u.2))
  rw [beq_iff_eq] at h''
  rw [h'']
  simp only [W3]
  push_cast
  ring

/-- The strip inequality with the whole coupling, for a certificate with the fields of `T.cert`. -/
theorem row_boundT (hwb : ∀ (col : ℕ → Fin 64) (w : ℕ),
      (∀ j, 1 ≤ j → j ≤ w + 1 → T.cert.valid (col (j - 1)) (col j) (col (j + 1))) →
      (∀ n, n ≤ w + 3 → T.cert.alive (run T.cert.step T.cert.s0 (T.cert.top ∘ col) n) ∧
        T.cert.alive (run T.cert.step T.cert.s0 (T.cert.bot ∘ col) n)) →
      ∑ j ∈ Finset.Ico 1 (w + 2), (T.cert.chi (col (j - 1)) (col j) (col (j + 1)) - T.cert.η) ≤
        pot T.cert.step T.cert.s0 T.cert.φ T.cert.ψ (T.cert.bot ∘ col) (w + 3) -
          pot T.cert.step T.cert.s0 T.cert.φ T.cert.ψ (T.cert.top ∘ col) (w + 3) + T.cert.C)
    (hS : Sound T.vlist T.step) (G : Bool → ℕ × ℕ × ℕ → ℤ) (Ψ : ℕ × ℕ × ℕ → ℤ)
    (hcpl : ∀ a < 64, T.cplRowT G Ψ a = true) (y : Config) (hy : WinOK T.vlist y) (w : ℕ) (a i : ℤ) :
    ∑ j ∈ Ico a (a + ((w + 1 : ℕ) : ℤ)), ((StripBound.excess y (j, i) : ℝ) + T.cAt G Ψ y (j, i)) ≤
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
  have hb := hwb col w hv hal
  have hchi : ∀ j ∈ Ico 1 (w + 2), T.cert.chi (col (j - 1)) (col j) (col (j + 1)) - T.cert.η =
      ((StripBound.excess y (a - 1 + (j : ℤ), i) : ℝ) + T.cAt G Ψ y (a - 1 + (j : ℤ), i)) - T.cert.η := by
    intro j hj
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    rw [cAt_of_window G Ψ hcpl y hy]
    simp only [cert, hcol, e1 j hj1, e2 j, chi64_colCode]
  rw [sum_congr rfl hchi, sum_sub_distrib,
    sum_reindex (fun j => (StripBound.excess y (j, i) : ℝ) + T.cAt G Ψ y (j, i)) a w] at hb
  have hp1 : pot T.cert.step T.cert.s0 T.cert.φ T.cert.ψ (T.cert.bot ∘ col) (w + 3) = T.potW y w a (i + 1) := by
    unfold potW; congr 1; funext n; simp [cert, hcol, bot64_colCode]
  have hp2 : pot T.cert.step T.cert.s0 T.cert.φ T.cert.ψ (T.cert.top ∘ col) (w + 3) = T.potW y w a i := by
    unfold potW; congr 1; funext n; simp [cert, hcol, top64_colCode]
  rw [hp1, hp2] at hb
  simp only [sum_const, Nat.card_Ico, nsmul_eq_mul] at hb
  push_cast at hb ⊢
  have : ((w + 2 - 1 : ℕ) : ℝ) = (w : ℝ) + 1 := by push_cast [Nat.add_sub_cancel]; ring
  linarith [this]

/-- **The density bound for every oscillator from a certificate with a term in time.**  The window lists contain every window of a pair
`(x, life x)`, the coupling table is the coupling over the symmetry group plus
`Ψ (block) - Ψ (next block)`, and the skeleton is sound. -/
theorem density_timed (hD : 0 < T.D) (hE : EdgesW T.cert) (hS : Sound T.vlist T.step)
    (G : Bool → ℕ × ℕ × ℕ → ℤ) (Ψ : ℕ × ℕ × ℕ → ℤ) (hcpl : ∀ a < 64, T.cplRowT G Ψ a = true)
    (hcov : ∀ a < 64, coverRow T.vlist a = true)
    (cmax : ℤ) (hcm : T.cplMaxOK cmax = true) (B : ℝ) (hφ : ∀ k g, |(T.phi k g : ℝ)| ≤ B)
    (hψ : ∀ k, |(T.psi k : ℝ)| ≤ B) (p : ℕ) (hp : 0 < p) (x : Config) (hx : life^[p] x = x) :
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
  have hwin : ∀ y : Config, WinOK T.vlist y := winOK_all _ hcov
  set Cr : ℝ := T.cert.C with hCr
  set ηr : ℝ := T.cert.η with hηr
  obtain ⟨w, hw⟩ := exists_nat_gt (|Cr| / ε)
  have hw1 : (0 : ℝ) < (w : ℝ) + 1 := by positivity
  set Bc : ℝ := 1 + (max cmax 0 : ℤ) / T.D with hBc
  have hBc0 : 0 ≤ Bc := by
    have : (0 : ℝ) ≤ ((max cmax 0 : ℤ) : ℝ) / T.D := div_nonneg (by exact_mod_cast le_max_right _ _) hD'.le
    linarith
  have hf : ∀ (y : Config) u, (StripBound.excess y u : ℝ) + T.cAt G Ψ y u ≤ Bc := by
    intro y u
    have h1 : (StripBound.excess y u : ℝ) ≤ 1 := by exact_mod_cast StripBound.excess_le_one _ _
    rw [cAt_of_window G Ψ hcpl y (hwin y) u]
    have h2 := T.cpl_le cmax hcm y (hwin y) u
    have h3 : ((T.cpl (colCode y (u.1 - 1) u.2) (colCode y u.1 u.2) (colCode y (u.1 + 1) u.2) : ℤ) : ℝ) ≤
        ((max cmax 0 : ℤ) : ℝ) := by exact_mod_cast h2.trans (le_max_left _ _)
    have h4 := div_le_div_of_nonneg_right h3 hD'.le
    linarith
  obtain ⟨N, hN⟩ := density_of_timed_strips p hp x hx (T.cAt G Ψ)
    (sum_timed_images (fun b w => (G b w : ℝ) / T.D) (fun q => (Ψ q : ℝ) / T.D) p x hx) (w + 1) (by omega)
    (Cr + ηr * (w + 1)) ((w + 3 + 1) * B) Bc hBc0 (fun t s u => hf _ u) (fun t s => T.potW (life^[t] x ∘ lmap s) w)
    (fun t s a i => by
      have := abs_pot_le T.cert.step T.cert.s0 T.cert.φ T.cert.ψ
        (fun n => pairCode (life^[t] x ∘ lmap s) (a - 1 + n) i) (w + 3) B hBφ hBψ
      unfold potW; push_cast at this ⊢; linarith)
    (fun t s a i => row_boundT (fun col w hv hal => word_boundW T.cert col hE w hv hal) hS G Ψ hcpl _ (hwin _) w a i)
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
