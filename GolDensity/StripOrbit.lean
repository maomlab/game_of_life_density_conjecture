import GolDensity.StripMarked
import GolDensity.StripTimedWide

/-!
# Every orbit, not only oscillators

A strip certificate bounds the density of **every** configuration, averaged over its first `T` generations.  The period of an oscillator
is used only once in `density_of_timed_strips`: the terms in time cancel over a period.  Over the generations `0, …, T - 1` of any
configuration they leave the first and the last one, which costs a constant over `T`.  (Guidance note of 2026-12-29,
`paper/allperiod_02_strip_batches_roadmap`, Remark 4.4.)

* `phaseAvgDensity x T v n` with any `T` is the density of `x` in the box `v, n` averaged over the generations `0, …, T - 1`;
* `orbit_of_timed_strips`: the bound from strip potentials, uniformly in the configuration, the box and `T`;
* `orbit_of_steps`, `orbit_of_step_bounds`: the same from one inequality a step (the marked programme);
* `TabCert2W.orbit_timedW`: the same from a numbered certificate with a wide tie, the hypotheses of `density_timedW`.
-/

open Finset

namespace StripRegular

/-! ### Summing over the generations of an orbit -/

/-- A box of side `n` has at most `n²` live cells. -/
theorem liveCount_box_le (x : Config) (v : ℤ × ℤ) (n : ℕ) : (liveCount x (_root_.box v n) : ℝ) ≤ (n : ℝ) * n := by
  have h : liveCount x (_root_.box v n) ≤ n * n := by
    unfold liveCount
    refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
    unfold _root_.box
    rw [Finset.card_product]; simp
  exact_mod_cast h

/-- Twice the live cells of `T` generations are at most `T n²` plus their excess plus `n²`, for any configuration. -/
theorem sum_live_orbit (T : ℕ) (x : Config) (v : ℤ × ℤ) (n : ℕ) :
    2 * ∑ t ∈ range T, (liveCount (life^[t] x) (_root_.box v n) : ℝ) ≤
      T * ((n : ℝ) * n) + ∑ t ∈ range T, ∑ q ∈ _root_.box v n, (StripBound.excess (life^[t] x) q : ℝ) + (n : ℝ) * n := by
  have h : ∀ t : ℕ, (liveCount (life^[t] x) (_root_.box v n) : ℝ) + liveCount (life^[t + 1] x) (_root_.box v n) =
      (n : ℝ) * n + ∑ q ∈ _root_.box v n, (StripBound.excess (life^[t] x) q : ℝ) := by
    intro t
    rw [Function.iterate_succ_apply']
    have := congrArg (fun z : ℤ => (z : ℝ)) (StripBound.live_box (life^[t] x) v n)
    push_cast at this
    exact this
  have hs := Finset.sum_congr rfl fun t (_ : t ∈ range T) => h t
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hs
  have h1 := Finset.sum_range_succ (fun t => (liveCount (life^[t] x) (_root_.box v n) : ℝ)) T
  have h2 := Finset.sum_range_succ' (fun t => (liveCount (life^[t] x) (_root_.box v n) : ℝ)) T
  simp only [Function.iterate_zero, id_eq] at h2
  have h3 := liveCount_box_le x v n
  have h4 : (0 : ℝ) ≤ liveCount (life^[T] x) (_root_.box v n) := Nat.cast_nonneg _
  linarith

/-- **Density of every orbit from strip bounds.**  `c y u` is a cell term whose sum over the first `T` generations and the eight images
is at least `-8 E` times the area of the box, whatever `T` is.  If every configuration has strip potentials (width `w`, level `C`, bounded
by `M`) for its excess plus `c`, then the density averaged over the first `T` generations is at most
`1/2 + C/(2w) + (E + 1)/(2T) + ε` in every large box, uniformly in the configuration and in `T`. -/
theorem orbit_of_timed_strips (c : Config → ℤ × ℤ → ℝ) (E : ℝ)
    (hc : ∀ (x : Config) (T : ℕ) (v : ℤ × ℤ) (n : ℕ), -(8 * (E * ((n : ℝ) * n))) ≤
      ∑ t ∈ range T, ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n, c (life^[t] x ∘ lmap s) u)
    (w : ℕ) (hw : 0 < w) (C M B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ y u, (StripBound.excess y u : ℝ) + c y u ≤ B)
    (P : Config → ℤ → ℤ → ℝ) (hP : ∀ y a i, |P y a i| ≤ M)
    (hrow : ∀ y a i, ∑ j ∈ Ico a (a + (w : ℤ)), ((StripBound.excess y (j, i) : ℝ) + c y (j, i)) ≤ P y a (i + 1) - P y a i + C) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ (x : Config) (T : ℕ), 0 < T → ∀ v : ℤ × ℤ,
      phaseAvgDensity x T v n ≤ 1 / 2 + C / (2 * w) + (E + 1) / (2 * T) + ε := by
  intro ε hε
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hP (fun _ => false) 0 0)
  obtain ⟨N, hN⟩ := density_arith w hw C M B hM ε hε
  refine ⟨N, fun n hn x T hT v => ?_⟩
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  set Z : ℝ := (n / w : ℕ) * (2 * M + n * C) + B * w * n with hZ
  have hcard : (Fintype.card (Bool × Bool × Bool) : ℝ) = 8 := by simp
  have himg : ∀ t ∈ range T, ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n,
      ((StripBound.excess (life^[t] x ∘ lmap s) u : ℝ) + c (life^[t] x ∘ lmap s) u) ≤ 8 * Z := by
    intro t _
    have h := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ : Finset (Bool × Bool × Bool))) =>
      box_sum_le _ B hB (hf (life^[t] x ∘ lmap s)) w hw C M (P (life^[t] x ∘ lmap s)) (hP _) (hrow _) (lcorner s v n) n
    rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at h
  have hsum := Finset.sum_le_sum himg
  simp only [Finset.sum_add_distrib, sum_excess_image] at hsum
  have hc' := hc x T v n
  simp only [Finset.sum_const, Finset.card_univ, Finset.card_range, nsmul_eq_mul] at hsum
  rw [← Finset.mul_sum, hcard] at hsum
  have hEx : ∑ t ∈ range T, ∑ q ∈ _root_.box v n, (StripBound.excess (life^[t] x) q : ℝ) ≤ T * Z + E * ((n : ℝ) * n) := by
    linarith
  have hlive := sum_live_orbit T x v n
  set L : ℝ := ∑ t ∈ range T, (liveCount (life^[t] x) (_root_.box v n) : ℝ) with hL
  have h2 : 2 * (L / T - (E + 1) / (2 * T) * ((n : ℝ) * n)) ≤ n * n + Z := by
    have e : 2 * (L / T - (E + 1) / (2 * T) * ((n : ℝ) * n)) = (2 * L - (E + 1) * ((n : ℝ) * n)) / T := by field_simp
    rw [e, div_le_iff₀ hT']; nlinarith
  obtain ⟨hn0, h3⟩ := hN n hn _ h2
  have e3 : (L / T - (E + 1) / (2 * T) * ((n : ℝ) * n)) / (n : ℝ) ^ 2 = L / (T * (n : ℝ) ^ 2) - (E + 1) / (2 * T) := by
    field_simp
  rw [e3] at h3
  unfold phaseAvgDensity
  linarith

/-! ### The terms that cancel over time and over the images -/

/-- A term in time of a bounded observable leaves at most twice its bound over the generations of an orbit. -/
theorem abs_sum_timeObs_orbit (Θ : Config → ℤ × ℤ → ℝ) (b : ℝ) (hb : ∀ y u, |Θ y u| ≤ b) (T : ℕ) (x : Config)
    (s : Bool × Bool × Bool) (u : ℤ × ℤ) : |∑ t ∈ range T, timeObs Θ (life^[t] x ∘ lmap s) u| ≤ 2 * b := by
  have h : ∀ t : ℕ, timeObs Θ (life^[t] x ∘ lmap s) u =
      Θ (life^[t] x ∘ lmap s) u - Θ (life^[t + 1] x ∘ lmap s) u := by
    intro t
    unfold timeObs
    rw [life_lmap, Function.iterate_succ_apply']
  rw [Finset.sum_congr rfl fun t _ => h t, Finset.sum_range_sub' (fun t => Θ (life^[t] x ∘ lmap s) u)]
  have h1 := abs_le.mp (hb (life^[0] x ∘ lmap s) u); have h2 := abs_le.mp (hb (life^[T] x ∘ lmap s) u)
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Any term that cancels over the images of each generation, plus a term in time bounded by `b`, sums to at least `-8 · 2b` times the area. -/
theorem sum_orbit_ge (f : Config → ℤ × ℤ → ℝ) (hf0 : ∀ y v n, ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n, f (y ∘ lmap s) u = 0)
    (Θ : Config → ℤ × ℤ → ℝ) (b : ℝ) (hb : ∀ y u, |Θ y u| ≤ b) (x : Config) (T : ℕ) (v : ℤ × ℤ) (n : ℕ) :
    -(8 * (2 * b * ((n : ℝ) * n))) ≤ ∑ t ∈ range T, ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n,
      (f (life^[t] x ∘ lmap s) u + timeObs Θ (life^[t] x ∘ lmap s) u) := by
  simp only [sum_add_distrib, hf0, zero_add]
  rw [Finset.sum_comm]
  have hs : ∀ s ∈ (Finset.univ : Finset (Bool × Bool × Bool)), -(2 * b * ((n : ℝ) * n)) ≤
      ∑ t ∈ range T, ∑ u ∈ _root_.box (lcorner s v n) n, timeObs Θ (life^[t] x ∘ lmap s) u := by
    intro s _
    rw [Finset.sum_comm]
    have h := Finset.sum_le_sum fun u (_ : u ∈ _root_.box (lcorner s v n) n) =>
      (abs_le.mp (abs_sum_timeObs_orbit Θ b hb T x s u)).1
    have hbox : ((_root_.box (lcorner s v n) n).card : ℝ) = (n : ℝ) * n := by
      unfold _root_.box; rw [Finset.card_product]; simp
    rw [Finset.sum_const, nsmul_eq_mul, hbox] at h
    linarith
  have h := Finset.sum_le_sum hs
  have hcard : (Fintype.card (Bool × Bool × Bool) : ℝ) = 8 := by simp
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at h
  linarith

/-! ### From one inequality a step -/

/-- **Density of every orbit from one inequality a step**: `density_of_steps` without a period. -/
theorem orbit_of_steps (c : Config → ℤ × ℤ → ℝ) (E : ℝ)
    (hc : ∀ (x : Config) (T : ℕ) (v : ℤ × ℤ) (n : ℕ), -(8 * (E * ((n : ℝ) * n))) ≤
      ∑ t ∈ range T, ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n, c (life^[t] x ∘ lmap s) u)
    (η B M : ℝ) (n0 : ℕ)
    (U h : Config → ℤ → ℤ → ℕ → ℝ) (hU : ∀ y a i n, |U y a i n| ≤ n * B) (hh : ∀ y a i n, |h y a i n| ≤ M)
    (hf : ∀ y u, (StripBound.excess y u : ℝ) + c y u ≤ B)
    (hstep : ∀ y a i (n : ℕ), n0 ≤ n →
      (StripBound.excess y (a + n, i) : ℝ) + c y (a + n, i) - η ≤
        (U y a (i + 1) (n + 1) - U y a (i + 1) n) - (U y a i (n + 1) - U y a i n) + (h y a i n - h y a i (n + 1))) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ (x : Config) (T : ℕ), 0 < T → ∀ v : ℤ × ℤ,
      phaseAvgDensity x T v n ≤ 1 / 2 + η / 2 + (E + 1) / (2 * T) + ε := by
  intro ε hε
  have hB : 0 ≤ B := by
    have := le_trans (abs_nonneg _) (hU (fun _ => false) 0 0 1); simpa using this
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hh (fun _ => false) 0 0 0)
  set C : ℝ := n0 * (2 * B) + 2 * M + n0 * (B + |η|) with hC
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨w, hw⟩ := exists_nat_gt (C / ε)
  set W : ℕ := w + n0 + 1 with hW
  have hWpos : (0 : ℝ) < W := by rw [hW]; positivity
  have hWw : (w : ℝ) ≤ W := by rw [hW]; push_cast; linarith [(Nat.cast_nonneg n0 : (0 : ℝ) ≤ n0)]
  obtain ⟨N, hN⟩ := orbit_of_timed_strips c E hc W (by omega) (C + η * W) (W * B) B hB hf
    (fun y a i => U y a i W) (fun y a i => hU _ a i W)
    (fun y a i => by
      rw [sum_Ico_range (fun j => (StripBound.excess y (j, i) : ℝ) + c y (j, i)) a W]
      have hs := sum_steps (fun n => (StripBound.excess y (a + (n : ℤ), i) : ℝ) + c y (a + (n : ℤ), i))
        (fun n => U y a (i + 1) n - U y a i n - h y a i n) η B n0 (fun n => hf y _)
        (fun n hn => by have := hstep y a i n hn; linarith) W (by omega)
      refine hs.trans ?_
      have u1 := abs_le.mp (hU y a (i + 1) n0); have u2 := abs_le.mp (hU y a i n0)
      have h1 := abs_le.mp (hh y a i n0); have h2 := abs_le.mp (hh y a i W)
      have e : (n0 : ℝ) * (B - η) ≤ n0 * (B + |η|) :=
        mul_le_mul_of_nonneg_left (by linarith [neg_abs_le η]) (Nat.cast_nonneg _)
      rw [hC]
      linarith [u1.1, u1.2, u2.1, u2.2, h1.1, h1.2, h2.1, h2.2])
    (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn x T hT v => (hN n hn x T hT v).trans ?_⟩
  have hsplit : (C + η * W) / (2 * (W : ℝ)) = C / (2 * W) + η / 2 := by field_simp
  have hsmall : C / (2 * (W : ℝ)) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp hw
    nlinarith
  rw [hsplit]
  linarith

/-- The same with the coupling of any observables and a term in time, the form of the marked programme. -/
theorem orbit_of_step_bounds (K : Bool → Config → ℤ × ℤ → ℝ) (Θ : Config → ℤ × ℤ → ℝ) (b : ℝ) (hb : ∀ y u, |Θ y u| ≤ b)
    (η B M : ℝ) (n0 : ℕ)
    (U h : Config → ℤ → ℤ → ℕ → ℝ) (hU : ∀ y a i n, |U y a i n| ≤ n * B) (hh : ∀ y a i n, |h y a i n| ≤ M)
    (hf : ∀ y u, (StripBound.excess y u : ℝ) + markedAt K Θ y u ≤ B)
    (hstep : ∀ y a i (n : ℕ), n0 ≤ n →
      (StripBound.excess y (a + n, i) : ℝ) + markedAt K Θ y (a + n, i) - η ≤
        (U y a (i + 1) (n + 1) - U y a (i + 1) n) - (U y a i (n + 1) - U y a i n) + (h y a i n - h y a i (n + 1))) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ (x : Config) (T : ℕ), 0 < T → ∀ v : ℤ × ℤ,
      phaseAvgDensity x T v n ≤ 1 / 2 + η / 2 + (2 * b + 1) / (2 * T) + ε :=
  orbit_of_steps (markedAt K Θ) (2 * b) (sum_orbit_ge (cplObs K) (fun y v n => sum_cplObs_images y K v n) Θ b hb)
    η B M n0 U h hU hh hf hstep

/-! ### From a numbered certificate with a wide tie -/

namespace TabCert2W

/-- The two ties of a numbered certificate as one observable. -/
noncomputable def tieObs (T : TabCert2W) (Ψ : ℕ × ℕ × ℕ → ℤ) (y : Config) (u : ℤ × ℤ) : ℝ :=
  (Ψ (B3 y u) : ℝ) / T.D + (T.Θ (blockW T.m y u).1 (blockW T.m y u).2 : ℝ) / T.D

theorem timeObs_tieObs (T : TabCert2W) (Ψ : ℕ × ℕ × ℕ → ℤ) (y : Config) (u : ℤ × ℤ) :
    timeObs (T.tieObs Ψ) y u = timeAt (fun q => (Ψ q : ℝ) / T.D) y u + timeW T y u := by
  unfold timeObs tieObs timeAt timeW; ring

/-- **The density of every orbit from a certificate with a tie on `3 × (m + 1)` blocks**: the hypotheses of `density_timedW` and a bound
`b` for the two ties, without a period.  The density in a large box, averaged over the generations `0, …, S - 1` of any configuration, is
at most `1/2 + η/2 + (4b + 1)/(2S) + ε`. -/
theorem orbit_timedW (T : TabCert2W) (hD : 0 < T.D) (hE : EdgesX T.cert T.tau) (hS : Sound T.vlist T.step)
    {K : ℕ} (hK : 0 < K) (hH : TabCert2.UpTo (T.histOK K) K)
    (G : Bool → ℕ × ℕ × ℕ → ℤ) (Ψ : ℕ × ℕ × ℕ → ℤ) (hcpl : ∀ a < 64, T.cplRowT G Ψ a = true)
    (hcov : ∀ a < 64, coverRow T.vlist a = true)
    (cmax : ℤ) (hcm : T.cplMaxOK cmax = true) (B : ℝ) (hφ : ∀ k g, |(T.phi k g : ℝ)| ≤ B)
    (hψ : ∀ k, |(T.psi k : ℝ)| ≤ B) (hΘ : ∀ q c, |(T.Θ q c : ℝ)| ≤ B)
    (b : ℝ) (hbΘ : ∀ q c, |(T.Θ q c : ℝ)| ≤ b * T.D) (hbΨ : ∀ q, |(Ψ q : ℝ)| ≤ b * T.D) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ (x : Config) (S : ℕ), 0 < S → ∀ v : ℤ × ℤ,
      phaseAvgDensity x S v n ≤ 1 / 2 + (T.eta : ℝ) / (2 * T.D) + (4 * b + 1) / (2 * S) + ε := by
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
  have hzero : ∀ (x : Config) (S : ℕ) (v : ℤ × ℤ) (n : ℕ), -(8 * (4 * b * ((n : ℝ) * n))) ≤
      ∑ t ∈ range S, ∑ s : Bool × Bool × Bool, ∑ u ∈ _root_.box (lcorner s v n) n,
        (T.cAt G Ψ (life^[t] x ∘ lmap s) u + timeW T (life^[t] x ∘ lmap s) u) := by
    intro x S v n
    have hq : ∀ z : ℤ, |(z : ℝ)| ≤ b * T.D → |(z : ℝ) / T.D| ≤ b := by
      intro z hz
      rw [abs_div, abs_of_pos hD', div_le_iff₀ hD']; exact hz
    have hb : ∀ y u, |T.tieObs Ψ y u| ≤ 2 * b := by
      intro y u
      have h1 := abs_le.mp (hq _ (hbΨ (B3 y u))); have h2 := abs_le.mp (hq _ (hbΘ (blockW T.m y u).1 (blockW T.m y u).2))
      unfold tieObs
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have h := sum_orbit_ge (cplAt (fun b w => (G b w : ℝ) / T.D)) (fun y v n => sum_cpl_images y _ v n) (T.tieObs Ψ) (2 * b) hb x S v n
    have e : ∀ y u, T.cAt G Ψ y u + timeW T y u = cplAt (fun b w => (G b w : ℝ) / T.D) y u + timeObs (T.tieObs Ψ) y u := by
      intro y u; rw [timeObs_tieObs]; unfold TabCert2C.cAt; ring
    simp only [e]
    linarith
  obtain ⟨N, hN⟩ := orbit_of_timed_strips (fun y u => T.cAt G Ψ y u + timeW T y u) (4 * b) hzero (w + 1) (by omega)
    (Cr + ηr * (w + 1)) ((w + 3 + 1) * B) Bc hBc0 hf (fun y => T.potW y w)
    (fun y a i => by
      have := abs_pot_le T.cert.step T.cert.s0 T.cert.φ T.cert.ψ (fun n => pairCode y (a - 1 + n) i) (w + 3) B hBφ hBψ
      unfold TabCert2C.potW; push_cast at this ⊢; linarith)
    (fun y a i => row_boundW hE hS hK hH G Ψ hcpl hBΘ _ (hwin _) w a i)
    (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn x S hS v => (hN n hn x S hS v).trans ?_⟩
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
