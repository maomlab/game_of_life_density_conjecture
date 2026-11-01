import GolDensity.Basic

/-!
# Abstract telescoping soundness (Milestone M2, part 1)

A space-time point is `(i, j, t) : ℤ × ℤ × ℤ`.  We prove, once and for all, that a pointwise
inequality of the form

  `f u + ∑ k, (G k (u + d k) - G k u) ≤ c`      for all `u`,

with bounded `G k` that are `p`-periodic in time, implies that the sum of `f` over
`box v n × [0, p)` is at most `c * p * n^2 + K * n * p`, where `K` only depends on the bounds
and on the spatial lengths of the vectors `d k`.  The `G k` terms telescope along spatial lines
and cancel exactly along the time cycle.
-/

open Finset

/-- Space-time points `(i, j, t)`. -/
abbrev Pt := ℤ × ℤ × ℤ

/-- Sums of a `p`-periodic function over a full period are shift invariant. -/
theorem sum_range_periodic_shift (g : ℤ → ℝ) (p : ℕ) (hg : ∀ t, g (t + p) = g t) (s : ℤ) :
    ∑ t ∈ range p, g (t + s) = ∑ t ∈ range p, g t := by
  have step : ∀ s : ℤ, ∑ t ∈ range p, g (t + (s + 1)) = ∑ t ∈ range p, g (t + s) := by
    intro s
    have h1 := Finset.sum_range_succ' (fun t : ℕ => g ((t : ℤ) + s)) p
    have h2 := Finset.sum_range_succ (fun t : ℕ => g ((t : ℤ) + s)) p
    have h3 : g ((p : ℤ) + s) = g s := by rw [add_comm]; exact hg s
    simp only [Nat.cast_zero, zero_add, Nat.cast_succ] at h1
    have h4 : ∑ t ∈ range p, g ((t : ℤ) + (s + 1)) = ∑ t ∈ range p, g ((t : ℤ) + 1 + s) := by
      refine Finset.sum_congr rfl (fun t _ => ?_); ring_nf
    rw [h4]; linarith
  induction s using Int.induction_on with
  | zero => simp
  | succ k ih => rw [step, ih]
  | pred k ih =>
    have := step (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at this
    rw [← this, ih]

/-- Shifting a window sum of a bounded function along a line changes it by at most
`2 M |a|`. -/
theorem sum_range_shift_bound (g : ℤ → ℝ) (M : ℝ) (hg : ∀ t, |g t| ≤ M) (c : ℤ) (n : ℕ)
    (a : ℤ) :
    |∑ i ∈ range n, g (c + i + a) - ∑ i ∈ range n, g (c + i)| ≤ 2 * M * |a| := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hg 0)
  have step : ∀ a : ℤ, ∑ i ∈ range n, g (c + i + (a + 1)) =
      ∑ i ∈ range n, g (c + i + a) + g (c + n + a) - g (c + a) := by
    intro a
    have h1 := Finset.sum_range_succ' (fun i : ℕ => g (c + (i : ℤ) + a)) n
    have h2 := Finset.sum_range_succ (fun i : ℕ => g (c + (i : ℤ) + a)) n
    simp only [Nat.cast_zero, add_zero, Nat.cast_succ] at h1
    have h4 : ∑ i ∈ range n, g (c + (i : ℤ) + (a + 1)) = ∑ i ∈ range n, g (c + ((i : ℤ) + 1) + a) := by
      refine Finset.sum_congr rfl (fun t _ => ?_); ring_nf
    rw [h4]; linarith
  induction a using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [step]
    have e1 := hg (c + n + k); have e2 := hg (c + k)
    have hk : |((k : ℤ) + 1 : ℤ)| = (k : ℝ) + 1 := by
      rw [abs_of_nonneg (by positivity)]; push_cast; ring
    have hk' : |((k : ℤ) : ℤ)| = (k : ℝ) := by rw [abs_of_nonneg (by positivity)]; push_cast; ring
    rw [Int.cast_abs] at ih hk hk' ⊢
    rw [hk]; rw [hk'] at ih
    calc _ = |(∑ i ∈ range n, g (c + i + k) - ∑ i ∈ range n, g (c + i)) +
              (g (c + n + k) - g (c + k))| := by congr 1; ring
      _ ≤ |∑ i ∈ range n, g (c + i + k) - ∑ i ∈ range n, g (c + i)| +
              |g (c + n + k) - g (c + k)| := abs_add_le _ _
      _ ≤ 2 * M * k + (|g (c + n + k)| + |g (c + k)|) := by
              gcongr; exact abs_sub _ _
      _ ≤ 2 * M * (k + 1) := by linarith
  | pred k ih =>
    have hs := step (-(k : ℤ) - 1)
    rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at hs
    have e1 := hg (c + n + (-(k : ℤ) - 1)); have e2 := hg (c + (-(k : ℤ) - 1))
    have hk : |(-(k : ℤ) - 1 : ℤ)| = (k : ℝ) + 1 := by
      rw [abs_of_nonpos (by omega)]; push_cast; ring
    have hk' : |(-(k : ℤ) : ℤ)| = (k : ℝ) := by
      rw [abs_neg, abs_of_nonneg (by positivity)]; push_cast; ring
    rw [Int.cast_abs] at ih hk hk' ⊢
    rw [hk]; rw [hk'] at ih
    calc _ = |(∑ i ∈ range n, g (c + i + -(k : ℤ)) - ∑ i ∈ range n, g (c + i)) -
              (g (c + n + (-(k : ℤ) - 1)) - g (c + (-(k : ℤ) - 1)))| := by
              rw [hs]; congr 1; ring
      _ ≤ |∑ i ∈ range n, g (c + i + -(k : ℤ)) - ∑ i ∈ range n, g (c + i)| +
              |g (c + n + (-(k : ℤ) - 1)) - g (c + (-(k : ℤ) - 1))| := abs_sub _ _
      _ ≤ 2 * M * k + (|g (c + n + (-(k : ℤ) - 1))| + |g (c + (-(k : ℤ) - 1))|) := by
              gcongr; exact abs_sub _ _
      _ ≤ 2 * M * (k + 1) := by linarith

/-- The telescoping sum of a bounded, time-periodic `G` over `box v n × [0, p)` along a vector
`d` is bounded below by `-2 M (|d₁| + |d₂|) n p`. -/
theorem box_telescope_bound (G : Pt → ℝ) (M : ℝ) (hG : ∀ u, |G u| ≤ M) (p : ℕ)
    (hper : ∀ i j t, G (i, j, t + p) = G (i, j, t)) (d : Pt) (v : ℤ × ℤ) (n : ℕ) :
    -(2 * M * (|d.1| + |d.2.1|) * n * p) ≤
      ∑ t ∈ range p, ∑ i ∈ range n, ∑ j ∈ range n,
        (G ((v.1 + i, v.2 + j, (t : ℤ)) + d) - G (v.1 + i, v.2 + j, (t : ℤ))) := by
  obtain ⟨a, b, s⟩ := d
  simp only [Prod.mk_add_mk]
  -- split each summand into a time part, an x part and a y part
  have split : ∀ t : ℕ, ∀ i j : ℕ,
      G (v.1 + i + a, v.2 + j + b, (t : ℤ) + s) - G (v.1 + i, v.2 + j, (t : ℤ)) =
        (G (v.1 + i + a, v.2 + j + b, (t : ℤ) + s) - G (v.1 + i + a, v.2 + j + b, (t : ℤ))) +
        (G (v.1 + i + a, v.2 + j + b, (t : ℤ)) - G (v.1 + i, v.2 + j + b, (t : ℤ))) +
        (G (v.1 + i, v.2 + j + b, (t : ℤ)) - G (v.1 + i, v.2 + j, (t : ℤ))) := by
    intros; ring
  simp only [split, Finset.sum_add_distrib]
  -- time part vanishes
  have htime : ∑ t ∈ range p, ∑ i ∈ range n, ∑ j ∈ range n,
      (G (v.1 + i + a, v.2 + j + b, (t : ℤ) + s) - G (v.1 + i + a, v.2 + j + b, (t : ℤ))) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact sum_range_periodic_shift (fun t => G (v.1 + i + a, v.2 + j + b, t)) p
      (fun t => hper _ _ t) s
  -- x part
  have hx : -(2 * M * |(a : ℝ)| * n * p) ≤ ∑ t ∈ range p, ∑ i ∈ range n, ∑ j ∈ range n,
      (G (v.1 + i + a, v.2 + j + b, (t : ℤ)) - G (v.1 + i, v.2 + j + b, (t : ℤ))) := by
    have : ∀ t : ℕ, ∀ j : ℕ, -(2 * M * |(a : ℝ)|) ≤ ∑ i ∈ range n,
        (G (v.1 + i + a, v.2 + j + b, (t : ℤ)) - G (v.1 + i, v.2 + j + b, (t : ℤ))) := by
      intro t j
      have := sum_range_shift_bound (fun z => G (z, v.2 + j + b, (t : ℤ))) M (fun _ => hG _) v.1 n a
      rw [Finset.sum_sub_distrib]
      rw [Int.cast_abs] at this
      exact (abs_le.mp this).1
    calc -(2 * M * |(a : ℝ)| * n * p)
        = ∑ t ∈ range p, ∑ j ∈ range n, -(2 * M * |(a : ℝ)|) := by
          simp only [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ t ∈ range p, ∑ j ∈ range n, ∑ i ∈ range n,
          (G (v.1 + i + a, v.2 + j + b, (t : ℤ)) - G (v.1 + i, v.2 + j + b, (t : ℤ))) := by
          gcongr with t _ j _; exact this t j
      _ = _ := by
          refine Finset.sum_congr rfl (fun t _ => ?_); rw [Finset.sum_comm]
  -- y part
  have hy : -(2 * M * |(b : ℝ)| * n * p) ≤ ∑ t ∈ range p, ∑ i ∈ range n, ∑ j ∈ range n,
      (G (v.1 + i, v.2 + j + b, (t : ℤ)) - G (v.1 + i, v.2 + j, (t : ℤ))) := by
    have : ∀ t : ℕ, ∀ i : ℕ, -(2 * M * |(b : ℝ)|) ≤ ∑ j ∈ range n,
        (G (v.1 + i, v.2 + j + b, (t : ℤ)) - G (v.1 + i, v.2 + j, (t : ℤ))) := by
      intro t i
      have := sum_range_shift_bound (fun z => G (v.1 + i, z, (t : ℤ))) M (fun _ => hG _) v.2 n b
      rw [Finset.sum_sub_distrib]
      rw [Int.cast_abs] at this
      exact (abs_le.mp this).1
    calc -(2 * M * |(b : ℝ)| * n * p)
        = ∑ t ∈ range p, ∑ i ∈ range n, -(2 * M * |(b : ℝ)|) := by
          simp only [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ _ := by gcongr with t _ i _; exact this t i
  rw [htime]
  push_cast
  nlinarith [hx, hy]

/-- **Abstract soundness.**  A pointwise telescoping inequality with bounded, time-periodic
correction terms bounds the space-time sum of `f` over `box v n × [0, p)`. -/
theorem abstract_sound {ι : Type*} (s : Finset ι) (d : ι → Pt) (G : ι → Pt → ℝ) (M : ι → ℝ)
    (hM : ∀ k ∈ s, ∀ u, |G k u| ≤ M k) (p : ℕ)
    (hper : ∀ k ∈ s, ∀ i j t, G k (i, j, t + p) = G k (i, j, t))
    (f : Pt → ℝ) (c : ℝ) (hloc : ∀ u, f u + ∑ k ∈ s, (G k (u + d k) - G k u) ≤ c)
    (v : ℤ × ℤ) (n : ℕ) :
    ∑ t ∈ range p, ∑ i ∈ range n, ∑ j ∈ range n, f (v.1 + i, v.2 + j, t)
      ≤ c * p * n ^ 2 + (∑ k ∈ s, 2 * M k * (|((d k).1 : ℝ)| + |((d k).2.1 : ℝ)|)) * n * p := by
  have hsum : ∑ t ∈ range p, ∑ i ∈ range n, ∑ j ∈ range n,
      (f (v.1 + i, v.2 + j, t) + ∑ k ∈ s, (G k ((v.1 + i, v.2 + j, (t : ℤ)) + d k) -
        G k (v.1 + i, v.2 + j, (t : ℤ)))) ≤ c * p * n ^ 2 := by
    calc _ ≤ ∑ t ∈ range p, ∑ i ∈ range n, ∑ j ∈ range n, c := by
          gcongr with t _ i _ j _; exact hloc _
      _ = c * p * n ^ 2 := by simp only [sum_const, card_range, nsmul_eq_mul]; ring
  simp only [Finset.sum_add_distrib] at hsum
  have hterms : -((∑ k ∈ s, 2 * M k * (|((d k).1 : ℝ)| + |((d k).2.1 : ℝ)|)) * n * p) ≤
      ∑ t ∈ range p, ∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ s,
        (G k ((v.1 + i, v.2 + j, (t : ℤ)) + d k) - G k (v.1 + i, v.2 + j, (t : ℤ))) := by
    set F : ι → ℕ → ℕ → ℕ → ℝ := fun k t i j =>
      G k ((v.1 + i, v.2 + j, (t : ℤ)) + d k) - G k (v.1 + i, v.2 + j, (t : ℤ)) with hF
    have hswap : ∑ t ∈ range p, ∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ s, F k t i j =
        ∑ k ∈ s, ∑ t ∈ range p, ∑ i ∈ range n, ∑ j ∈ range n, F k t i j := by
      calc _ = ∑ t ∈ range p, ∑ i ∈ range n, ∑ k ∈ s, ∑ j ∈ range n, F k t i j :=
            Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun i _ => Finset.sum_comm))
        _ = ∑ t ∈ range p, ∑ k ∈ s, ∑ i ∈ range n, ∑ j ∈ range n, F k t i j :=
            Finset.sum_congr rfl (fun t _ => Finset.sum_comm)
        _ = _ := Finset.sum_comm
    rw [hswap, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    gcongr with k hk
    have := box_telescope_bound (G k) (M k) (hM k hk) p (hper k hk) (d k) v n
    simpa only [Int.cast_abs, hF] using this
  linarith
