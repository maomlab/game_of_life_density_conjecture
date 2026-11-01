import GolDensity.Cylinder
import GolDensity.Twisted

/-!
# Oscillators with a short period vector

Collects the cylinder (`GolDensity/Cylinder.lean`) and twisted (`GolDensity/Twisted.lean`)
certificates into one statement: the oscillator density conjecture holds, for every time period,
for every oscillator that is invariant under a nonzero translation `s` of length at most `4`
(`|s|² ≤ 16`).  Invariance under `s` and under `-s` are the same condition (`DensBound.neg`), so
the 24 certificates for the vectors up to sign suffice.
-/

/-- Every oscillator invariant under the translation `s` has density at most `c`. -/
def DensBound (s : ℤ × ℤ) (c : ℝ) : Prop :=
  ∀ p : ℕ, 0 < p → ∀ x : Config, life^[p] x = x → (∀ w, x (w + s) = x w) →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x p v n ≤ c + ε

theorem DensBound.mono {s : ℤ × ℤ} {c c' : ℝ} (h : DensBound s c) (hc : c ≤ c') :
    DensBound s c' := by
  intro p hp x hx hsx ε hε
  obtain ⟨N, hN⟩ := h p hp x hx hsx ε hε
  exact ⟨N, fun n hn v => (hN n hn v).trans (by linarith)⟩

theorem DensBound.neg {s : ℤ × ℤ} {c : ℝ} (h : DensBound s c) : DensBound (-s) c := by
  intro p hp x hx hsx
  refine h p hp x hx fun w => ?_
  have := hsx (w + s)
  rw [add_neg_cancel_right] at this
  exact this.symm

/-- **The conjecture for oscillators with a period vector of length at most `4`.**  Every
oscillator invariant under a nonzero translation `s` with `s.1² + s.2² ≤ 16` has density at most
`1/2`.  (For `s = (±1, ±1)` the sharp value is `3/8`: `diagonal_oscillator_density_sup`.) -/
theorem oscillator_density_le_half_of_short_period (s : ℤ × ℤ) (hs : s ≠ 0)
    (h16 : s.1 ^ 2 + s.2 ^ 2 ≤ 16) : DensBound s (1 / 2) := by
  obtain ⟨a, b⟩ := s
  simp only at h16
  have ha : -4 ≤ a ∧ a ≤ 4 := by constructor <;> nlinarith [sq_nonneg b, sq_nonneg (a + 5), sq_nonneg (a - 5)]
  have hb : -4 ≤ b ∧ b ≤ 4 := by constructor <;> nlinarith [sq_nonneg a, sq_nonneg (b + 5), sq_nonneg (b - 5)]
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  have q11 : DensBound (1, 1) (1 / 2) :=
    DensBound.mono oscillator_density_le_of_period_1x1 (by norm_num)
  have q1m1 : DensBound (1, -1) (1 / 2) :=
    DensBound.mono oscillator_density_le_of_period_1xm1 (by norm_num)
  have h1 : DensBound (1, 0) (1 / 2) := oscillator_density_le_half_of_period_h1
  have h2 : DensBound (2, 0) (1 / 2) := oscillator_density_le_half_of_period_h2
  have h3 : DensBound (3, 0) (1 / 2) := oscillator_density_le_half_of_period_h3
  have h4 : DensBound (4, 0) (1 / 2) := oscillator_density_le_half_of_period_h4
  have v1 : DensBound (0, 1) (1 / 2) := oscillator_density_le_half_of_period_v1
  have v2 : DensBound (0, 2) (1 / 2) := oscillator_density_le_half_of_period_v2
  have v3 : DensBound (0, 3) (1 / 2) := oscillator_density_le_half_of_period_v3
  have v4 : DensBound (0, 4) (1 / 2) := oscillator_density_le_half_of_period_v4
  have t12 : DensBound (1, 2) (1 / 2) := oscillator_density_le_of_period_1x2
  have t21 : DensBound (2, 1) (1 / 2) := oscillator_density_le_of_period_2x1
  have t1m2 : DensBound (1, -2) (1 / 2) := oscillator_density_le_of_period_1xm2
  have t2m1 : DensBound (2, -1) (1 / 2) := oscillator_density_le_of_period_2xm1
  have t22 : DensBound (2, 2) (1 / 2) := oscillator_density_le_of_period_2x2
  have t2m2 : DensBound (2, -2) (1 / 2) := oscillator_density_le_of_period_2xm2
  have t13 : DensBound (1, 3) (1 / 2) := oscillator_density_le_of_period_1x3
  have t31 : DensBound (3, 1) (1 / 2) := oscillator_density_le_of_period_3x1
  have t1m3 : DensBound (1, -3) (1 / 2) := oscillator_density_le_of_period_1xm3
  have t3m1 : DensBound (3, -1) (1 / 2) := oscillator_density_le_of_period_3xm1
  have t23 : DensBound (2, 3) (1 / 2) := oscillator_density_le_of_period_2x3
  have t32 : DensBound (3, 2) (1 / 2) := oscillator_density_le_of_period_3x2
  have t2m3 : DensBound (2, -3) (1 / 2) := oscillator_density_le_of_period_2xm3
  have t3m2 : DensBound (3, -2) (1 / 2) := oscillator_density_le_of_period_3xm2
  interval_cases a <;> interval_cases b <;>
    first
    | exact absurd rfl hs
    | (norm_num at h16; done)
    | exact q11 | exact q1m1 | exact h1 | exact h2 | exact h3 | exact h4 | exact v1 | exact v2
    | exact v3 | exact v4
    | exact t12 | exact t21 | exact t1m2 | exact t2m1 | exact t22 | exact t2m2
    | exact t13 | exact t31 | exact t1m3 | exact t3m1 | exact t23 | exact t32 | exact t2m3
    | exact t3m2
    | exact q11.neg | exact q1m1.neg | exact h1.neg | exact h2.neg | exact h3.neg | exact h4.neg
    | exact v1.neg | exact v4.neg
    | exact v2.neg | exact v3.neg | exact t12.neg | exact t21.neg | exact t1m2.neg
    | exact t2m1.neg | exact t22.neg | exact t2m2.neg | exact t13.neg | exact t31.neg
    | exact t1m3.neg | exact t3m1.neg | exact t23.neg | exact t32.neg | exact t2m3.neg
    | exact t3m2.neg
