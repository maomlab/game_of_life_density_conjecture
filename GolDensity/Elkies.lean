import GolDensity.Assembly
import GolDensity.Certs.ElkiesData

/-!
# Milestone M1: Elkies' theorem and the still-life case

Elkies (arXiv:math/9905194) proved that a set `S ⊆ ℤ²` in which every element has at most
three neighbours in `S` has upper density at most `1/2`.  His proof is a Voronoi-cell
argument with a long case analysis.  Here the theorem follows from a *local weighting
certificate on the 3×3 window* (found by linear programming, `search/elkies_cert.py`),
checked by the kernel with the verified checker `Cert.check`.
-/

theorem elkiesCert_check : elkiesCert.check = true := by decide +kernel

theorem elkiesCert_deg : elkiesCert.cons.all (fun K => K.kind == .deg 3) = true := by
  decide +kernel

/-- **Elkies' theorem** (in the uniform upper-Banach-density form). -/
theorem elkies_density (x : Config)
    (hx : ∀ v, x v = true → liveNeighbors x v ≤ 3) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      (liveCount x (box v n) : ℝ) / (n : ℝ) ^ 2 ≤ 1 / 2 + ε := by
  have h := Cert.static_density_le elkiesCert (Cert.valid_of_check elkiesCert_check)
    (Cert.sound_of_check elkiesCert_check) 3 elkiesCert_deg x hx
  have hc : (elkiesCert.c : ℝ) / elkiesCert.den = 1 / 2 := by norm_num [elkiesCert]
  simpa only [hc] using h

/-- In a still life every live cell has at most three live neighbours. -/
theorem stillLife_deg (x : Config) (hx : life x = x) (v : ℤ × ℤ) (hv : x v = true) :
    liveNeighbors x v ≤ 3 := by
  have h := congrFun hx v
  rw [life_apply, hv] at h
  simp only [lifeRule, if_true, Bool.or_eq_true, beq_iff_eq] at h
  omega

/-- **The case `p = 1` of `oscillator_density`** (still lifes), as a corollary of Elkies'
theorem. -/
theorem oscillator_density_one (x : Config) (hx : life^[1] x = x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ,
      phaseAvgDensity x 1 v n ≤ 1 / 2 + ε := by
  have hx' : life x = x := by simpa using hx
  intro ε hε
  obtain ⟨N, hN⟩ := elkies_density x (stillLife_deg x hx') ε hε
  refine ⟨N, fun n hn v => ?_⟩
  have := hN n hn v
  unfold phaseAvgDensity
  simpa using this
