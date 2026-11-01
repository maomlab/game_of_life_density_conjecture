import GolDensity.Basic

/-!
# Thin windows are exact for period 2

The period-2 relaxation on the pair window of `3` columns and `n + 1` rows is the linear program
`c2thin n`: maximize the density at the bottom cell of the middle column over probability
vectors `p` on window patterns (a pattern is a column triple, each cell in both phases) that are
supported on patterns obeying the rule in the middle column, from each phase to the other, and
whose two-column and `n`-row marginals are consistent under shifts.

`cstar2` is the largest density `∫ (A 0 + B 0)/2 dμ` of a shift-invariant probability measure `μ`
on pairs `(A, B)` with `life A = B` and `life B = A`, i.e. on period-2 orbits.

Main results:
* `c2thin_antitone`: `c2thin (n + 1) ≤ c2thin n`;
* `cstar2_le_c2thin`: `cstar2 ≤ c2thin n`;
* `tendsto_c2thin`: `c2thin n → cstar2`.

Proof of the upper bound: a near-optimal `p` is glued side by side into a box of
`(L + 2) × (L + 2)` cells by a finite Markov chain whose states are columns; the resulting
configurations are averaged over the `L²` interior translations, and a cluster point of these
measures (the space of probability measures on the compact configuration space is compact) is
shift-invariant, supported on period-2 orbits and has the limiting density.
-/

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

noncomputable section

namespace Thin

/-! ## The linear program on thin windows -/

/-- A column of the window: `k` cells, each in the two phases. -/
abbrev Col (k : ℕ) := Fin k → Bool × Bool

/-- A pattern of the thin window: left, middle and right column. -/
abbrev Pat (k : ℕ) := Col k × Col k × Col k

/-- The value of a cell, averaged over the two phases. -/
def cellVal (x : Bool × Bool) : ℝ := ((bit x.1 : ℝ) + bit x.2) / 2

theorem cellVal_nonneg (x : Bool × Bool) : 0 ≤ cellVal x := by
  unfold cellVal bit; split_ifs <;> norm_num

theorem cellVal_le_one (x : Bool × Bool) : cellVal x ≤ 1 := by
  unfold cellVal bit; split_ifs <;> norm_num

/-- Live neighbours, in the phase selected by `f`, of the middle cell of row `r + 1`. -/
def nbr (f : Bool × Bool → Bool) {k : ℕ} (P : Pat k) (r : ℕ) (h : r + 2 < k) : ℕ :=
  bit (f (P.1 ⟨r, by omega⟩)) + bit (f (P.1 ⟨r + 1, by omega⟩)) + bit (f (P.1 ⟨r + 2, h⟩)) +
  bit (f (P.2.1 ⟨r, by omega⟩)) + bit (f (P.2.1 ⟨r + 2, h⟩)) +
  bit (f (P.2.2 ⟨r, by omega⟩)) + bit (f (P.2.2 ⟨r + 1, by omega⟩)) + bit (f (P.2.2 ⟨r + 2, h⟩))

/-- Admissible patterns: the middle column obeys the rule, from each phase to the other, at
every row whose neighbours lie in the window. -/
def Adm {k : ℕ} (P : Pat k) : Prop :=
  ∀ r (h : r + 2 < k),
    (P.2.1 ⟨r + 1, by omega⟩).2 = lifeRule (P.2.1 ⟨r + 1, by omega⟩).1 (nbr Prod.fst P r h) ∧
    (P.2.1 ⟨r + 1, by omega⟩).1 = lifeRule (P.2.1 ⟨r + 1, by omega⟩).2 (nbr Prod.snd P r h)

/-- The lowest `n` rows of a pattern with `n + 1` rows. -/
def lowerP {n : ℕ} (P : Pat (n + 1)) : Pat n :=
  (fun i => P.1 i.castSucc, fun i => P.2.1 i.castSucc, fun i => P.2.2 i.castSucc)

/-- The highest `n` rows of a pattern with `n + 1` rows. -/
def upperP {n : ℕ} (P : Pat (n + 1)) : Pat n :=
  (fun i => P.1 i.succ, fun i => P.2.1 i.succ, fun i => P.2.2 i.succ)

/-- Feasible points of the LP on the `3 × (n + 1)` pair window: probability vectors on patterns,
supported on admissible patterns, with equal laws of the left and right two-column strips (`hcons`)
and of the lowest and highest `n` rows (`vcons`). -/
structure Feasible (n : ℕ) (p : Pat (n + 1) → ℝ) : Prop where
  nonneg : ∀ P, 0 ≤ p P
  total : ∑ P, p P = 1
  adm : ∀ P, p P ≠ 0 → Adm P
  hcons : ∀ a b, ∑ c, p (a, b, c) = ∑ c, p (c, a, b)
  vcons : ∀ Q : Pat n,
    ∑ P, (if lowerP P = Q then p P else 0) = ∑ P, (if upperP P = Q then p P else 0)

/-- The objective: the density, averaged over the two phases, at the bottom cell of the middle
column. -/
def obj {n : ℕ} (p : Pat (n + 1) → ℝ) : ℝ := ∑ P, p P * cellVal (P.2.1 0)

/-- **The LP value of the `3 × (n + 1)` pair window.** -/
noncomputable def c2thin (n : ℕ) : ℝ := sSup (obj '' {p | Feasible n p})

theorem obj_le_one {n : ℕ} {p : Pat (n + 1) → ℝ} (hp : Feasible n p) : obj p ≤ 1 := by
  calc obj p ≤ ∑ P, p P * 1 :=
        Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_left (cellVal_le_one _) (hp.nonneg P)
    _ = 1 := by simp [hp.total]

theorem obj_nonneg {n : ℕ} {p : Pat (n + 1) → ℝ} (hp : Feasible n p) : 0 ≤ obj p :=
  Finset.sum_nonneg fun P _ => mul_nonneg (hp.nonneg P) (cellVal_nonneg _)

/-- The all-dead pattern. -/
def zeroP (k : ℕ) : Pat k := (fun _ => (false, false), fun _ => (false, false), fun _ => (false, false))

theorem adm_zeroP (k : ℕ) : Adm (zeroP k) := by
  intro r h; simp [zeroP, nbr, bit, lifeRule]

theorem feasible_zero (n : ℕ) : Feasible n (fun P => if P = zeroP (n + 1) then 1 else 0) where
  nonneg P := by split_ifs <;> norm_num
  total := by simp
  adm P hP := by
    split_ifs at hP with h
    · exact h ▸ adm_zeroP _
    · exact absurd rfl hP
  hcons a b := by
    simp only [zeroP, Prod.mk.injEq]
    by_cases ha : a = fun _ => (false, false) <;> by_cases hb : b = fun _ => (false, false) <;>
      simp [ha, hb]
  vcons Q := by
    have h1 : lowerP (zeroP (n + 1)) = zeroP n := rfl
    have h2 : upperP (zeroP (n + 1)) = zeroP n := rfl
    have e : ∀ g : Pat (n + 1) → Pat n, g (zeroP (n + 1)) = zeroP n →
        ∑ P, (if g P = Q then (if P = zeroP (n + 1) then (1 : ℝ) else 0) else 0) =
          if zeroP n = Q then 1 else 0 := by
      intro g hg
      rw [Finset.sum_eq_single (zeroP (n + 1))]
      · simp [hg]
      · intro P _ hP; simp [hP]
      · simp
    rw [e lowerP h1, e upperP h2]

theorem feasible_nonempty (n : ℕ) : (obj '' {p | Feasible n p}).Nonempty :=
  ⟨_, _, feasible_zero n, rfl⟩

theorem feasible_bddAbove (n : ℕ) : BddAbove (obj '' {p | Feasible n p}) :=
  ⟨1, by rintro _ ⟨p, hp, rfl⟩; exact obj_le_one hp⟩

theorem obj_le_c2thin {n : ℕ} {p : Pat (n + 1) → ℝ} (hp : Feasible n p) : obj p ≤ c2thin n :=
  le_csSup (feasible_bddAbove n) ⟨p, hp, rfl⟩

theorem c2thin_le_one (n : ℕ) : c2thin n ≤ 1 :=
  csSup_le (feasible_nonempty n) (by rintro _ ⟨p, hp, rfl⟩; exact obj_le_one hp)

theorem c2thin_nonneg (n : ℕ) : 0 ≤ c2thin n :=
  (obj_nonneg (feasible_zero n)).trans (obj_le_c2thin (feasible_zero n))

/-! ### Monotonicity: dropping the top row -/

section sums
variable {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq γ]

/-- Summing a function of `y` against the fibres of `g`. -/
theorem sum_mul_fiber (g : α → β) (p : α → ℝ) (f : β → ℝ) :
    ∑ y, f y * ∑ x, (if g x = y then p x else 0) = ∑ x, p x * f (g x) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (g x)]
  · simp [mul_comm]
  · intro y _ hy; simp [Ne.symm hy]
  · simp

/-- Fibres of a composite. -/
theorem sum_fiber_comp (g : α → β) (h : β → γ) (p : α → ℝ) (z : γ) :
    ∑ y, (if h y = z then ∑ x, (if g x = y then p x else 0) else 0) =
      ∑ x, (if h (g x) = z then p x else 0) := by
  have := sum_mul_fiber g p (fun y => if h y = z then (1 : ℝ) else 0)
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero] at this
  exact this

end sums

/-- The restriction of a pseudo-measure on `n + 2` rows to its lowest `n + 1` rows. -/
def restrict {n : ℕ} (p : Pat (n + 2) → ℝ) (Q : Pat (n + 1)) : ℝ :=
  ∑ P, if lowerP P = Q then p P else 0

theorem lowerP_upperP {n : ℕ} (P : Pat (n + 2)) : lowerP (upperP P) = upperP (lowerP P) := by
  simp only [lowerP, upperP, Fin.succ_castSucc]

theorem adm_lowerP {n : ℕ} {P : Pat (n + 2)} (h : Adm P) : Adm (lowerP P) := by
  intro r hr
  have := h r (by omega)
  simpa [lowerP, nbr, Fin.castSucc_mk] using this

theorem sum_ite_triple_left {k : ℕ} (T : Pat k) (v : ℝ) (a b : Col k) :
    ∑ c, (if T = (a, b, c) then v else 0) = if T.1 = a ∧ T.2.1 = b then v else 0 := by
  obtain ⟨x, y, z⟩ := T
  simp only [Prod.mk.injEq]
  by_cases h1 : x = a <;> by_cases h2 : y = b <;> simp [h1, h2]

theorem sum_ite_triple_right {k : ℕ} (T : Pat k) (v : ℝ) (a b : Col k) :
    ∑ c, (if T = (c, a, b) then v else 0) = if T.2.1 = a ∧ T.2.2 = b then v else 0 := by
  obtain ⟨x, y, z⟩ := T
  simp only [Prod.mk.injEq]
  by_cases h1 : y = a <;> by_cases h2 : z = b <;> simp [h1, h2]

/-- Two-column marginals of a pseudo-measure, written over the whole pattern. -/
theorem sum_restrict_left {n : ℕ} (p : Pat (n + 2) → ℝ) (a b : Col (n + 1)) :
    ∑ c, restrict p (a, b, c) =
      ∑ P : Pat (n + 2), if (lowerP P).1 = a ∧ (lowerP P).2.1 = b then p P else 0 := by
  unfold restrict
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun P _ => sum_ite_triple_left _ _ _ _

theorem sum_restrict_right {n : ℕ} (p : Pat (n + 2) → ℝ) (a b : Col (n + 1)) :
    ∑ c, restrict p (c, a, b) =
      ∑ P : Pat (n + 2), if (lowerP P).2.1 = a ∧ (lowerP P).2.2 = b then p P else 0 := by
  unfold restrict
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun P _ => sum_ite_triple_right _ _ _ _

theorem feasible_restrict {n : ℕ} {p : Pat (n + 2) → ℝ} (hp : Feasible (n + 1) p) :
    Feasible n (restrict p) where
  nonneg Q := Finset.sum_nonneg fun P _ => by split_ifs <;> simp [hp.nonneg P]
  total := by
    unfold restrict
    rw [Finset.sum_comm]
    simp [hp.total]
  adm Q hQ := by
    obtain ⟨P, _, hP⟩ := Finset.exists_ne_zero_of_sum_ne_zero hQ
    split_ifs at hP with h
    · exact h ▸ adm_lowerP (hp.adm P hP)
    · exact absurd rfl hP
  hcons a b := by
    rw [sum_restrict_left, sum_restrict_right]
    simp only [lowerP, Fintype.sum_prod_type]
    -- group by the left two columns on the left, by the right two on the right
    calc ∑ x, ∑ y, ∑ z,
          (if (fun i => x i.castSucc) = a ∧ (fun i => y i.castSucc) = b then p (x, y, z) else 0)
        = ∑ x, ∑ y, (if (fun i => x i.castSucc) = a ∧ (fun i => y i.castSucc) = b then
            ∑ z, p (x, y, z) else 0) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> simp
      _ = ∑ x, ∑ y, (if (fun i => x i.castSucc) = a ∧ (fun i => y i.castSucc) = b then
            ∑ z, p (z, x, y) else 0) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [hp.hcons x y]
      _ = ∑ z, ∑ x, ∑ y,
          (if (fun i => x i.castSucc) = a ∧ (fun i => y i.castSucc) = b then p (z, x, y) else 0) := by
          symm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> simp
  vcons Q := by
    unfold restrict
    rw [sum_fiber_comp lowerP lowerP p Q, sum_fiber_comp lowerP upperP p Q]
    have key := fun R => hp.vcons R
    have := congrArg (fun F : Pat (n + 1) → ℝ => ∑ R, if lowerP R = Q then F R else 0)
      (funext key)
    beta_reduce at this
    rw [sum_fiber_comp lowerP lowerP p Q, sum_fiber_comp upperP lowerP p Q] at this
    rw [this]
    simp only [lowerP_upperP]

theorem obj_restrict {n : ℕ} (p : Pat (n + 2) → ℝ) : obj (restrict p) = obj p := by
  unfold obj restrict
  have := sum_mul_fiber lowerP p (fun Q : Pat (n + 1) => cellVal (Q.2.1 0))
  rw [Finset.sum_congr rfl fun Q _ => mul_comm _ _, this]
  rfl

/-- **The LP values decrease with the height.** -/
theorem c2thin_antitone (n : ℕ) : c2thin (n + 1) ≤ c2thin n := by
  refine csSup_le (feasible_nonempty _) ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [← obj_restrict]
  exact obj_le_c2thin (feasible_restrict hp)


/-! ## Invariant measures on period-2 orbits -/

/-- Pairs of configurations: the two phases. -/
abbrev Ω2 := Config × Config

/-- Translation: the pair as seen from `u`. -/
def shift (u : ℤ × ℤ) (ω : Ω2) : Ω2 := (fun v => ω.1 (v + u), fun v => ω.2 (v + u))

/-- Period-2 orbits: `life A = B` and `life B = A` (fixed points included). -/
def X2 : Set Ω2 := {ω | life ω.1 = ω.2 ∧ life ω.2 = ω.1}

/-- The density at the origin, averaged over the two phases. -/
def dens (ω : Ω2) : ℝ := cellVal (ω.1 0, ω.2 0)

/-- Invariance under all translations. -/
def Invariant (μ : Measure Ω2) : Prop := ∀ u, μ.map (shift u) = μ

/-- **The largest density of a shift-invariant probability measure on period-2 orbits.** -/
def cstar2 : ℝ :=
  sSup {r | ∃ μ : Measure Ω2, IsProbabilityMeasure μ ∧ Invariant μ ∧ μ X2ᶜ = 0 ∧
    ∫ ω, dens ω ∂μ = r}

theorem continuous_shift (u : ℤ × ℤ) : Continuous (shift u) :=
  (continuous_pi fun v => (continuous_apply (v + u)).comp continuous_fst).prodMk
    (continuous_pi fun v => (continuous_apply (v + u)).comp continuous_snd)

theorem measurable_shift (u : ℤ × ℤ) : Measurable (shift u) := (continuous_shift u).measurable

theorem shift_shift (u v : ℤ × ℤ) (ω : Ω2) : shift u (shift v ω) = shift (v + u) ω := by
  simp only [shift, add_assoc, add_comm u v]

theorem continuous_dens : Continuous dens :=
  continuous_of_discreteTopology.comp
    (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 0).comp continuous_snd))
    |>.congr fun _ => rfl

theorem dens_nonneg (ω : Ω2) : 0 ≤ dens ω := cellVal_nonneg _

theorem dens_le_one (ω : Ω2) : dens ω ≤ 1 := cellVal_le_one _

/-- The all-dead pair. -/
def deadPair : Ω2 := (fun _ => false, fun _ => false)

theorem life_dead : life (fun _ => false) = fun _ => false := by
  funext v; simp [life, liveNeighbors]

theorem deadPair_mem : deadPair ∈ X2 := ⟨life_dead, life_dead⟩

theorem cstar2_set_nonempty :
    {r | ∃ μ : Measure Ω2, IsProbabilityMeasure μ ∧ Invariant μ ∧ μ X2ᶜ = 0 ∧
      ∫ ω, dens ω ∂μ = r}.Nonempty := by
  refine ⟨_, Measure.dirac deadPair, inferInstance, fun u => ?_, ?_, rfl⟩
  · rw [Measure.map_dirac' (measurable_shift u)]; rfl
  · rw [Measure.dirac_apply]; simp [deadPair_mem]

theorem cstar2_set_bddAbove :
    BddAbove {r | ∃ μ : Measure Ω2, IsProbabilityMeasure μ ∧ Invariant μ ∧ μ X2ᶜ = 0 ∧
      ∫ ω, dens ω ∂μ = r} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨μ, hμ, -, -, rfl⟩
  calc ∫ ω, dens ω ∂μ ≤ ∫ _, (1 : ℝ) ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall dens_nonneg) (integrable_const _)
          (Eventually.of_forall dens_le_one)
    _ = 1 := by simp

/-! ### Finite observables -/

section observables
variable {β : Type*} [Fintype β] [DecidableEq β]

omit [DecidableEq β] in
theorem integral_obs (μ : Measure Ω2) [IsFiniteMeasure μ] (φ : Ω2 → β)
    (hφ : ∀ y, MeasurableSet (φ ⁻¹' {y})) (g : β → ℝ) :
    ∫ ω, g (φ ω) ∂μ = ∑ y, (μ (φ ⁻¹' {y})).toReal * g y := by
  have h : (fun ω => g (φ ω)) = fun ω => ∑ y, (φ ⁻¹' {y}).indicator (fun _ => g y) ω := by
    funext ω
    rw [Finset.sum_eq_single (φ ω)]
    · simp [Set.indicator]
    · intro y _ hy
      simp [Set.indicator, Ne.symm hy]
    · simp
  rw [h, integral_finsetSum]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_indicator_const _ (hφ y)]
    simp [Measure.real, mul_comm]
  · intro y _; exact (integrable_const _).indicator (hφ y)

omit [DecidableEq β] in
theorem sum_law (μ : Measure Ω2) [IsProbabilityMeasure μ] (φ : Ω2 → β)
    (hφ : ∀ y, MeasurableSet (φ ⁻¹' {y})) : ∑ y, (μ (φ ⁻¹' {y})).toReal = 1 := by
  have := integral_obs μ φ hφ (fun _ => 1)
  simpa using this.symm

omit [DecidableEq β] in
theorem law_comp {γ : Type*} [Fintype γ] [DecidableEq γ] (μ : Measure Ω2) [IsFiniteMeasure μ]
    (φ : Ω2 → β) (hφ : ∀ y, MeasurableSet (φ ⁻¹' {y})) (g : β → γ) (z : γ) :
    (μ ((g ∘ φ) ⁻¹' {z})).toReal = ∑ y, if g y = z then (μ (φ ⁻¹' {y})).toReal else 0 := by
  have hgφ : ∀ w, MeasurableSet ((g ∘ φ) ⁻¹' {w}) := fun w => by
    rw [Set.preimage_comp]
    have : g ⁻¹' {w} = ⋃ y ∈ (Finset.univ.filter fun y => g y = w), {y} := by ext; simp
    rw [this, Set.preimage_iUnion₂]
    exact Finset.measurableSet_biUnion _ fun y _ => hφ y
  have h1 := integral_obs μ (g ∘ φ) hgφ (fun w => if w = z then (1 : ℝ) else 0)
  have h2 := integral_obs μ φ hφ (fun y => if g y = z then (1 : ℝ) else 0)
  simp only [Function.comp_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq'] at h1 h2
  simp only [Finset.mem_univ, ite_true] at h1
  rw [← h1, h2]

omit [Fintype β] [DecidableEq β] in
theorem law_shift (μ : Measure Ω2) (hμ : Invariant μ) (φ : Ω2 → β)
    (hφ : ∀ y, MeasurableSet (φ ⁻¹' {y})) (u : ℤ × ℤ) (y : β) :
    μ ((φ ∘ shift u) ⁻¹' {y}) = μ (φ ⁻¹' {y}) := by
  rw [Set.preimage_comp, ← Measure.map_apply (measurable_shift u) (hφ y), hμ u]

end observables

/-! ### The window of a pair and the lower bound -/

/-- Column `j` of a pair, rows `0, …, k - 1`. -/
def colOf (k : ℕ) (ω : Ω2) (j : ℤ) : Col k := fun r => (ω.1 (j, (r : ℤ)), ω.2 (j, (r : ℤ)))

/-- The thin window at the origin: columns `-1, 0, 1`, rows `0, …, k - 1`. -/
def win (k : ℕ) (ω : Ω2) : Pat k := (colOf k ω (-1), colOf k ω 0, colOf k ω 1)

theorem continuous_colOf (k : ℕ) (j : ℤ) : Continuous fun ω => colOf k ω j :=
  continuous_pi fun _ => ((continuous_apply _).comp continuous_fst).prodMk
    ((continuous_apply _).comp continuous_snd)

theorem continuous_win (k : ℕ) : Continuous (win k) :=
  (continuous_colOf k _).prodMk ((continuous_colOf k _).prodMk (continuous_colOf k _))

theorem measurableSet_win (k : ℕ) (P : Pat k) : MeasurableSet (win k ⁻¹' {P}) :=
  (isClosed_singleton.preimage (continuous_win k)).measurableSet

theorem liveNeighbors_win_fst (k : ℕ) (ω : Ω2) (r : ℕ) (h : r + 2 < k) :
    liveNeighbors ω.1 (0, (r : ℤ) + 1) = nbr Prod.fst (win k ω) r h := by
  rw [liveNeighbors_eq]
  have e2 : ((r + 2 : ℕ) : ℤ) = (r : ℤ) + 1 + 1 := by push_cast; ring
  have e1 : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; ring
  simp only [offsetList, List.map, List.sum_cons, List.sum_nil, nbr, win, colOf, Prod.mk_add_mk,
    e1, e2, add_neg_cancel_right, zero_add, add_zero]
  ring_nf

theorem liveNeighbors_win_snd (k : ℕ) (ω : Ω2) (r : ℕ) (h : r + 2 < k) :
    liveNeighbors ω.2 (0, (r : ℤ) + 1) = nbr Prod.snd (win k ω) r h := by
  rw [liveNeighbors_eq]
  have e2 : ((r + 2 : ℕ) : ℤ) = (r : ℤ) + 1 + 1 := by push_cast; ring
  have e1 : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; ring
  simp only [offsetList, List.map, List.sum_cons, List.sum_nil, nbr, win, colOf, Prod.mk_add_mk,
    e1, e2, add_neg_cancel_right, zero_add, add_zero]
  ring_nf

theorem adm_win {k : ℕ} {ω : Ω2} (hω : ω ∈ X2) : Adm (win k ω) := by
  intro r h
  have e1 : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; ring
  have hA : ω.2 (0, (r : ℤ) + 1) = life ω.1 (0, (r : ℤ) + 1) := by rw [hω.1]
  have hB : ω.1 (0, (r : ℤ) + 1) = life ω.2 (0, (r : ℤ) + 1) := by rw [hω.2]
  rw [life_apply, liveNeighbors_win_fst k ω r h] at hA
  rw [life_apply, liveNeighbors_win_snd k ω r h] at hB
  simp only [win, colOf, e1]
  exact ⟨hA, hB⟩

theorem sum_ite_left2 {k : ℕ} (f : Pat k → ℝ) (a b : Col k) :
    ∑ P : Pat k, (if (P.1, P.2.1) = (a, b) then f P else 0) = ∑ c, f (a, b, c) := by
  simp only [Fintype.sum_prod_type, Prod.mk.injEq]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro y _ hy; simp [hy]
  · simp
  · intro x _ hx; simp [hx]
  · simp

theorem sum_ite_right2 {k : ℕ} (f : Pat k → ℝ) (a b : Col k) :
    ∑ P : Pat k, (if (P.2.1, P.2.2) = (a, b) then f P else 0) = ∑ c, f (c, a, b) := by
  simp only [Fintype.sum_prod_type, Prod.mk.injEq]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro y _ hy; simp [hy]
  · simp
  · intro x _ hx; simp [hx]
  · simp

theorem right2_win (k : ℕ) :
    (fun P : Pat k => (P.2.1, P.2.2)) ∘ win k =
      (fun P : Pat k => (P.1, P.2.1)) ∘ win k ∘ shift (1, 0) := by
  funext ω
  simp only [Function.comp_apply, win, Prod.mk.injEq]
  constructor <;> funext r <;> simp [colOf, shift]

theorem lower_win (n : ℕ) : lowerP ∘ win (n + 1) = win n := by
  funext ω
  simp only [Function.comp_apply, lowerP, win, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext r <;> simp [colOf]

theorem upper_win (n : ℕ) : upperP ∘ win (n + 1) = win n ∘ shift (0, 1) := by
  funext ω
  simp only [Function.comp_apply, upperP, win, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext r <;> simp [colOf, shift]

theorem feasible_of_invariant (n : ℕ) (μ : Measure Ω2) [IsProbabilityMeasure μ]
    (hinv : Invariant μ) (hX : μ X2ᶜ = 0) :
    Feasible n (fun P => (μ (win (n + 1) ⁻¹' {P})).toReal) where
  nonneg P := ENNReal.toReal_nonneg
  total := sum_law μ _ (measurableSet_win _)
  adm P hP := by
    by_contra hA
    apply hP
    have hsub : win (n + 1) ⁻¹' {P} ⊆ X2ᶜ := by
      intro ω hω hX2
      exact hA (by rw [← (Set.mem_singleton_iff.1 hω)]; exact adm_win hX2)
    simp [measure_mono_null hsub hX]
  hcons a b := by
    have hL := law_comp μ (win (n + 1)) (measurableSet_win _) (fun P => (P.1, P.2.1)) (a, b)
    have hR := law_comp μ (win (n + 1)) (measurableSet_win _) (fun P => (P.2.1, P.2.2)) (a, b)
    rw [sum_ite_left2] at hL
    rw [sum_ite_right2] at hR
    rw [← hL, ← hR, right2_win, ← Function.comp_assoc]
    rw [law_shift μ hinv _ _ (1, 0)]
    intro y
    exact ((isClosed_singleton.preimage ((continuous_of_discreteTopology).comp
      (continuous_win (n + 1)))).measurableSet)
  vcons Q := by
    have hL := law_comp μ (win (n + 1)) (measurableSet_win _) lowerP Q
    have hU := law_comp μ (win (n + 1)) (measurableSet_win _) upperP Q
    rw [← hL, ← hU, lower_win, upper_win, law_shift μ hinv _ (measurableSet_win n)]

theorem obj_of_invariant (n : ℕ) (μ : Measure Ω2) [IsProbabilityMeasure μ] :
    obj (fun P => (μ (win (n + 1) ⁻¹' {P})).toReal) = ∫ ω, dens ω ∂μ := by
  have h : ∀ ω, dens ω = cellVal ((win (n + 1) ω).2.1 0) := fun ω => by
    simp [dens, win, colOf, Prod.mk_zero_zero]
  simp_rw [h]
  rw [integral_obs μ (win (n + 1)) (measurableSet_win _) (fun P => cellVal (P.2.1 0))]
  rfl

/-- **Every invariant measure on period-2 orbits is a feasible point: `c*₂ ≤ c₂(3 × (n+1))`.** -/
theorem cstar2_le_c2thin (n : ℕ) : cstar2 ≤ c2thin n := by
  refine csSup_le cstar2_set_nonempty ?_
  rintro _ ⟨μ, hμ, hinv, hX, rfl⟩
  rw [← obj_of_invariant n μ]
  exact obj_le_c2thin (feasible_of_invariant n μ hinv hX)

/-! ## Gluing three-column laws side by side: the column chain -/

section chain
variable {C : Type*} [Fintype C] (p : C × C × C → ℝ)

/-- The law of the left two columns. -/
def q2 (a b : C) : ℝ := ∑ c, p (a, b, c)

/-- The law of one column. -/
def rho (x : C) : ℝ := ∑ b, q2 p x b

/-- Transition probabilities of the column chain (`0` where `q2 = 0`). -/
def kern (a b c : C) : ℝ := p (a, b, c) / q2 p a b

/-- The weight of a sequence of `m + 2` columns under the column chain: start with the law of two
columns and add each further column with the conditional law of the third column of `p` given
the first two. -/
def chain : (m : ℕ) → (Fin (m + 2) → C) → ℝ
  | 0, c => q2 p (c ⟨0, by omega⟩) (c ⟨1, by omega⟩)
  | m + 1, c => chain m (Fin.init c) *
      kern p (c ⟨m, by omega⟩) (c ⟨m + 1, by omega⟩) (c ⟨m + 2, by omega⟩)

variable {p}

theorem sum_snoc {m : ℕ} (F : (Fin (m + 3) → C) → ℝ) :
    ∑ c, F c = ∑ c' : Fin (m + 2) → C, ∑ x, F (Fin.snoc c' x) := by
  rw [← (Fin.snocEquiv (fun _ => C)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

omit [Fintype C] in
theorem snoc_eval_lo {m : ℕ} (c' : Fin (m + 2) → C) (x : C) (i : ℕ) (hi : i < m + 2) :
    (Fin.snoc c' x : Fin (m + 3) → C) ⟨i, by omega⟩ = c' ⟨i, hi⟩ := by
  have : (⟨i, by omega⟩ : Fin (m + 3)) = Fin.castSucc ⟨i, hi⟩ := rfl
  rw [this, Fin.snoc_castSucc]

omit [Fintype C] in
theorem snoc_eval_last {m : ℕ} (c' : Fin (m + 2) → C) (x : C) :
    (Fin.snoc c' x : Fin (m + 3) → C) ⟨m + 2, by omega⟩ = x := by
  have : (⟨m + 2, by omega⟩ : Fin (m + 3)) = Fin.last (m + 2) := rfl
  rw [this, Fin.snoc_last]

theorem chain_snoc {m : ℕ} (c' : Fin (m + 2) → C) (x : C) :
    chain p (m + 1) (Fin.snoc c' x) =
      chain p m c' * kern p (c' ⟨m, by omega⟩) (c' ⟨m + 1, by omega⟩) x := by
  simp only [chain, Fin.init_snoc]
  rw [snoc_eval_lo c' x m (by omega), snoc_eval_lo c' x (m + 1) (by omega), snoc_eval_last]

theorem q2_nonneg (hnn : ∀ x, 0 ≤ p x) (a b : C) : 0 ≤ q2 p a b :=
  Finset.sum_nonneg fun _ _ => hnn _

theorem p_le_q2 (hnn : ∀ x, 0 ≤ p x) (a b c : C) : p (a, b, c) ≤ q2 p a b :=
  Finset.single_le_sum (f := fun c => p (a, b, c)) (fun _ _ => hnn _) (Finset.mem_univ c)

theorem p_le_q2' (hnn : ∀ x, 0 ≤ p x) (hc : ∀ a b, ∑ c, p (a, b, c) = ∑ c, p (c, a, b))
    (a b c : C) : p (a, b, c) ≤ q2 p b c := by
  rw [q2, hc]
  exact Finset.single_le_sum (f := fun x => p (x, b, c)) (fun _ _ => hnn _) (Finset.mem_univ a)

theorem kern_nonneg (hnn : ∀ x, 0 ≤ p x) (a b c : C) : 0 ≤ kern p a b c :=
  div_nonneg (hnn _) (q2_nonneg hnn a b)

theorem chain_nonneg (hnn : ∀ x, 0 ≤ p x) : ∀ m (c : Fin (m + 2) → C), 0 ≤ chain p m c
  | 0, _ => q2_nonneg hnn _ _
  | m + 1, _ => mul_nonneg (chain_nonneg hnn m _) (kern_nonneg hnn _ _ _)

theorem sum_kern (a b : C) : ∑ c, kern p a b c = if q2 p a b = 0 then 0 else 1 := by
  unfold kern
  rw [← Finset.sum_div]
  split_ifs with h
  · simp [h]
  · exact div_self h

theorem q2_mul_kern (hnn : ∀ x, 0 ≤ p x) (a b c : C) : q2 p a b * kern p a b c = p (a, b, c) := by
  unfold kern
  by_cases h : q2 p a b = 0
  · have : p (a, b, c) = 0 := le_antisymm (h ▸ p_le_q2 hnn a b c) (hnn _)
    simp [h, this]
  · field_simp

theorem chain_q2_ne_zero (hnn : ∀ x, 0 ≤ p x) (hc : ∀ a b, ∑ c, p (a, b, c) = ∑ c, p (c, a, b)) :
    ∀ m (c : Fin (m + 2) → C), chain p m c ≠ 0 → q2 p (c ⟨m, by omega⟩) (c ⟨m + 1, by omega⟩) ≠ 0
  | 0, _, h => h
  | m + 1, c, h => by
    have hk : kern p (c ⟨m, by omega⟩) (c ⟨m + 1, by omega⟩) (c ⟨m + 2, by omega⟩) ≠ 0 :=
      right_ne_zero_of_mul h
    have hp : p (c ⟨m, by omega⟩, c ⟨m + 1, by omega⟩, c ⟨m + 2, by omega⟩) ≠ 0 := by
      intro h0; apply hk; simp [kern, h0]
    exact (lt_of_lt_of_le ((hnn _).lt_of_ne (Ne.symm hp)) (p_le_q2' hnn hc _ _ _)).ne'

theorem sum_chain_snoc (hnn : ∀ x, 0 ≤ p x) (hc : ∀ a b, ∑ c, p (a, b, c) = ∑ c, p (c, a, b))
    {m : ℕ} (c' : Fin (m + 2) → C) : ∑ x, chain p (m + 1) (Fin.snoc c' x) = chain p m c' := by
  simp_rw [chain_snoc]
  rw [← Finset.mul_sum, sum_kern]
  split_ifs with h
  · rw [mul_zero]
    by_contra hne
    exact chain_q2_ne_zero hnn hc m c' (Ne.symm hne) h
  · rw [mul_one]

/-- The law of the last two columns is `q2`. -/
theorem chain_pair (hnn : ∀ x, 0 ≤ p x) (hc : ∀ a b, ∑ c, p (a, b, c) = ∑ c, p (c, a, b)) :
    ∀ m (g : C → C → ℝ),
      ∑ c : Fin (m + 2) → C, chain p m c * g (c ⟨m, by omega⟩) (c ⟨m + 1, by omega⟩) =
        ∑ a, ∑ b, q2 p a b * g a b
  | 0, g => by
    rw [← (piFinTwoEquiv fun _ => C).symm.sum_comp, Fintype.sum_prod_type]
    rfl
  | m + 1, g => by
    rw [sum_snoc]
    simp_rw [chain_snoc, snoc_eval_lo _ _ (m + 1) (by omega : m + 1 < m + 2), snoc_eval_last,
      mul_assoc, ← Finset.mul_sum]
    rw [chain_pair hnn hc m (fun a b => ∑ x, kern p a b x * g b x)]
    simp_rw [Finset.mul_sum, ← mul_assoc, q2_mul_kern hnn]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, ← hc b x]
    rfl

/-- The law of the last three columns is `p`. -/
theorem chain_triple (hnn : ∀ x, 0 ≤ p x) (hc : ∀ a b, ∑ c, p (a, b, c) = ∑ c, p (c, a, b))
    (m : ℕ) (g : C → C → C → ℝ) :
    ∑ c : Fin (m + 3) → C, chain p (m + 1) c *
        g (c ⟨m, by omega⟩) (c ⟨m + 1, by omega⟩) (c ⟨m + 2, by omega⟩) =
      ∑ a, ∑ b, ∑ x, p (a, b, x) * g a b x := by
  rw [sum_snoc]
  simp_rw [chain_snoc, snoc_eval_lo _ _ m (by omega : m < m + 2),
    snoc_eval_lo _ _ (m + 1) (by omega : m + 1 < m + 2), snoc_eval_last, mul_assoc,
    ← Finset.mul_sum]
  rw [chain_pair hnn hc m (fun a b => ∑ x, kern p a b x * g a b x)]
  simp_rw [Finset.mul_sum, ← mul_assoc, q2_mul_kern hnn]

theorem chain_total (hnn : ∀ x, 0 ≤ p x) (hc : ∀ a b, ∑ c, p (a, b, c) = ∑ c, p (c, a, b))
    (hsum : ∑ x, p x = 1) (m : ℕ) : ∑ c : Fin (m + 2) → C, chain p m c = 1 := by
  have := chain_pair hnn hc m (fun _ _ => 1)
  simp only [mul_one] at this
  rw [this, ← hsum]
  simp only [q2, Fintype.sum_prod_type]

theorem chain_trunc (hnn : ∀ x, 0 ≤ p x) (hc : ∀ a b, ∑ c, p (a, b, c) = ∑ c, p (c, a, b))
    (j m : ℕ) (hjm : j ≤ m) (G : (Fin (j + 2) → C) → ℝ) :
    ∑ c : Fin (m + 2) → C, chain p m c * G (fun i => c (Fin.castLE (by omega) i)) =
      ∑ c : Fin (j + 2) → C, chain p j c * G c := by
  induction m, hjm using Nat.le_induction with
  | base => simp
  | succ m hjm ih =>
    rw [sum_snoc]
    have hev : ∀ (c' : Fin (m + 2) → C) (x : C) (i : Fin (j + 2)),
        (Fin.snoc c' x : Fin (m + 3) → C) (Fin.castLE (by omega) i) =
          c' (Fin.castLE (by omega) i) := by
      intro c' x i
      have : (Fin.castLE (by omega) i : Fin (m + 3)) = Fin.castSucc (Fin.castLE (by omega) i) :=
        Fin.ext rfl
      rw [this, Fin.snoc_castSucc]
    simp_rw [hev, ← Finset.sum_mul, sum_chain_snoc hnn hc]
    exact ih

theorem sum_q2_left (hc : ∀ a b, ∑ c, p (a, b, c) = ∑ c, p (c, a, b)) (b : C) :
    ∑ a, q2 p a b = rho p b := by
  unfold q2 rho
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← hc b c]
  rfl

/-- Every column of the chain has the law `rho`. -/
theorem chain_col (hnn : ∀ x, 0 ≤ p x) (hc : ∀ a b, ∑ c, p (a, b, c) = ∑ c, p (c, a, b))
    (m : ℕ) (i : Fin (m + 2)) (f : C → ℝ) :
    ∑ c : Fin (m + 2) → C, chain p m c * f (c i) = ∑ x, rho p x * f x := by
  rcases Nat.lt_or_ge i.val (m + 1) with hi | hi
  · have h := chain_trunc hnn hc i.val m (by omega) (fun c'' => f (c'' ⟨i.val, by omega⟩))
    simp only [Fin.castLE_mk] at h
    rw [show (fun c : Fin (m + 2) → C => chain p m c * f (c i)) =
        fun c => chain p m c * f (c ⟨i.val, by omega⟩) from rfl, h]
    have h2 := chain_pair hnn hc i.val (fun a _ => f a)
    rw [h2]
    simp_rw [← Finset.sum_mul]
    rfl
  · have hi' : i = (⟨m + 1, Nat.lt_succ_self _⟩ : Fin (m + 2)) :=
      Fin.ext (by simp only; have := i.isLt; omega)
    rw [hi']
    have h2 := chain_pair hnn hc m (fun _ b => f b)
    rw [h2, Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_q2_left hc]

/-- Sequences of positive weight consist of triples in the support of `p`. -/
theorem chain_supp : ∀ m (c : Fin (m + 2) → C), chain p m c ≠ 0 →
    ∀ j (h : j + 2 ≤ m + 1), p (c ⟨j, by omega⟩, c ⟨j + 1, by omega⟩, c ⟨j + 2, by omega⟩) ≠ 0
  | 0, _, _, _, h => absurd h (by omega)
  | m + 1, c, h0, j, h => by
    have h1 : chain p m (Fin.init c) ≠ 0 := left_ne_zero_of_mul h0
    have h2 := right_ne_zero_of_mul h0
    rcases Nat.lt_or_ge j m with hj | hj
    · exact chain_supp m (Fin.init c) h1 j (by omega)
    · obtain rfl : j = m := by omega
      intro hp0; apply h2; simp [kern, hp0]

end chain

/-! ## The rule, read through windows -/

/-- The rule holds at `v`, from each phase to the other. -/
def RuleAt (ω : Ω2) (v : ℤ × ℤ) : Prop := ω.2 v = life ω.1 v ∧ ω.1 v = life ω.2 v

theorem liveNeighbors_shift (x : Config) (u w : ℤ × ℤ) :
    liveNeighbors (fun v => x (v + u)) w = liveNeighbors x (w + u) := by
  simp only [liveNeighbors, add_right_comm]

theorem life_shift (x : Config) (u w : ℤ × ℤ) : life (fun v => x (v + u)) w = life x (w + u) := by
  simp only [life, liveNeighbors_shift]

theorem ruleAt_shift (ω : Ω2) (u v : ℤ × ℤ) : RuleAt (shift u ω) v ↔ RuleAt ω (v + u) := by
  simp only [RuleAt, shift, life_shift]

theorem mem_X2_iff (ω : Ω2) : ω ∈ X2 ↔ ∀ v, RuleAt ω v := by
  constructor
  · rintro ⟨h1, h2⟩ v; exact ⟨by rw [h1], by rw [h2]⟩
  · intro h; exact ⟨funext fun v => (h v).1.symm, funext fun v => (h v).2.symm⟩

/-- A window is admissible exactly when the rule holds at its middle cells. -/
theorem adm_win_iff (k : ℕ) (ω : Ω2) :
    Adm (win k ω) ↔ ∀ r, r + 2 < k → RuleAt ω (0, (r : ℤ) + 1) := by
  have e1 : ∀ r : ℕ, ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := fun r => by push_cast; ring
  constructor
  · intro h r hr
    obtain ⟨h1, h2⟩ := h r hr
    simp only [win, colOf, e1] at h1 h2
    exact ⟨by rw [life_apply, liveNeighbors_win_fst k ω r hr]; exact h1,
      by rw [life_apply, liveNeighbors_win_snd k ω r hr]; exact h2⟩
  · intro h r hr
    obtain ⟨h1, h2⟩ := h r hr
    rw [life_apply, liveNeighbors_win_fst k ω r hr] at h1
    rw [life_apply, liveNeighbors_win_snd k ω r hr] at h2
    simp only [win, colOf, e1]
    exact ⟨h1, h2⟩

/-- The rule at the origin, read through the `3 × 3` window around it. -/
theorem ruleAt_zero_iff (ω : Ω2) : RuleAt ω 0 ↔ Adm (win 3 (shift (0, -1) ω)) := by
  rw [adm_win_iff]
  have e : ((0 : ℤ), ((0 : ℕ) : ℤ) + 1) + ((0 : ℤ), (-1 : ℤ)) = (0 : ℤ × ℤ) := by ext <;> simp
  constructor
  · intro h r hr
    obtain rfl : r = 0 := by omega
    rw [ruleAt_shift, e]; exact h
  · intro h
    have := h 0 (by norm_num)
    rw [ruleAt_shift, e] at this; exact this

/-! ## The glued box -/

/-- A box pattern: `L + 2` columns of height `L + 2`. -/
abbrev BoxPat (L : ℕ) := Fin (L + 2) → Col (L + 2)

/-- The cell of a box pattern at `v` (dead outside the box). -/
def cellAt {L : ℕ} (c : BoxPat L) (v : ℤ × ℤ) : Bool × Bool :=
  if h : 0 ≤ v.1 ∧ v.1 < L + 2 ∧ 0 ≤ v.2 ∧ v.2 < L + 2 then
    c ⟨v.1.toNat, by omega⟩ ⟨v.2.toNat, by omega⟩ else (false, false)

/-- The pair of configurations of a box pattern. -/
def ext {L : ℕ} (c : BoxPat L) : Ω2 := (fun v => (cellAt c v).1, fun v => (cellAt c v).2)

theorem cellAt_nat {L : ℕ} (c : BoxPat L) (j r : ℕ) (hj : j < L + 2) (hr : r < L + 2) :
    cellAt c ((j : ℤ), (r : ℤ)) = c ⟨j, hj⟩ ⟨r, hr⟩ := by
  unfold cellAt
  split_ifs with h
  · simp
  · exact (h ⟨by omega, by omega, by omega, by omega⟩).elim

theorem win_shift_ext {L : ℕ} (c : BoxPat L) (j : ℕ) (hj : j + 2 ≤ L + 1) :
    win (L + 2) (shift ((j : ℤ) + 1, 0) (ext c)) =
      (c ⟨j, by omega⟩, c ⟨j + 1, by omega⟩, c ⟨j + 2, by omega⟩) := by
  simp only [win, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext r <;> simp only [colOf, shift, ext, Prod.mk_add_mk, add_zero]
  · rw [show (-1 : ℤ) + ((j : ℤ) + 1) = (j : ℤ) by ring, cellAt_nat c j r (by omega) r.isLt]
  · rw [show (0 : ℤ) + ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
      cellAt_nat c (j + 1) r (by omega) r.isLt]
  · rw [show (1 : ℤ) + ((j : ℤ) + 1) = ((j + 2 : ℕ) : ℤ) by push_cast; ring,
      cellAt_nat c (j + 2) r (by omega) r.isLt]

/-- The interior of the box: the translations we average over. -/
def V (L : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (1 : ℤ) L ×ˢ Finset.Icc (1 : ℤ) L

theorem card_V (L : ℕ) : (V L).card = L ^ 2 := by
  simp [V, Finset.card_product, sq]

theorem V_bound1 {L : ℕ} {v : ℤ × ℤ} (hv : v ∈ V L) : v.1.toNat < L + 2 := by
  simp only [V, Finset.mem_product, Finset.mem_Icc] at hv; omega

theorem V_bound2 {L : ℕ} {v : ℤ × ℤ} (hv : v ∈ V L) : v.2.toNat < L + 2 := by
  simp only [V, Finset.mem_product, Finset.mem_Icc] at hv; omega

/-- In a box pattern of positive weight the rule holds at every interior cell. -/
theorem ruleAt_ext {L : ℕ} {p : Pat (L + 2) → ℝ} (hp : Feasible (L + 1) p) (c : BoxPat L)
    (hc : chain p L c ≠ 0) (v : ℤ × ℤ) (hv : v ∈ V L) : RuleAt (ext c) v := by
  simp only [V, Finset.mem_product, Finset.mem_Icc] at hv
  obtain ⟨j, hj⟩ : ∃ j : ℕ, v.1 = (j : ℤ) + 1 := ⟨(v.1 - 1).toNat, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, v.2 = (r : ℤ) + 1 := ⟨(v.2 - 1).toNat, by omega⟩
  have hadm := hp.adm _ (chain_supp L c hc j (by omega))
  rw [← win_shift_ext c j (by omega)] at hadm
  have := (adm_win_iff _ _).1 hadm r (by omega)
  rw [ruleAt_shift] at this
  convert this using 1
  ext <;> simp [hj, hr]

/-! ### Densities in the box -/

theorem mid_law {n : ℕ} {p : Pat (n + 1) → ℝ} (hp : Feasible n p) (f : Col (n + 1) → ℝ) :
    ∑ P, p P * f P.2.1 = ∑ x, rho p x * f x := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← sum_q2_left hp.hcons b, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [q2, Finset.sum_mul]

theorem row_step {n : ℕ} {p : Pat (n + 1) → ℝ} (hp : Feasible n p) (i : Fin n) :
    ∑ P, p P * cellVal (P.2.1 i.castSucc) = ∑ P, p P * cellVal (P.2.1 i.succ) := by
  have h1 := sum_mul_fiber lowerP p (fun Q : Pat n => cellVal (Q.2.1 i))
  have h2 := sum_mul_fiber upperP p (fun Q : Pat n => cellVal (Q.2.1 i))
  calc ∑ P, p P * cellVal (P.2.1 i.castSucc) = ∑ P, p P * cellVal ((lowerP P).2.1 i) := rfl
    _ = ∑ Q, cellVal (Q.2.1 i) * ∑ P, (if lowerP P = Q then p P else 0) := h1.symm
    _ = ∑ Q, cellVal (Q.2.1 i) * ∑ P, (if upperP P = Q then p P else 0) :=
        Finset.sum_congr rfl fun Q _ => by rw [hp.vcons Q]
    _ = ∑ P, p P * cellVal ((upperP P).2.1 i) := h2
    _ = ∑ P, p P * cellVal (P.2.1 i.succ) := rfl

/-- Every row of the middle column has the density `obj p`. -/
theorem row_obj {n : ℕ} {p : Pat (n + 1) → ℝ} (hp : Feasible n p) (r : Fin (n + 1)) :
    ∑ P, p P * cellVal (P.2.1 r) = obj p := by
  induction r using Fin.induction with
  | zero => rfl
  | succ i ih => rw [← row_step hp i, ih]

/-- Every cell of the glued box has the density `obj p`. -/
theorem chain_cell {L : ℕ} {p : Pat (L + 2) → ℝ} (hp : Feasible (L + 1) p) (i r : Fin (L + 2)) :
    ∑ c : BoxPat L, chain p L c * cellVal (c i r) = obj p := by
  rw [chain_col hp.nonneg hp.hcons L i (fun x => cellVal (x r)), ← mid_law hp, row_obj hp]

/-! ### The averaged measures -/

/-- The glued box, averaged over its `L²` interior translations. -/
def μbox (L : ℕ) (p : Pat (L + 2) → ℝ) : Measure Ω2 :=
  ∑ v ∈ V L, ∑ c : BoxPat L, ENNReal.ofReal (chain p L c / (L : ℝ) ^ 2) •
    Measure.dirac (shift v (ext c))

theorem integral_μbox {L : ℕ} {p : Pat (L + 2) → ℝ} (hnn : ∀ x, 0 ≤ p x) (f : Ω2 →ᵇ ℝ) :
    ∫ ω, f ω ∂(μbox L p) =
      ∑ v ∈ V L, ∑ c : BoxPat L, chain p L c / (L : ℝ) ^ 2 * f (shift v (ext c)) := by
  have hint : ∀ (v : ℤ × ℤ) (c : BoxPat L), Integrable f
      (ENNReal.ofReal (chain p L c / (L : ℝ) ^ 2) • Measure.dirac (shift v (ext c))) :=
    fun v c => (f.integrable _).smul_measure ENNReal.ofReal_ne_top
  unfold μbox
  rw [integral_finsetSum_measure fun v _ => integrable_finsetSum_measure.2 fun c _ => hint v c]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [integral_finsetSum_measure fun c _ => hint v c]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (div_nonneg (chain_nonneg hnn _ _) (sq_nonneg _)), smul_eq_mul]

theorem μbox_univ {L : ℕ} (hL : 1 ≤ L) {p : Pat (L + 2) → ℝ} (hp : Feasible (L + 1) p) :
    μbox L p Set.univ = 1 := by
  have hpos : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  simp only [μbox, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_one]
  rw [Finset.sum_congr rfl fun v _ => (ENNReal.ofReal_sum_of_nonneg fun c _ =>
    div_nonneg (chain_nonneg hp.nonneg _ _) hpos.le).symm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun v _ => Finset.sum_nonneg fun c _ =>
    div_nonneg (chain_nonneg hp.nonneg _ _) hpos.le]
  congr 1
  simp_rw [← Finset.sum_div, chain_total hp.nonneg hp.hcons hp.total]
  rw [Finset.sum_const, card_V, nsmul_eq_mul]
  push_cast
  field_simp

theorem μbox_prob {L : ℕ} (hL : 1 ≤ L) {p : Pat (L + 2) → ℝ} (hp : Feasible (L + 1) p) :
    IsProbabilityMeasure (μbox L p) := ⟨μbox_univ hL hp⟩

/-- The averaged box has density `obj p`. -/
theorem integral_dens_μbox {L : ℕ} (hL : 1 ≤ L) {p : Pat (L + 2) → ℝ} (hp : Feasible (L + 1) p) :
    ∫ ω, dens ω ∂(μbox L p) = obj p := by
  have hd := integral_μbox hp.nonneg
    (BoundedContinuousFunction.mkOfBound ⟨dens, continuous_dens⟩ 1 fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      rw [abs_le]; constructor <;> linarith [dens_nonneg x, dens_le_one x, dens_nonneg y,
        dens_le_one y])
  simp only [BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk] at hd
  rw [hd]
  have hcell : ∀ v (hv : v ∈ V L) (c : BoxPat L),
      dens (shift v (ext c)) = cellVal (c ⟨v.1.toNat, V_bound1 hv⟩ ⟨v.2.toNat, V_bound2 hv⟩) := by
    intro v hv c
    simp only [V, Finset.mem_product, Finset.mem_Icc] at hv
    simp only [dens, shift, ext, zero_add, cellAt]
    split_ifs with h
    · rfl
    · exact (h ⟨by omega, by omega, by omega, by omega⟩).elim
  have hpos : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  calc ∑ v ∈ V L, ∑ c : BoxPat L, chain p L c / (L : ℝ) ^ 2 * dens (shift v (ext c))
      = ∑ v ∈ V L, obj p / (L : ℝ) ^ 2 := by
        refine Finset.sum_congr rfl fun v hv => ?_
        simp_rw [hcell v hv, div_mul_eq_mul_div, ← Finset.sum_div, chain_cell hp]
    _ = obj p := by
        rw [Finset.sum_const, card_V, nsmul_eq_mul]; push_cast; field_simp

/-! ### Near-invariance of the averaged boxes -/

theorem mem_image_add {L : ℕ} {u w : ℤ × ℤ} : w ∈ (V L).image (· + u) ↔ w - u ∈ V L := by
  constructor
  · intro hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hw
    simpa using ha
  · intro h
    exact Finset.mem_image.2 ⟨w - u, h, by simp⟩

theorem card_sdiff_shift (L : ℕ) (u : ℤ × ℤ) (hu : u = (1, 0) ∨ u = (0, 1)) :
    ((V L).image (· + u) \ V L).card ≤ L ∧ (V L \ (V L).image (· + u)).card ≤ L := by
  have hcard1 : ∀ a : ℤ, ({a} ×ˢ Finset.Icc (1 : ℤ) L).card = L := fun a => by simp
  have hcard2 : ∀ a : ℤ, (Finset.Icc (1 : ℤ) L ×ˢ {a}).card = L := fun a => by simp
  rcases hu with rfl | rfl
  · refine ⟨(Finset.card_le_card fun w hw => ?_).trans (hcard1 ((L : ℤ) + 1)).le,
      (Finset.card_le_card fun w hw => ?_).trans (hcard1 1).le⟩
    · rw [Finset.mem_sdiff, mem_image_add] at hw
      simp only [V, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton, Prod.fst_sub,
        Prod.snd_sub] at hw ⊢
      omega
    · rw [Finset.mem_sdiff, mem_image_add] at hw
      simp only [V, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton, Prod.fst_sub,
        Prod.snd_sub] at hw ⊢
      omega
  · refine ⟨(Finset.card_le_card fun w hw => ?_).trans (hcard2 ((L : ℤ) + 1)).le,
      (Finset.card_le_card fun w hw => ?_).trans (hcard2 1).le⟩
    · rw [Finset.mem_sdiff, mem_image_add] at hw
      simp only [V, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton, Prod.fst_sub,
        Prod.snd_sub] at hw ⊢
      omega
    · rw [Finset.mem_sdiff, mem_image_add] at hw
      simp only [V, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton, Prod.fst_sub,
        Prod.snd_sub] at hw ⊢
      omega

/-- Translating by a unit vector moves the averaged box by at most `2 ‖f‖ / L`. -/
theorem near_invariant {L : ℕ} (hL : 1 ≤ L) {p : Pat (L + 2) → ℝ} (hp : Feasible (L + 1) p)
    (f : Ω2 →ᵇ ℝ) (u : ℤ × ℤ) (hu : u = (1, 0) ∨ u = (0, 1)) :
    |∫ ω, f (shift u ω) ∂(μbox L p) - ∫ ω, f ω ∂(μbox L p)| ≤ 2 * ‖f‖ / L := by
  have hpos : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  set G : ℤ × ℤ → ℝ := fun w => ∑ c : BoxPat L, chain p L c / (L : ℝ) ^ 2 * f (shift w (ext c))
  have h1 : ∫ ω, f (shift u ω) ∂(μbox L p) = ∑ v ∈ V L, G (v + u) := by
    have := integral_μbox hp.nonneg (f.compContinuous ⟨shift u, continuous_shift u⟩)
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
      shift_shift] at this
    exact this
  have h2 : ∫ ω, f ω ∂(μbox L p) = ∑ v ∈ V L, G v := integral_μbox hp.nonneg f
  have h3 : ∑ v ∈ V L, G (v + u) = ∑ w ∈ (V L).image (· + u), G w :=
    (Finset.sum_image fun a _ b _ h => add_right_cancel h).symm
  have hG : ∀ w, |G w| ≤ ‖f‖ / (L : ℝ) ^ 2 := by
    intro w
    calc |G w| ≤ ∑ c : BoxPat L, |chain p L c / (L : ℝ) ^ 2 * f (shift w (ext c))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c : BoxPat L, chain p L c / (L : ℝ) ^ 2 * ‖f‖ := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [abs_mul, abs_of_nonneg (div_nonneg (chain_nonneg hp.nonneg _ _) hpos.le)]
          exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _ |>.trans' (le_of_eq
            (Real.norm_eq_abs _).symm)) (div_nonneg (chain_nonneg hp.nonneg _ _) hpos.le)
      _ = ‖f‖ / (L : ℝ) ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.sum_div, chain_total hp.nonneg hp.hcons hp.total]
          ring
  have hS : ∀ s : Finset (ℤ × ℤ), s.card ≤ L → |∑ w ∈ s, G w| ≤ ‖f‖ / L := by
    intro s hs
    calc |∑ w ∈ s, G w| ≤ ∑ w ∈ s, |G w| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ s.card • (‖f‖ / (L : ℝ) ^ 2) := Finset.sum_le_card_nsmul _ _ _ fun w _ => hG w
      _ ≤ L • (‖f‖ / (L : ℝ) ^ 2) := by
          rw [nsmul_eq_mul, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs)
            (div_nonneg (norm_nonneg _) hpos.le)
      _ = ‖f‖ / L := by rw [nsmul_eq_mul]; field_simp
  rw [h1, h2, h3, ← Finset.sum_sdiff_sub_sum_sdiff]
  obtain ⟨hA, hB⟩ := card_sdiff_shift L u hu
  calc _ ≤ |∑ w ∈ (V L).image (· + u) \ V L, G w| + |∑ w ∈ V L \ (V L).image (· + u), G w| :=
        abs_sub _ _
    _ ≤ ‖f‖ / L + ‖f‖ / L := add_le_add (hS _ hA) (hS _ hB)
    _ = 2 * ‖f‖ / L := by ring

/-! ### Rule violations -/

/-- Pairs that violate the rule at the origin. -/
def badSet : Set Ω2 := {ω | ¬ RuleAt ω 0}

open Classical in
/-- The indicator of `badSet`, as a bounded continuous function (it only reads the `3 × 3`
window around the origin). -/
def badF : Ω2 →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun ω => if Adm (win 3 (shift (0, -1) ω)) then 0 else 1,
      (continuous_of_discreteTopology (f := fun P : Pat 3 => if Adm P then (0 : ℝ) else 1)).comp
        ((continuous_win 3).comp (continuous_shift (0, -1)))⟩ 1
    fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      split_ifs <;> norm_num

theorem badF_eq (ω : Ω2) : badF ω = badSet.indicator 1 ω := by
  classical
  simp only [badF, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk, badSet,
    Set.indicator, Set.mem_ofPred_eq, ← ruleAt_zero_iff, Pi.one_apply]
  split_ifs <;> simp_all

theorem measurableSet_badSet : MeasurableSet badSet := by
  have : badSet = (fun ω => win 3 (shift (0, -1) ω)) ⁻¹' {P | ¬ Adm P} := by
    ext ω; simp [badSet, ruleAt_zero_iff]
  rw [this]
  exact (IsClosed.preimage ((continuous_win 3).comp (continuous_shift _))
    (isClosed_discrete _)).measurableSet

theorem integral_badF (μ : Measure Ω2) [IsFiniteMeasure μ] :
    ∫ ω, badF ω ∂μ = μ.real badSet := by
  simp_rw [badF_eq]
  exact integral_indicator_one measurableSet_badSet

theorem integral_badF_μbox {L : ℕ} {p : Pat (L + 2) → ℝ} (hp : Feasible (L + 1) p) :
    ∫ ω, badF ω ∂(μbox L p) = 0 := by
  rw [integral_μbox hp.nonneg badF]
  refine Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : chain p L c = 0
  · simp [hc]
  · have hr : RuleAt (shift v (ext c)) 0 := by
      rw [ruleAt_shift, zero_add]; exact ruleAt_ext hp c hc v hv
    rw [badF_eq, Set.indicator_of_notMem (by simpa [badSet] using hr), mul_zero]

/-! ### Invariance from the two unit translations -/

theorem shift_zero : shift 0 = id := by
  funext ω; simp [shift]

theorem map_shift_add (μ : Measure Ω2) (u v : ℤ × ℤ) :
    μ.map (shift (v + u)) = (μ.map (shift v)).map (shift u) := by
  rw [Measure.map_map (measurable_shift u) (measurable_shift v)]
  congr 1
  funext ω; exact (shift_shift u v ω).symm

theorem invariant_of_gen (μ : Measure Ω2) (h1 : μ.map (shift (1, 0)) = μ)
    (h2 : μ.map (shift (0, 1)) = μ) : Invariant μ := by
  have hadd : ∀ u v, μ.map (shift u) = μ → μ.map (shift v) = μ → μ.map (shift (v + u)) = μ :=
    fun u v hu hv => by rw [map_shift_add, hv, hu]
  have hneg : ∀ u, μ.map (shift u) = μ → μ.map (shift (-u)) = μ := fun u hu => by
    conv_lhs => rw [← hu]
    rw [← map_shift_add, add_neg_cancel, shift_zero, Measure.map_id]
  have h0 : μ.map (shift 0) = μ := by rw [shift_zero, Measure.map_id]
  have hx : ∀ a : ℤ, μ.map (shift (a, 0)) = μ := by
    intro a
    induction a using Int.induction_on with
    | zero => exact h0
    | succ a ih =>
      have := hadd (1, 0) (a, 0) h1 ih
      simpa using this
    | pred a ih =>
      have := hadd (-(1, 0)) (-a, 0) (hneg _ h1) ih
      simpa [sub_eq_add_neg] using this
  have hy : ∀ b : ℤ, μ.map (shift (0, b)) = μ := by
    intro b
    induction b using Int.induction_on with
    | zero => exact h0
    | succ b ih =>
      have := hadd (0, 1) (0, b) h2 ih
      simpa using this
    | pred b ih =>
      have := hadd (-(0, 1)) (0, -b) (hneg _ h2) ih
      simpa [sub_eq_add_neg] using this
  intro u
  have := hadd (0, u.2) (u.1, 0) (hy u.2) (hx u.1)
  simpa using this

/-! ## The upper bound and the main theorem -/

theorem exists_near_opt (n : ℕ) :
    ∃ p, Feasible n p ∧ c2thin n - 1 / ((n : ℝ) + 1) < obj p := by
  obtain ⟨_, ⟨p, hp, rfl⟩, h⟩ :=
    exists_lt_of_lt_csSup (feasible_nonempty n)
      (sub_lt_self (c2thin n) (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))
  exact ⟨p, hp, h⟩

/-- Near-optimal feasible points. -/
def pbest (n : ℕ) : Pat (n + 1) → ℝ := (exists_near_opt n).choose

theorem pbest_spec (n : ℕ) :
    Feasible n (pbest n) ∧ c2thin n - 1 / ((n : ℝ) + 1) < obj (pbest n) :=
  (exists_near_opt n).choose_spec

/-- The averaged glued boxes: box parameter `L + 1`, window height `L + 3`. -/
def μseq (L : ℕ) : ProbabilityMeasure Ω2 :=
  ⟨μbox (L + 1) (pbest (L + 2)), μbox_prob (by omega) (pbest_spec (L + 2)).1⟩

theorem eq_of_mapClusterPt {μs : ℕ → ProbabilityMeasure Ω2} {μ : ProbabilityMeasure Ω2}
    (hμ : MapClusterPt μ atTop μs) {F : ProbabilityMeasure Ω2 → ℝ} (hF : Continuous F) {c : ℝ}
    (hc : Tendsto (F ∘ μs) atTop (𝓝 c)) : F μ = c := by
  have h : ClusterPt (F μ) (map (F ∘ μs) atTop) := hμ.tendsto_comp (hF.tendsto μ)
  exact eq_of_nhds_neBot (h.mono hc)

/-- **Thin windows are exact for period 2**: the LP values of the `3 × (n + 1)` pair windows
converge to the largest density of an invariant measure on period-2 orbits. -/
theorem tendsto_c2thin : Tendsto c2thin atTop (𝓝 cstar2) := by
  have hanti : Antitone c2thin := antitone_nat_of_succ_le c2thin_antitone
  have hbdd : BddBelow (Set.range c2thin) := ⟨cstar2, by rintro _ ⟨n, rfl⟩; exact cstar2_le_c2thin n⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  set Lst := ⨅ n, c2thin n with hLst
  have hge : cstar2 ≤ Lst := le_ciInf cstar2_le_c2thin
  -- the objectives of the near-optimal points converge to `Lst`
  have hobj : Tendsto (fun n => obj (pbest n)) atTop (𝓝 Lst) := by
    have hlow : Tendsto (fun n : ℕ => c2thin n - 1 / ((n : ℝ) + 1)) atTop (𝓝 Lst) := by
      simpa using hlim.sub tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hlim (fun n => (pbest_spec n).2.le)
      (fun n => obj_le_c2thin (pbest_spec n).1)
  -- a cluster point of the averaged boxes
  obtain ⟨μ, hμ⟩ := exists_clusterPt_of_compactSpace (map μseq atTop)
  have hμ' : MapClusterPt μ atTop μseq := hμ
  -- its density
  set densF : Ω2 →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨dens, continuous_dens⟩ 1
    fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      rw [abs_le]; constructor <;> linarith [dens_nonneg x, dens_le_one x, dens_nonneg y,
        dens_le_one y]
  have hdens : ∫ ω, dens ω ∂(μ : Measure Ω2) = Lst := by
    have := eq_of_mapClusterPt hμ'
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction densF) (c := Lst) ?_
    · simpa [densF] using this
    · refine (hobj.comp (tendsto_add_atTop_nat 2)).congr' (Eventually.of_forall fun L => ?_)
      simp only [Function.comp_apply, μseq, densF, BoundedContinuousFunction.mkOfBound_coe,
        ContinuousMap.coe_mk]
      exact (integral_dens_μbox (by omega) (pbest_spec (L + 2)).1).symm
  -- invariance under the unit translations
  have hgen : ∀ u : ℤ × ℤ, (u = (1, 0) ∨ u = (0, 1)) → (μ : Measure Ω2).map (shift u) = μ := by
    intro u hu
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map (measurable_shift u).aemeasurable f.continuous.aestronglyMeasurable]
    have hcont : Continuous fun ν : ProbabilityMeasure Ω2 =>
        ∫ ω, (f.compContinuous ⟨shift u, continuous_shift u⟩) ω ∂(ν : Measure Ω2) -
          ∫ ω, f ω ∂(ν : Measure Ω2) :=
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction _).sub
        (ProbabilityMeasure.continuous_integral_boundedContinuousFunction _)
    have := eq_of_mapClusterPt hμ' hcont (c := 0) ?_
    · simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] at this
      linarith
    · rw [tendsto_zero_iff_abs_tendsto_zero]
      refine squeeze_zero (fun _ => abs_nonneg _) (fun L => ?_)
        ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp
          (tendsto_add_atTop_nat 1) : Tendsto (fun L : ℕ => 2 * ‖f‖ / ((L + 1 : ℕ) : ℝ)) atTop (𝓝 0))
      simp only [Function.comp_apply, μseq, BoundedContinuousFunction.compContinuous_apply,
        ContinuousMap.coe_mk]
      exact near_invariant (by omega) (pbest_spec (L + 2)).1 f u hu
  have hinv : Invariant (μ : Measure Ω2) :=
    invariant_of_gen _ (hgen _ (Or.inl rfl)) (hgen _ (Or.inr rfl))
  -- no rule violations
  have hbad : (μ : Measure Ω2) badSet = 0 := by
    have := eq_of_mapClusterPt hμ'
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction badF) (c := 0)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun L =>
        (integral_badF_μbox (pbest_spec (L + 2)).1).symm))
    rw [integral_badF] at this
    exact (measureReal_eq_zero_iff).1 this
  have hX : (μ : Measure Ω2) X2ᶜ = 0 := by
    have hsub : X2ᶜ ⊆ ⋃ v : ℤ × ℤ, shift v ⁻¹' badSet := by
      intro ω hω
      rw [Set.mem_compl_iff, mem_X2_iff, not_forall] at hω
      obtain ⟨v, hv⟩ := hω
      exact Set.mem_iUnion.2 ⟨v, by simpa [badSet, ruleAt_shift] using hv⟩
    refine measure_mono_null hsub (measure_iUnion_null fun v => ?_)
    rw [← Measure.map_apply (measurable_shift v) measurableSet_badSet, hinv v, hbad]
  have hle : Lst ≤ cstar2 :=
    le_csSup cstar2_set_bddAbove ⟨μ, inferInstance, hinv, hX, hdens⟩
  rw [← le_antisymm hle hge]
  exact hlim

end Thin

end
