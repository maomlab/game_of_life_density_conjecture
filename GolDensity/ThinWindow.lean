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

theorem sum_law (μ : Measure Ω2) [IsProbabilityMeasure μ] (φ : Ω2 → β)
    (hφ : ∀ y, MeasurableSet (φ ⁻¹' {y})) : ∑ y, (μ (φ ⁻¹' {y})).toReal = 1 := by
  have := integral_obs μ φ hφ (fun _ => 1)
  simpa using this.symm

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

end Thin

end
