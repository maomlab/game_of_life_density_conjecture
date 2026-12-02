import Mathlib

/-!
# Bounded measurable sub-actions bound every invariant measure (ROADMAP track B, B.3)

The window LPs search for *continuous* potentials `g` with
`1_S - 1_D ≤ ∑ᵢ (g ∘ σᵢ - g)` pointwise; the fakes show that no continuous `g` on enumerable
windows reaches 1/2. The lemma below shows that a *bounded measurable* `g` suffices as well: for
every probability (indeed finite) measure invariant under the maps `σᵢ`, the inequality integrates
to `μ(S) ≤ μ(D)`. Nothing about the maps is used beyond measure preservation, so the statement is
abstract (a configuration space with its shifts is one instance).
-/

open MeasureTheory

namespace GolDensity.Subaction

variable {X ι : Type*} [MeasurableSpace X]

/-- A bounded measurable function is integrable against a finite measure. -/
theorem integrable_of_bounded (μ : Measure X) [IsFiniteMeasure μ] {g : X → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using hC x)

/-- The coboundary `g ∘ σ - g` of a bounded measurable `g` integrates to zero against an invariant
finite measure. -/
theorem integral_coboundary (μ : Measure X) [IsFiniteMeasure μ] {σ : X → X}
    (hσ : MeasurePreserving σ μ μ) {g : X → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    ∫ x, (g (σ x) - g x) ∂μ = 0 := by
  have hgi := integrable_of_bounded μ hg hC
  have hgσ : Integrable (fun x => g (σ x)) μ := by
    have := hσ.integrable_comp hgi.aestronglyMeasurable
    exact this.mpr hgi
  rw [integral_sub hgσ hgi]
  have : ∫ x, g (σ x) ∂μ = ∫ x, g x ∂μ := by
    have h := integral_map hσ.measurable.aemeasurable (μ := μ) (f := g)
      (by rw [hσ.map_eq]; exact hg.aestronglyMeasurable)
    rw [hσ.map_eq] at h
    exact h.symm
  rw [this, sub_self]

/-- **Lemma B.3.** If `f ≤ ∑ᵢ (g ∘ σᵢ - g)` pointwise for a bounded measurable `g`, then
`∫ f dμ ≤ 0` for every finite measure `μ` invariant under all the `σᵢ`. -/
theorem integral_le_zero_of_subaction (μ : Measure X) [IsFiniteMeasure μ] (s : Finset ι)
    (σ : ι → X → X) (hσ : ∀ i ∈ s, MeasurePreserving (σ i) μ μ) {g : X → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) {f : X → ℝ} (hf : Integrable f μ)
    (hfg : ∀ x, f x ≤ ∑ i ∈ s, (g (σ i x) - g x)) :
    ∫ x, f x ∂μ ≤ 0 := by
  have hgi := integrable_of_bounded μ hg hC
  have hterm : ∀ i ∈ s, Integrable (fun x => g (σ i x) - g x) μ := by
    intro i hi
    have hgσ : Integrable (fun x => g (σ i x)) μ :=
      ((hσ i hi).integrable_comp hgi.aestronglyMeasurable).mpr hgi
    exact hgσ.sub hgi
  have hsum : Integrable (fun x => ∑ i ∈ s, (g (σ i x) - g x)) μ := integrable_finsetSum s hterm
  calc ∫ x, f x ∂μ ≤ ∫ x, ∑ i ∈ s, (g (σ i x) - g x) ∂μ := integral_mono hf hsum hfg
    _ = ∑ i ∈ s, ∫ x, (g (σ i x) - g x) ∂μ := integral_finsetSum s hterm
    _ = 0 := Finset.sum_eq_zero fun i hi => integral_coboundary μ (hσ i hi) hg hC

/-- **B.3 for densities.** If `1_S - 1_D ≤ ∑ᵢ (g ∘ σᵢ - g)` pointwise for a bounded measurable
`g` and measurable sets `S`, `D`, then `μ(S) ≤ μ(D)` for every finite invariant measure. -/
theorem measure_le_of_subaction (μ : Measure X) [IsFiniteMeasure μ] (s : Finset ι)
    (σ : ι → X → X) (hσ : ∀ i ∈ s, MeasurePreserving (σ i) μ μ) {g : X → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) {S D : Set X} (hS : MeasurableSet S) (hD : MeasurableSet D)
    (h : ∀ x, S.indicator (fun _ => (1 : ℝ)) x - D.indicator (fun _ => (1 : ℝ)) x ≤
      ∑ i ∈ s, (g (σ i x) - g x)) :
    μ.real S ≤ μ.real D := by
  have iS : Integrable (fun x => S.indicator (fun _ => (1 : ℝ)) x) μ :=
    (integrable_const (1 : ℝ)).indicator hS
  have iD : Integrable (fun x => D.indicator (fun _ => (1 : ℝ)) x) μ :=
    (integrable_const (1 : ℝ)).indicator hD
  have := integral_le_zero_of_subaction μ s σ hσ hg hC (f := fun x =>
    S.indicator (fun _ => (1 : ℝ)) x - D.indicator (fun _ => (1 : ℝ)) x) (iS.sub iD) h
  rw [integral_sub iS iD, integral_indicator_const _ hS, integral_indicator_const _ hD] at this
  simp only [smul_eq_mul, mul_one] at this
  linarith

end GolDensity.Subaction
