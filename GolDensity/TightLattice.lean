import GolDensity.HeightFunctionsSlack

/-!
# Tight sets form a lattice (uncrossing)

`paper/height_functions_period2`, q:point.  Given a valid orientation, a finite set `Q` is tight
(equality in HB) exactly when no boundary edge points into `Q` and every cell of `Q` is saturated
(`tight_iff`; one direction is `tight_rigid`).  Both conditions are preserved by unions and
intersections, so tight sets are closed under `∪` and `∩` (`tight_union`, `tight_inter`).  For
instance, two crossing tight bands meet in a finite tight rectangle.
-/

open Finset

namespace HalfBoundary

/-- Tightness: equality in HB. -/
def Tight (x : Config) (Q : Finset (ℤ × ℤ)) : Prop :=
  2 * (Q.filter fun v => x v = true ∧ life x v = true).card =
    2 * (Q.filter fun v => x v = false ∧ life x v = false).card + edgeBoundary Q

/-- No boundary edge points into `Q`. -/
def NoInEdges (oH oV : ℤ × ℤ → Bool) (Q : Finset (ℤ × ℤ)) : Prop :=
  ∀ w ∈ Q, (w + (0, 1) ∉ Q → oH w = true) ∧ (w - (0, 1) ∉ Q → oH (w - (0, 1)) = false) ∧
    (w + (1, 0) ∉ Q → oV w = true) ∧ (w - (1, 0) ∉ Q → oV (w - (1, 0)) = false)

theorem inE_eq_zero_of_noInEdges {oH oV : ℤ × ℤ → Bool} {Q : Finset (ℤ × ℤ)}
    (h : NoInEdges oH oV Q) : inE oH oV Q = 0 := by
  unfold inE
  have e1 : (Q.filter fun w => w + (0, 1) ∉ Q ∧ oH w = false) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun w hw ⟨hn, hb⟩ => by
      have := (h w hw).1 hn; rw [this] at hb; exact Bool.noConfusion hb
  have e2 : (Q.filter fun w => w - (0, 1) ∉ Q ∧ oH (w - (0, 1)) = true) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun w hw ⟨hn, hb⟩ => by
      have := (h w hw).2.1 hn; rw [this] at hb; exact Bool.noConfusion hb
  have e3 : (Q.filter fun w => w + (1, 0) ∉ Q ∧ oV w = false) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun w hw ⟨hn, hb⟩ => by
      have := (h w hw).2.2.1 hn; rw [this] at hb; exact Bool.noConfusion hb
  have e4 : (Q.filter fun w => w - (1, 0) ∉ Q ∧ oV (w - (1, 0)) = true) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun w hw ⟨hn, hb⟩ => by
      have := (h w hw).2.2.2 hn; rw [this] at hb; exact Bool.noConfusion hb
  rw [e1, e2, e3, e4]; rfl

/-- **Tight ⇔ no inward edge and saturated**, for any valid orientation. -/
theorem tight_iff {x : Config} (O : HBOrientation x) (Q : Finset (ℤ × ℤ)) :
    Tight x Q ↔ NoInEdges O.oH O.oV Q ∧ ∀ v ∈ Q, indeg O.oH O.oV v = cap x v := by
  constructor
  · intro ht
    obtain ⟨_, hsat, hno⟩ := tight_rigid O Q ht
    exact ⟨hno, hsat⟩
  · rintro ⟨hno, hsat⟩
    have hs := slack_identity x O.oH O.oV Q
    have hin : (inE O.oH O.oV Q : ℤ) = 0 := by exact_mod_cast inE_eq_zero_of_noInEdges hno
    have hu : unused x O.oH O.oV Q = 0 :=
      Finset.sum_eq_zero fun v hv => by rw [hsat v hv]; ring
    unfold Tight
    have : (2 * (Q.filter fun v => x v = true ∧ life x v = true).card : ℤ) =
        2 * (Q.filter fun v => x v = false ∧ life x v = false).card + edgeBoundary Q := by
      linarith
    exact_mod_cast this

theorem noInEdges_union {oH oV : ℤ × ℤ → Bool} {Q₁ Q₂ : Finset (ℤ × ℤ)}
    (h₁ : NoInEdges oH oV Q₁) (h₂ : NoInEdges oH oV Q₂) : NoInEdges oH oV (Q₁ ∪ Q₂) := by
  intro w hw
  simp only [Finset.mem_union, not_or] at hw ⊢
  rcases hw with hw | hw
  · obtain ⟨a, b, c, d⟩ := h₁ w hw
    exact ⟨fun h => a h.1, fun h => b h.1, fun h => c h.1, fun h => d h.1⟩
  · obtain ⟨a, b, c, d⟩ := h₂ w hw
    exact ⟨fun h => a h.2, fun h => b h.2, fun h => c h.2, fun h => d h.2⟩

theorem noInEdges_inter {oH oV : ℤ × ℤ → Bool} {Q₁ Q₂ : Finset (ℤ × ℤ)}
    (h₁ : NoInEdges oH oV Q₁) (h₂ : NoInEdges oH oV Q₂) : NoInEdges oH oV (Q₁ ∩ Q₂) := by
  intro w hw
  rw [Finset.mem_inter] at hw
  obtain ⟨a₁, b₁, c₁, d₁⟩ := h₁ w hw.1
  obtain ⟨a₂, b₂, c₂, d₂⟩ := h₂ w hw.2
  simp only [Finset.mem_inter, not_and_or]
  refine ⟨fun h => h.elim a₁ a₂, fun h => h.elim b₁ b₂, fun h => h.elim c₁ c₂,
    fun h => h.elim d₁ d₂⟩

/-- **Uncrossing**: if `x` has a valid orientation, the union of two tight sets is tight. -/
theorem tight_union {x : Config} (O : HBOrientation x) {Q₁ Q₂ : Finset (ℤ × ℤ)}
    (h₁ : Tight x Q₁) (h₂ : Tight x Q₂) : Tight x (Q₁ ∪ Q₂) := by
  rw [tight_iff O] at h₁ h₂ ⊢
  refine ⟨noInEdges_union h₁.1 h₂.1, fun v hv => ?_⟩
  rcases Finset.mem_union.1 hv with hv | hv
  · exact h₁.2 v hv
  · exact h₂.2 v hv

/-- **Uncrossing**: if `x` has a valid orientation, the intersection of two tight sets is tight. -/
theorem tight_inter {x : Config} (O : HBOrientation x) {Q₁ Q₂ : Finset (ℤ × ℤ)}
    (h₁ : Tight x Q₁) (h₂ : Tight x Q₂) : Tight x (Q₁ ∩ Q₂) := by
  rw [tight_iff O] at h₁ h₂ ⊢
  exact ⟨noInEdges_inter h₁.1 h₂.1, fun v hv => h₁.2 v (Finset.mem_inter.1 hv).1⟩

end HalfBoundary
