import GolDensity.HeightFunctions

/-!
# Slack is inward flux; tight sets are rigid

`paper/height_functions_period2`, `prop:slack` and `cor:rigid`.  For an orientation of the grid
and a finite set `Q`, let `inE Q` and `outE Q` be the numbers of edges between `Q` and its
complement that point into and out of `Q`, and `unused Q = ∑_{v ∈ Q} (cap v - indeg v)`.  Then
(`gauss_law`)

  `2 · #stators(Q) - 2 · #dead(Q) + 2 · unused Q = outE Q - inE Q`,

and, since `inE Q + outE Q = edgeBoundary Q` (`inE_add_outE`), the slack of HB is the inward flux
plus the unused capacity (`slack_identity`):

  `edgeBoundary Q - 2 · #stators(Q) + 2 · #dead(Q) = 2 · inE Q + 2 · unused Q`.

For a valid orientation both terms on the right are non-negative.  So if `Q` is tight (equality in
HB), every boundary edge points out of `Q` and every cell of `Q` is saturated, whatever the valid
orientation (`tight_rigid`).
-/

open Finset

namespace HalfBoundary

/-- Telescoping along one direction, exactly: the inner edges cancel and the boundary remains. -/
theorem telescope_eq (F : ℤ × ℤ → ℤ) (Q : Finset (ℤ × ℤ)) (d : ℤ × ℤ) :
    ∑ w ∈ Q, F w - ∑ w ∈ Q, F (w - d) =
      ∑ w ∈ Q.filter (fun w => w + d ∉ Q), F w -
        ∑ w ∈ Q.filter (fun w => w - d ∉ Q), F (w - d) := by
  classical
  have hinj : Function.Injective fun w : ℤ × ℤ => w - d := sub_left_injective
  set Q' := Q.image fun w => w - d with hQ'
  have hs : ∑ w ∈ Q, F (w - d) = ∑ u ∈ Q', F u :=
    (Finset.sum_image fun a _ b _ h => hinj h).symm
  have e2 : Q' \ Q = (Q.filter fun w => w - d ∉ Q).image (fun w => w - d) := by
    ext u
    simp only [hQ', mem_sdiff, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hu⟩; exact ⟨a, ⟨ha, hu⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hu⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hu⟩
  have hs2 : ∑ w ∈ Q.filter (fun w => w - d ∉ Q), F (w - d) = ∑ u ∈ Q' \ Q, F u := by
    rw [e2]; exact (Finset.sum_image fun a _ b _ h => hinj h).symm
  have e1 : Q.filter (fun w => w + d ∉ Q) = Q \ Q' := by
    ext w
    simp only [hQ', mem_sdiff, mem_image, mem_filter]
    constructor
    · rintro ⟨hw, hd⟩
      refine ⟨hw, ?_⟩
      rintro ⟨a, ha, h⟩
      apply hd
      have : a = w + d := by rw [← h]; abel
      rwa [← this]
    · rintro ⟨hw, hn⟩
      refine ⟨hw, fun h => hn ⟨w + d, h, by abel⟩⟩
  rw [hs, hs2, e1]
  have a1 := Finset.sum_inter_add_sum_sdiff Q Q' F
  have a2 := Finset.sum_inter_add_sum_sdiff Q' Q F
  rw [Finset.inter_comm Q' Q] at a2
  linarith

/-- Boundary edges pointing out of `Q`. -/
def outE (oH oV : ℤ × ℤ → Bool) (Q : Finset (ℤ × ℤ)) : ℕ :=
  (Q.filter fun w => w + (0, 1) ∉ Q ∧ oH w = true).card +
    (Q.filter fun w => w - (0, 1) ∉ Q ∧ oH (w - (0, 1)) = false).card +
    (Q.filter fun w => w + (1, 0) ∉ Q ∧ oV w = true).card +
    (Q.filter fun w => w - (1, 0) ∉ Q ∧ oV (w - (1, 0)) = false).card

/-- Boundary edges pointing into `Q`. -/
def inE (oH oV : ℤ × ℤ → Bool) (Q : Finset (ℤ × ℤ)) : ℕ :=
  (Q.filter fun w => w + (0, 1) ∉ Q ∧ oH w = false).card +
    (Q.filter fun w => w - (0, 1) ∉ Q ∧ oH (w - (0, 1)) = true).card +
    (Q.filter fun w => w + (1, 0) ∉ Q ∧ oV w = false).card +
    (Q.filter fun w => w - (1, 0) ∉ Q ∧ oV (w - (1, 0)) = true).card

/-- Unused capacity in `Q`. -/
def unused (x : Config) (oH oV : ℤ × ℤ → Bool) (Q : Finset (ℤ × ℤ)) : ℤ :=
  ∑ v ∈ Q, ((cap x v : ℤ) - indeg oH oV v)

theorem card_split (Q : Finset (ℤ × ℤ)) (P : ℤ × ℤ → Prop) [DecidablePred P] (b : ℤ × ℤ → Bool) :
    (Q.filter fun w => P w ∧ b w = true).card + (Q.filter fun w => P w ∧ b w = false).card =
      (Q.filter P).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := Q.filter P) (fun w => b w = true),
    Finset.filter_filter, Finset.filter_filter]
  congr 2

theorem inE_add_outE (oH oV : ℤ × ℤ → Bool) (Q : Finset (ℤ × ℤ)) :
    inE oH oV Q + outE oH oV Q = edgeBoundary Q := by
  unfold inE outE edgeBoundary
  have h1 := card_split Q (fun w => w + (0, 1) ∉ Q) oH
  have h2 := card_split Q (fun w => w - (0, 1) ∉ Q) (fun w => oH (w - (0, 1)))
  have h3 := card_split Q (fun w => w + (1, 0) ∉ Q) oV
  have h4 := card_split Q (fun w => w - (1, 0) ∉ Q) (fun w => oV (w - (1, 0)))
  omega

/-- The sum of `sgn ∘ b` over a filtered set: cards of the two parts. -/
theorem sum_sgn_split (Q : Finset (ℤ × ℤ)) (P : ℤ × ℤ → Prop) [DecidablePred P] (b : ℤ × ℤ → Bool) :
    ∑ w ∈ Q.filter P, sgn (b w) =
      ((Q.filter fun w => P w ∧ b w = true).card : ℤ) - (Q.filter fun w => P w ∧ b w = false).card := by
  rw [card_filter_int, card_filter_int, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hp : P w <;> cases b w <;> simp [hp, sgn]

/-- The divergence of the orientation at a cell is `4 - 2 · indeg`. -/
theorem div_eq (oH oV : ℤ × ℤ → Bool) (v : ℤ × ℤ) :
    sgn (oH v) + sgn (oV v) - sgn (oH (v - (0, 1))) - sgn (oV (v - (1, 0))) =
      4 - 2 * (indeg oH oV v : ℤ) := by
  rw [indeg_eq]
  unfold sgn bi
  cases oH v <;> cases oV v <;> cases oH (v - (0, 1)) <;> cases oV (v - (1, 0)) <;> simp

/-- `need = 4 - 2 · cap`. -/
theorem need_eq_cap (x : Config) (v : ℤ × ℤ) : need x v = 4 - 2 * (cap x v : ℤ) := by
  unfold need cap
  cases x v <;> cases life x v <;> simp

/-- **Gauss's law**: the total charge in `Q` plus twice the unused capacity is the net outward flux. -/
theorem gauss_law (x : Config) (oH oV : ℤ × ℤ → Bool) (Q : Finset (ℤ × ℤ)) :
    2 * ((Q.filter fun v => x v = true ∧ life x v = true).card : ℤ) -
        2 * ((Q.filter fun v => x v = false ∧ life x v = false).card : ℤ) + 2 * unused x oH oV Q =
      (outE oH oV Q : ℤ) - inE oH oV Q := by
  have hdiv : ∑ v ∈ Q, (sgn (oH v) + sgn (oV v) - sgn (oH (v - (0, 1))) - sgn (oV (v - (1, 0)))) =
      ∑ v ∈ Q, need x v + 2 * unused x oH oV Q := by
    unfold unused
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [div_eq, need_eq_cap]; ring
  rw [sum_need] at hdiv
  have e : ∑ v ∈ Q, (sgn (oH v) + sgn (oV v) - sgn (oH (v - (0, 1))) - sgn (oV (v - (1, 0)))) =
      (∑ v ∈ Q, sgn (oH v) - ∑ v ∈ Q, sgn (oH (v - (0, 1)))) +
        (∑ v ∈ Q, sgn (oV v) - ∑ v ∈ Q, sgn (oV (v - (1, 0)))) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
  rw [e, telescope_eq (fun v => sgn (oH v)) Q (0, 1), telescope_eq (fun v => sgn (oV v)) Q (1, 0),
    sum_sgn_split Q _ oH, sum_sgn_split Q _ oV,
    sum_sgn_split Q (fun w => w - (0, 1) ∉ Q) (fun w => oH (w - (0, 1))),
    sum_sgn_split Q (fun w => w - (1, 0) ∉ Q) (fun w => oV (w - (1, 0)))] at hdiv
  unfold outE inE
  push_cast
  linarith

/-- **Slack is inward flux plus unused capacity.**  Twice the slack of HB on `Q` equals twice the
number of boundary edges pointing into `Q` plus twice the unused capacity of `Q`. -/
theorem slack_identity (x : Config) (oH oV : ℤ × ℤ → Bool) (Q : Finset (ℤ × ℤ)) :
    (edgeBoundary Q : ℤ) - 2 * ((Q.filter fun v => x v = true ∧ life x v = true).card : ℤ) +
        2 * ((Q.filter fun v => x v = false ∧ life x v = false).card : ℤ) =
      2 * (inE oH oV Q : ℤ) + 2 * unused x oH oV Q := by
  have h1 := gauss_law x oH oV Q
  have h2 : (inE oH oV Q : ℤ) + outE oH oV Q = edgeBoundary Q := by
    exact_mod_cast inE_add_outE oH oV Q
  linarith

theorem unused_nonneg {x : Config} (O : HBOrientation x) (Q : Finset (ℤ × ℤ)) :
    0 ≤ unused x O.oH O.oV Q :=
  Finset.sum_nonneg fun v _ => by have := O.le_cap v; omega

/-- **Tight sets are rigid.**  If `Q` is tight (`2 · #stators(Q) = 2 · #dead(Q) + edgeBoundary Q`),
then in every valid orientation every edge between `Q` and its complement points out of `Q` and
every cell of `Q` receives exactly `cap` edges. -/
theorem tight_rigid {x : Config} (O : HBOrientation x) (Q : Finset (ℤ × ℤ))
    (htight : 2 * (Q.filter fun v => x v = true ∧ life x v = true).card =
      2 * (Q.filter fun v => x v = false ∧ life x v = false).card + edgeBoundary Q) :
    inE O.oH O.oV Q = 0 ∧ (∀ v ∈ Q, indeg O.oH O.oV v = cap x v) ∧
      ∀ w ∈ Q, (w + (0, 1) ∉ Q → O.oH w = true) ∧ (w - (0, 1) ∉ Q → O.oH (w - (0, 1)) = false) ∧
        (w + (1, 0) ∉ Q → O.oV w = true) ∧ (w - (1, 0) ∉ Q → O.oV (w - (1, 0)) = false) := by
  have hs := slack_identity x O.oH O.oV Q
  have ht : (edgeBoundary Q : ℤ) - 2 * ((Q.filter fun v => x v = true ∧ life x v = true).card : ℤ) +
      2 * ((Q.filter fun v => x v = false ∧ life x v = false).card : ℤ) = 0 := by
    have : (2 * (Q.filter fun v => x v = true ∧ life x v = true).card : ℤ) =
        2 * (Q.filter fun v => x v = false ∧ life x v = false).card + edgeBoundary Q := by
      exact_mod_cast htight
    linarith
  have hu := unused_nonneg O Q
  have hin : inE O.oH O.oV Q = 0 := by
    have : (inE O.oH O.oV Q : ℤ) = 0 := by
      have := Nat.cast_nonneg (α := ℤ) (inE O.oH O.oV Q); linarith
    exact_mod_cast this
  have hu0 : unused x O.oH O.oV Q = 0 := by
    have := Nat.cast_nonneg (α := ℤ) (inE O.oH O.oV Q); linarith
  refine ⟨hin, ?_, ?_⟩
  · intro v hv
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => by
      have := O.le_cap w; omega : ∀ w ∈ Q, (0 : ℤ) ≤ (cap x w : ℤ) - indeg O.oH O.oV w)).1 hu0 v hv
    omega
  · intro w hw
    unfold inE at hin
    have z1 := Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 (by omega :
      (Q.filter fun w => w + (0, 1) ∉ Q ∧ O.oH w = false).card = 0)) hw
    have z2 := Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 (by omega :
      (Q.filter fun w => w - (0, 1) ∉ Q ∧ O.oH (w - (0, 1)) = true).card = 0)) hw
    have z3 := Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 (by omega :
      (Q.filter fun w => w + (1, 0) ∉ Q ∧ O.oV w = false).card = 0)) hw
    have z4 := Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 (by omega :
      (Q.filter fun w => w - (1, 0) ∉ Q ∧ O.oV (w - (1, 0)) = true).card = 0)) hw
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · cases hb : O.oH w
      · exact absurd ⟨h, hb⟩ z1
      · rfl
    · cases hb : O.oH (w - (0, 1))
      · rfl
      · exact absurd ⟨h, hb⟩ z2
    · cases hb : O.oV w
      · exact absurd ⟨h, hb⟩ z3
      · rfl
    · cases hb : O.oV (w - (1, 0))
      · rfl
      · exact absurd ⟨h, hb⟩ z4

end HalfBoundary
