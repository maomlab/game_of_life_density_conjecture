import GolDensity.HalfBoundaryP2

/-!
# A half-unit flow gives HB, hence the period-2 density bound

An *HB flow* for a period-2 configuration (phases `x`, `life x`) is an integer flow on the
orthogonal edges, in half-units, with every edge carrying at most one half-unit, whose net outflow
is at least `2` at every stator, at least `-2` at every dead cell and at least `0` at every rotor.
Only these lower bounds are needed: summing the net outflow over a finite set `Q`, the inner edges
cancel and the boundary edges carry at most `edgeBoundary Q`, while the lower bounds sum to
`2 · #stators(Q) − 2 · #dead(Q)` (`HBp2_of_flow`).  With `period2_density_of_half_boundary`, the
existence of an HB flow bounds the density by `1/2` (`period2_density_of_flow`).

This is the interface for a proof of the period-2 conjecture through HB: construct the flow, for
instance as a local rule plus a repair of bounded range (`ROADMAP.md`, track B).
-/

open Finset

namespace HalfBoundary

/-- Lower bound of the net outflow: 2 at stators, -2 at dead cells, 0 at rotors. -/
def need (x : Config) (v : ℤ × ℤ) : ℤ :=
  if x v = true ∧ life x v = true then 2 else if x v = false ∧ life x v = false then -2 else 0

/-- An HB flow for the period-2 configuration with phases `x`, `life x`. -/
structure HBFlow (x : Config) where
  fH : ℤ × ℤ → ℤ
  fV : ℤ × ℤ → ℤ
  boundH : ∀ v, -1 ≤ fH v ∧ fH v ≤ 1
  boundV : ∀ v, -1 ≤ fV v ∧ fV v ≤ 1
  net : ∀ v, need x v ≤ fH v + fV v - fH (v - (0, 1)) - fV (v - (1, 0))

theorem sum_need (x : Config) (Q : Finset (ℤ × ℤ)) :
    ∑ v ∈ Q, need x v = 2 * ((Q.filter fun v => x v = true ∧ life x v = true).card : ℤ) -
      2 * ((Q.filter fun v => x v = false ∧ life x v = false).card : ℤ) := by
  rw [card_filter_int, card_filter_int, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold need
  cases x v <;> cases life x v <;> simp

/-- **An HB flow gives HB.** -/
theorem HBp2_of_flow (x : Config) (F : HBFlow x) : HBp2 x := by
  intro Q
  have t1 := telescope F.fH F.boundH Q (0, 1)
  have t2 := telescope F.fV F.boundV Q (1, 0)
  have hsum : ∑ v ∈ Q, need x v ≤ ∑ v ∈ Q, (F.fH v + F.fV v - F.fH (v - (0, 1)) - F.fV (v - (1, 0))) :=
    Finset.sum_le_sum fun v _ => F.net v
  have e : ∑ v ∈ Q, (F.fH v + F.fV v - F.fH (v - (0, 1)) - F.fV (v - (1, 0))) =
      (∑ v ∈ Q, F.fH v - ∑ v ∈ Q, F.fH (v - (0, 1))) + (∑ v ∈ Q, F.fV v - ∑ v ∈ Q, F.fV (v - (1, 0))) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  rw [e, sum_need] at hsum
  have hb : (edgeBoundary Q : ℤ) = ((Q.filter fun w => w + (0, 1) ∉ Q).card : ℤ) +
      (Q.filter fun w => w - (0, 1) ∉ Q).card + (Q.filter fun w => w + (1, 0) ∉ Q).card +
      (Q.filter fun w => w - (1, 0) ∉ Q).card := by
    unfold edgeBoundary; push_cast; ring
  have : 2 * ((Q.filter fun v => x v = true ∧ life x v = true).card : ℤ) ≤
      2 * ((Q.filter fun v => x v = false ∧ life x v = false).card : ℤ) + edgeBoundary Q := by
    rw [hb]; linarith
  exact_mod_cast this

end HalfBoundary

open HalfBoundary in
/-- **A half-unit flow bounds the period-2 density.**  If a period-2 configuration admits an HB
flow, its density is at most `1/2`. -/
theorem period2_density_of_flow (x : Config) (F : HBFlow x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℤ × ℤ, phaseAvgDensity x 2 v n ≤ 1 / 2 + ε :=
  period2_density_of_half_boundary x (HBp2_of_flow x F)
