import GolDensity.HalfBoundaryFlow

/-!
# The still-life flow works away from rotors

The local flow rule of `HalfBoundary` (each orthogonal edge carries `-1`, `0` or `1` half-unit as a
function of the `3 × 4` block around it) was checked on every 21-cell plus that is consistent with
a still life.  That check only uses the cells of the plus: if the 21 cells of the plus around `w`
are unchanged by one Life step, the plus is consistent with a still life, and the net outflow of
`w` satisfies the node conditions of HB (`net_bounds_of_locally_still`).  No other assumption on
the configuration is needed.

For a period-2 configuration (phases `x`, `life x`) the hypothesis says that the plus around `w`
contains no rotor.  So the still-life rule, applied to either phase, leaves charge only at cells
within distance 2 of a rotor: the difficulty of HB for period 2 lives in the rotor zone
(`ROADMAP.md`, track B).  (On all 440 known density-1/2 configurations the charge is within
distance 1 of a rotor, `search/rotor_zone.py`.)
-/

open Finset Bitslice Matching

namespace HalfBoundary

/-- A plus whose cells are unchanged by one Life step is consistent with a still life. -/
theorem consP_rd_of_locally_still (x : Config) (w : ℤ × ℤ)
    (hrf : ∀ i < 21, life x (w + pc i) = x (w + pc i)) : consP (rd x w) := by
  intro i hi
  obtain ⟨b1, b2, b3⟩ := cntIn_bounds x w hi
  have hl := hrf i hi
  rw [life_apply] at hl
  constructor
  · intro hv
    have hv' : x (w + pc i) = true := hv
    rw [hv'] at hl
    simp only [lifeRule, ite_true, Bool.or_eq_true, beq_iff_eq] at hl
    omega
  · intro hv h0
    have hv' : x (w + pc i) = false := hv
    rw [hv'] at hl
    simp only [lifeRule, Bool.false_eq_true, ite_false, beq_eq_false_iff_ne, ne_eq] at hl
    rw [b3 h0]
    exact hl

/-- **The still-life rule away from rotors.**  If the 21 cells of the plus around `w` are unchanged
by one Life step, the net outflow of `w` under the still-life flow rule is at least `2` half-units
if `w` is live and between `-2` and `0` if it is dead. -/
theorem net_bounds_of_locally_still (x : Config) (w : ℤ × ℤ)
    (hrf : ∀ i < 21, life x (w + pc i) = x (w + pc i)) :
    (x w = true → 2 ≤ net x w) ∧ (x w = false → -2 ≤ net x w ∧ net x w ≤ 0) := by
  have h := patch_net (rd x w) (consP_rd_of_locally_still x w hrf)
  rw [netP_rd] at h
  have hc : rd x w 4 = x w := by rw [rd, pc_centre, add_zero]
  rw [hc] at h
  exact h

end HalfBoundary

open HalfBoundary in
/-- **Period 2: the HB node conditions hold away from rotors.**  In a configuration `x` with
`life (life x) = x`, if no cell of the plus around `w` is a rotor (each is live in both phases or
dead in both), the still-life flow rule applied to the phase `x` meets the HB node condition at
`w`: net outflow `≥ 2` at a stator, `≥ -2` at a cell dead in both phases. -/
theorem period2_need_le_net_of_rotorFree (x : Config) (w : ℤ × ℤ)
    (hrf : ∀ i < 21, life x (w + pc i) = x (w + pc i)) : need x w ≤ net x w := by
  have h := net_bounds_of_locally_still x w hrf
  have hw := hrf 4 (by norm_num)
  rw [pc_centre, add_zero] at hw
  unfold need
  rw [hw]
  cases hx : x w
  · simp only [Bool.false_eq_true, ite_false, and_self, ite_true]
    exact (h.2 hx).1
  · simp only [and_self, ite_true]
    exact h.1 hx
