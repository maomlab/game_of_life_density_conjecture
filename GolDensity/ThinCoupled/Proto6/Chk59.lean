import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB59_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 0, r2, r3, r4, r5]) - hH (keyL [59, 0, r2, r3, r4, r5]) +
      hV (keyT [59, 0, r2, r3, r4, r5]) - hV (keyB [59, 0, r2, r3, r4, r5]) + FzF zq [59, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_0 :
    ∀ r2, r2 < 64 → allowed (code3 59 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 0, r2, r3, r4, r5]) - hH (keyL [59, 0, r2, r3, r4, r5]) +
      hV (keyT [59, 0, r2, r3, r4, r5]) - hV (keyB [59, 0, r2, r3, r4, r5]) + FzF zq [59, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_0 = true := by decide +kernel
  simp only [chkB59_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 1, r2, r3, r4, r5]) - hH (keyL [59, 1, r2, r3, r4, r5]) +
      hV (keyT [59, 1, r2, r3, r4, r5]) - hV (keyB [59, 1, r2, r3, r4, r5]) + FzF zq [59, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_1 :
    ∀ r2, r2 < 64 → allowed (code3 59 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 1, r2, r3, r4, r5]) - hH (keyL [59, 1, r2, r3, r4, r5]) +
      hV (keyT [59, 1, r2, r3, r4, r5]) - hV (keyB [59, 1, r2, r3, r4, r5]) + FzF zq [59, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_1 = true := by decide +kernel
  simp only [chkB59_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 2, r2, r3, r4, r5]) - hH (keyL [59, 2, r2, r3, r4, r5]) +
      hV (keyT [59, 2, r2, r3, r4, r5]) - hV (keyB [59, 2, r2, r3, r4, r5]) + FzF zq [59, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_2 :
    ∀ r2, r2 < 64 → allowed (code3 59 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 2, r2, r3, r4, r5]) - hH (keyL [59, 2, r2, r3, r4, r5]) +
      hV (keyT [59, 2, r2, r3, r4, r5]) - hV (keyB [59, 2, r2, r3, r4, r5]) + FzF zq [59, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_2 = true := by decide +kernel
  simp only [chkB59_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 3, r2, r3, r4, r5]) - hH (keyL [59, 3, r2, r3, r4, r5]) +
      hV (keyT [59, 3, r2, r3, r4, r5]) - hV (keyB [59, 3, r2, r3, r4, r5]) + FzF zq [59, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_3 :
    ∀ r2, r2 < 64 → allowed (code3 59 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 3, r2, r3, r4, r5]) - hH (keyL [59, 3, r2, r3, r4, r5]) +
      hV (keyT [59, 3, r2, r3, r4, r5]) - hV (keyB [59, 3, r2, r3, r4, r5]) + FzF zq [59, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_3 = true := by decide +kernel
  simp only [chkB59_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 4, r2, r3, r4, r5]) - hH (keyL [59, 4, r2, r3, r4, r5]) +
      hV (keyT [59, 4, r2, r3, r4, r5]) - hV (keyB [59, 4, r2, r3, r4, r5]) + FzF zq [59, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_4 :
    ∀ r2, r2 < 64 → allowed (code3 59 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 4, r2, r3, r4, r5]) - hH (keyL [59, 4, r2, r3, r4, r5]) +
      hV (keyT [59, 4, r2, r3, r4, r5]) - hV (keyB [59, 4, r2, r3, r4, r5]) + FzF zq [59, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_4 = true := by decide +kernel
  simp only [chkB59_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 5, r2, r3, r4, r5]) - hH (keyL [59, 5, r2, r3, r4, r5]) +
      hV (keyT [59, 5, r2, r3, r4, r5]) - hV (keyB [59, 5, r2, r3, r4, r5]) + FzF zq [59, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_5 :
    ∀ r2, r2 < 64 → allowed (code3 59 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 5, r2, r3, r4, r5]) - hH (keyL [59, 5, r2, r3, r4, r5]) +
      hV (keyT [59, 5, r2, r3, r4, r5]) - hV (keyB [59, 5, r2, r3, r4, r5]) + FzF zq [59, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_5 = true := by decide +kernel
  simp only [chkB59_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 6, r2, r3, r4, r5]) - hH (keyL [59, 6, r2, r3, r4, r5]) +
      hV (keyT [59, 6, r2, r3, r4, r5]) - hV (keyB [59, 6, r2, r3, r4, r5]) + FzF zq [59, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_6 :
    ∀ r2, r2 < 64 → allowed (code3 59 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 6, r2, r3, r4, r5]) - hH (keyL [59, 6, r2, r3, r4, r5]) +
      hV (keyT [59, 6, r2, r3, r4, r5]) - hV (keyB [59, 6, r2, r3, r4, r5]) + FzF zq [59, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_6 = true := by decide +kernel
  simp only [chkB59_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 7, r2, r3, r4, r5]) - hH (keyL [59, 7, r2, r3, r4, r5]) +
      hV (keyT [59, 7, r2, r3, r4, r5]) - hV (keyB [59, 7, r2, r3, r4, r5]) + FzF zq [59, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_7 :
    ∀ r2, r2 < 64 → allowed (code3 59 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 7, r2, r3, r4, r5]) - hH (keyL [59, 7, r2, r3, r4, r5]) +
      hV (keyT [59, 7, r2, r3, r4, r5]) - hV (keyB [59, 7, r2, r3, r4, r5]) + FzF zq [59, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_7 = true := by decide +kernel
  simp only [chkB59_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 8, r2, r3, r4, r5]) - hH (keyL [59, 8, r2, r3, r4, r5]) +
      hV (keyT [59, 8, r2, r3, r4, r5]) - hV (keyB [59, 8, r2, r3, r4, r5]) + FzF zq [59, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_8 :
    ∀ r2, r2 < 64 → allowed (code3 59 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 8, r2, r3, r4, r5]) - hH (keyL [59, 8, r2, r3, r4, r5]) +
      hV (keyT [59, 8, r2, r3, r4, r5]) - hV (keyB [59, 8, r2, r3, r4, r5]) + FzF zq [59, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_8 = true := by decide +kernel
  simp only [chkB59_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 9, r2, r3, r4, r5]) - hH (keyL [59, 9, r2, r3, r4, r5]) +
      hV (keyT [59, 9, r2, r3, r4, r5]) - hV (keyB [59, 9, r2, r3, r4, r5]) + FzF zq [59, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_9 :
    ∀ r2, r2 < 64 → allowed (code3 59 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 9, r2, r3, r4, r5]) - hH (keyL [59, 9, r2, r3, r4, r5]) +
      hV (keyT [59, 9, r2, r3, r4, r5]) - hV (keyB [59, 9, r2, r3, r4, r5]) + FzF zq [59, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_9 = true := by decide +kernel
  simp only [chkB59_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 10, r2, r3, r4, r5]) - hH (keyL [59, 10, r2, r3, r4, r5]) +
      hV (keyT [59, 10, r2, r3, r4, r5]) - hV (keyB [59, 10, r2, r3, r4, r5]) + FzF zq [59, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_10 :
    ∀ r2, r2 < 64 → allowed (code3 59 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 10, r2, r3, r4, r5]) - hH (keyL [59, 10, r2, r3, r4, r5]) +
      hV (keyT [59, 10, r2, r3, r4, r5]) - hV (keyB [59, 10, r2, r3, r4, r5]) + FzF zq [59, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_10 = true := by decide +kernel
  simp only [chkB59_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 11, r2, r3, r4, r5]) - hH (keyL [59, 11, r2, r3, r4, r5]) +
      hV (keyT [59, 11, r2, r3, r4, r5]) - hV (keyB [59, 11, r2, r3, r4, r5]) + FzF zq [59, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_11 :
    ∀ r2, r2 < 64 → allowed (code3 59 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 11, r2, r3, r4, r5]) - hH (keyL [59, 11, r2, r3, r4, r5]) +
      hV (keyT [59, 11, r2, r3, r4, r5]) - hV (keyB [59, 11, r2, r3, r4, r5]) + FzF zq [59, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_11 = true := by decide +kernel
  simp only [chkB59_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 12, r2, r3, r4, r5]) - hH (keyL [59, 12, r2, r3, r4, r5]) +
      hV (keyT [59, 12, r2, r3, r4, r5]) - hV (keyB [59, 12, r2, r3, r4, r5]) + FzF zq [59, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_12 :
    ∀ r2, r2 < 64 → allowed (code3 59 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 12, r2, r3, r4, r5]) - hH (keyL [59, 12, r2, r3, r4, r5]) +
      hV (keyT [59, 12, r2, r3, r4, r5]) - hV (keyB [59, 12, r2, r3, r4, r5]) + FzF zq [59, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_12 = true := by decide +kernel
  simp only [chkB59_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 13, r2, r3, r4, r5]) - hH (keyL [59, 13, r2, r3, r4, r5]) +
      hV (keyT [59, 13, r2, r3, r4, r5]) - hV (keyB [59, 13, r2, r3, r4, r5]) + FzF zq [59, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_13 :
    ∀ r2, r2 < 64 → allowed (code3 59 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 13, r2, r3, r4, r5]) - hH (keyL [59, 13, r2, r3, r4, r5]) +
      hV (keyT [59, 13, r2, r3, r4, r5]) - hV (keyB [59, 13, r2, r3, r4, r5]) + FzF zq [59, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_13 = true := by decide +kernel
  simp only [chkB59_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 14, r2, r3, r4, r5]) - hH (keyL [59, 14, r2, r3, r4, r5]) +
      hV (keyT [59, 14, r2, r3, r4, r5]) - hV (keyB [59, 14, r2, r3, r4, r5]) + FzF zq [59, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_14 :
    ∀ r2, r2 < 64 → allowed (code3 59 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 14, r2, r3, r4, r5]) - hH (keyL [59, 14, r2, r3, r4, r5]) +
      hV (keyT [59, 14, r2, r3, r4, r5]) - hV (keyB [59, 14, r2, r3, r4, r5]) + FzF zq [59, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_14 = true := by decide +kernel
  simp only [chkB59_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 15, r2, r3, r4, r5]) - hH (keyL [59, 15, r2, r3, r4, r5]) +
      hV (keyT [59, 15, r2, r3, r4, r5]) - hV (keyB [59, 15, r2, r3, r4, r5]) + FzF zq [59, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_15 :
    ∀ r2, r2 < 64 → allowed (code3 59 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 15, r2, r3, r4, r5]) - hH (keyL [59, 15, r2, r3, r4, r5]) +
      hV (keyT [59, 15, r2, r3, r4, r5]) - hV (keyB [59, 15, r2, r3, r4, r5]) + FzF zq [59, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_15 = true := by decide +kernel
  simp only [chkB59_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 16, r2, r3, r4, r5]) - hH (keyL [59, 16, r2, r3, r4, r5]) +
      hV (keyT [59, 16, r2, r3, r4, r5]) - hV (keyB [59, 16, r2, r3, r4, r5]) + FzF zq [59, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_16 :
    ∀ r2, r2 < 64 → allowed (code3 59 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 16, r2, r3, r4, r5]) - hH (keyL [59, 16, r2, r3, r4, r5]) +
      hV (keyT [59, 16, r2, r3, r4, r5]) - hV (keyB [59, 16, r2, r3, r4, r5]) + FzF zq [59, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_16 = true := by decide +kernel
  simp only [chkB59_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 17, r2, r3, r4, r5]) - hH (keyL [59, 17, r2, r3, r4, r5]) +
      hV (keyT [59, 17, r2, r3, r4, r5]) - hV (keyB [59, 17, r2, r3, r4, r5]) + FzF zq [59, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_17 :
    ∀ r2, r2 < 64 → allowed (code3 59 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 17, r2, r3, r4, r5]) - hH (keyL [59, 17, r2, r3, r4, r5]) +
      hV (keyT [59, 17, r2, r3, r4, r5]) - hV (keyB [59, 17, r2, r3, r4, r5]) + FzF zq [59, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_17 = true := by decide +kernel
  simp only [chkB59_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 18, r2, r3, r4, r5]) - hH (keyL [59, 18, r2, r3, r4, r5]) +
      hV (keyT [59, 18, r2, r3, r4, r5]) - hV (keyB [59, 18, r2, r3, r4, r5]) + FzF zq [59, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_18 :
    ∀ r2, r2 < 64 → allowed (code3 59 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 18, r2, r3, r4, r5]) - hH (keyL [59, 18, r2, r3, r4, r5]) +
      hV (keyT [59, 18, r2, r3, r4, r5]) - hV (keyB [59, 18, r2, r3, r4, r5]) + FzF zq [59, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_18 = true := by decide +kernel
  simp only [chkB59_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 19, r2, r3, r4, r5]) - hH (keyL [59, 19, r2, r3, r4, r5]) +
      hV (keyT [59, 19, r2, r3, r4, r5]) - hV (keyB [59, 19, r2, r3, r4, r5]) + FzF zq [59, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_19 :
    ∀ r2, r2 < 64 → allowed (code3 59 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 19, r2, r3, r4, r5]) - hH (keyL [59, 19, r2, r3, r4, r5]) +
      hV (keyT [59, 19, r2, r3, r4, r5]) - hV (keyB [59, 19, r2, r3, r4, r5]) + FzF zq [59, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_19 = true := by decide +kernel
  simp only [chkB59_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 20, r2, r3, r4, r5]) - hH (keyL [59, 20, r2, r3, r4, r5]) +
      hV (keyT [59, 20, r2, r3, r4, r5]) - hV (keyB [59, 20, r2, r3, r4, r5]) + FzF zq [59, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_20 :
    ∀ r2, r2 < 64 → allowed (code3 59 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 20, r2, r3, r4, r5]) - hH (keyL [59, 20, r2, r3, r4, r5]) +
      hV (keyT [59, 20, r2, r3, r4, r5]) - hV (keyB [59, 20, r2, r3, r4, r5]) + FzF zq [59, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_20 = true := by decide +kernel
  simp only [chkB59_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 21, r2, r3, r4, r5]) - hH (keyL [59, 21, r2, r3, r4, r5]) +
      hV (keyT [59, 21, r2, r3, r4, r5]) - hV (keyB [59, 21, r2, r3, r4, r5]) + FzF zq [59, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_21 :
    ∀ r2, r2 < 64 → allowed (code3 59 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 21, r2, r3, r4, r5]) - hH (keyL [59, 21, r2, r3, r4, r5]) +
      hV (keyT [59, 21, r2, r3, r4, r5]) - hV (keyB [59, 21, r2, r3, r4, r5]) + FzF zq [59, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_21 = true := by decide +kernel
  simp only [chkB59_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 22, r2, r3, r4, r5]) - hH (keyL [59, 22, r2, r3, r4, r5]) +
      hV (keyT [59, 22, r2, r3, r4, r5]) - hV (keyB [59, 22, r2, r3, r4, r5]) + FzF zq [59, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_22 :
    ∀ r2, r2 < 64 → allowed (code3 59 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 22, r2, r3, r4, r5]) - hH (keyL [59, 22, r2, r3, r4, r5]) +
      hV (keyT [59, 22, r2, r3, r4, r5]) - hV (keyB [59, 22, r2, r3, r4, r5]) + FzF zq [59, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_22 = true := by decide +kernel
  simp only [chkB59_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 23, r2, r3, r4, r5]) - hH (keyL [59, 23, r2, r3, r4, r5]) +
      hV (keyT [59, 23, r2, r3, r4, r5]) - hV (keyB [59, 23, r2, r3, r4, r5]) + FzF zq [59, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_23 :
    ∀ r2, r2 < 64 → allowed (code3 59 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 23, r2, r3, r4, r5]) - hH (keyL [59, 23, r2, r3, r4, r5]) +
      hV (keyT [59, 23, r2, r3, r4, r5]) - hV (keyB [59, 23, r2, r3, r4, r5]) + FzF zq [59, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_23 = true := by decide +kernel
  simp only [chkB59_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 24, r2, r3, r4, r5]) - hH (keyL [59, 24, r2, r3, r4, r5]) +
      hV (keyT [59, 24, r2, r3, r4, r5]) - hV (keyB [59, 24, r2, r3, r4, r5]) + FzF zq [59, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_24 :
    ∀ r2, r2 < 64 → allowed (code3 59 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 24, r2, r3, r4, r5]) - hH (keyL [59, 24, r2, r3, r4, r5]) +
      hV (keyT [59, 24, r2, r3, r4, r5]) - hV (keyB [59, 24, r2, r3, r4, r5]) + FzF zq [59, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_24 = true := by decide +kernel
  simp only [chkB59_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 25, r2, r3, r4, r5]) - hH (keyL [59, 25, r2, r3, r4, r5]) +
      hV (keyT [59, 25, r2, r3, r4, r5]) - hV (keyB [59, 25, r2, r3, r4, r5]) + FzF zq [59, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_25 :
    ∀ r2, r2 < 64 → allowed (code3 59 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 25, r2, r3, r4, r5]) - hH (keyL [59, 25, r2, r3, r4, r5]) +
      hV (keyT [59, 25, r2, r3, r4, r5]) - hV (keyB [59, 25, r2, r3, r4, r5]) + FzF zq [59, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_25 = true := by decide +kernel
  simp only [chkB59_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 26, r2, r3, r4, r5]) - hH (keyL [59, 26, r2, r3, r4, r5]) +
      hV (keyT [59, 26, r2, r3, r4, r5]) - hV (keyB [59, 26, r2, r3, r4, r5]) + FzF zq [59, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_26 :
    ∀ r2, r2 < 64 → allowed (code3 59 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 26, r2, r3, r4, r5]) - hH (keyL [59, 26, r2, r3, r4, r5]) +
      hV (keyT [59, 26, r2, r3, r4, r5]) - hV (keyB [59, 26, r2, r3, r4, r5]) + FzF zq [59, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_26 = true := by decide +kernel
  simp only [chkB59_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 27, r2, r3, r4, r5]) - hH (keyL [59, 27, r2, r3, r4, r5]) +
      hV (keyT [59, 27, r2, r3, r4, r5]) - hV (keyB [59, 27, r2, r3, r4, r5]) + FzF zq [59, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_27 :
    ∀ r2, r2 < 64 → allowed (code3 59 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 27, r2, r3, r4, r5]) - hH (keyL [59, 27, r2, r3, r4, r5]) +
      hV (keyT [59, 27, r2, r3, r4, r5]) - hV (keyB [59, 27, r2, r3, r4, r5]) + FzF zq [59, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_27 = true := by decide +kernel
  simp only [chkB59_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 28, r2, r3, r4, r5]) - hH (keyL [59, 28, r2, r3, r4, r5]) +
      hV (keyT [59, 28, r2, r3, r4, r5]) - hV (keyB [59, 28, r2, r3, r4, r5]) + FzF zq [59, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_28 :
    ∀ r2, r2 < 64 → allowed (code3 59 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 28, r2, r3, r4, r5]) - hH (keyL [59, 28, r2, r3, r4, r5]) +
      hV (keyT [59, 28, r2, r3, r4, r5]) - hV (keyB [59, 28, r2, r3, r4, r5]) + FzF zq [59, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_28 = true := by decide +kernel
  simp only [chkB59_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 29, r2, r3, r4, r5]) - hH (keyL [59, 29, r2, r3, r4, r5]) +
      hV (keyT [59, 29, r2, r3, r4, r5]) - hV (keyB [59, 29, r2, r3, r4, r5]) + FzF zq [59, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_29 :
    ∀ r2, r2 < 64 → allowed (code3 59 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 29, r2, r3, r4, r5]) - hH (keyL [59, 29, r2, r3, r4, r5]) +
      hV (keyT [59, 29, r2, r3, r4, r5]) - hV (keyB [59, 29, r2, r3, r4, r5]) + FzF zq [59, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_29 = true := by decide +kernel
  simp only [chkB59_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 30, r2, r3, r4, r5]) - hH (keyL [59, 30, r2, r3, r4, r5]) +
      hV (keyT [59, 30, r2, r3, r4, r5]) - hV (keyB [59, 30, r2, r3, r4, r5]) + FzF zq [59, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_30 :
    ∀ r2, r2 < 64 → allowed (code3 59 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 30, r2, r3, r4, r5]) - hH (keyL [59, 30, r2, r3, r4, r5]) +
      hV (keyT [59, 30, r2, r3, r4, r5]) - hV (keyB [59, 30, r2, r3, r4, r5]) + FzF zq [59, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_30 = true := by decide +kernel
  simp only [chkB59_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 31, r2, r3, r4, r5]) - hH (keyL [59, 31, r2, r3, r4, r5]) +
      hV (keyT [59, 31, r2, r3, r4, r5]) - hV (keyB [59, 31, r2, r3, r4, r5]) + FzF zq [59, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_31 :
    ∀ r2, r2 < 64 → allowed (code3 59 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 31, r2, r3, r4, r5]) - hH (keyL [59, 31, r2, r3, r4, r5]) +
      hV (keyT [59, 31, r2, r3, r4, r5]) - hV (keyB [59, 31, r2, r3, r4, r5]) + FzF zq [59, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_31 = true := by decide +kernel
  simp only [chkB59_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 32, r2, r3, r4, r5]) - hH (keyL [59, 32, r2, r3, r4, r5]) +
      hV (keyT [59, 32, r2, r3, r4, r5]) - hV (keyB [59, 32, r2, r3, r4, r5]) + FzF zq [59, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_32 :
    ∀ r2, r2 < 64 → allowed (code3 59 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 32, r2, r3, r4, r5]) - hH (keyL [59, 32, r2, r3, r4, r5]) +
      hV (keyT [59, 32, r2, r3, r4, r5]) - hV (keyB [59, 32, r2, r3, r4, r5]) + FzF zq [59, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_32 = true := by decide +kernel
  simp only [chkB59_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 33, r2, r3, r4, r5]) - hH (keyL [59, 33, r2, r3, r4, r5]) +
      hV (keyT [59, 33, r2, r3, r4, r5]) - hV (keyB [59, 33, r2, r3, r4, r5]) + FzF zq [59, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_33 :
    ∀ r2, r2 < 64 → allowed (code3 59 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 33, r2, r3, r4, r5]) - hH (keyL [59, 33, r2, r3, r4, r5]) +
      hV (keyT [59, 33, r2, r3, r4, r5]) - hV (keyB [59, 33, r2, r3, r4, r5]) + FzF zq [59, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_33 = true := by decide +kernel
  simp only [chkB59_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 34, r2, r3, r4, r5]) - hH (keyL [59, 34, r2, r3, r4, r5]) +
      hV (keyT [59, 34, r2, r3, r4, r5]) - hV (keyB [59, 34, r2, r3, r4, r5]) + FzF zq [59, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_34 :
    ∀ r2, r2 < 64 → allowed (code3 59 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 34, r2, r3, r4, r5]) - hH (keyL [59, 34, r2, r3, r4, r5]) +
      hV (keyT [59, 34, r2, r3, r4, r5]) - hV (keyB [59, 34, r2, r3, r4, r5]) + FzF zq [59, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_34 = true := by decide +kernel
  simp only [chkB59_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 35, r2, r3, r4, r5]) - hH (keyL [59, 35, r2, r3, r4, r5]) +
      hV (keyT [59, 35, r2, r3, r4, r5]) - hV (keyB [59, 35, r2, r3, r4, r5]) + FzF zq [59, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_35 :
    ∀ r2, r2 < 64 → allowed (code3 59 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 35, r2, r3, r4, r5]) - hH (keyL [59, 35, r2, r3, r4, r5]) +
      hV (keyT [59, 35, r2, r3, r4, r5]) - hV (keyB [59, 35, r2, r3, r4, r5]) + FzF zq [59, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_35 = true := by decide +kernel
  simp only [chkB59_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 36, r2, r3, r4, r5]) - hH (keyL [59, 36, r2, r3, r4, r5]) +
      hV (keyT [59, 36, r2, r3, r4, r5]) - hV (keyB [59, 36, r2, r3, r4, r5]) + FzF zq [59, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_36 :
    ∀ r2, r2 < 64 → allowed (code3 59 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 36, r2, r3, r4, r5]) - hH (keyL [59, 36, r2, r3, r4, r5]) +
      hV (keyT [59, 36, r2, r3, r4, r5]) - hV (keyB [59, 36, r2, r3, r4, r5]) + FzF zq [59, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_36 = true := by decide +kernel
  simp only [chkB59_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 37, r2, r3, r4, r5]) - hH (keyL [59, 37, r2, r3, r4, r5]) +
      hV (keyT [59, 37, r2, r3, r4, r5]) - hV (keyB [59, 37, r2, r3, r4, r5]) + FzF zq [59, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_37 :
    ∀ r2, r2 < 64 → allowed (code3 59 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 37, r2, r3, r4, r5]) - hH (keyL [59, 37, r2, r3, r4, r5]) +
      hV (keyT [59, 37, r2, r3, r4, r5]) - hV (keyB [59, 37, r2, r3, r4, r5]) + FzF zq [59, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_37 = true := by decide +kernel
  simp only [chkB59_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 38, r2, r3, r4, r5]) - hH (keyL [59, 38, r2, r3, r4, r5]) +
      hV (keyT [59, 38, r2, r3, r4, r5]) - hV (keyB [59, 38, r2, r3, r4, r5]) + FzF zq [59, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_38 :
    ∀ r2, r2 < 64 → allowed (code3 59 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 38, r2, r3, r4, r5]) - hH (keyL [59, 38, r2, r3, r4, r5]) +
      hV (keyT [59, 38, r2, r3, r4, r5]) - hV (keyB [59, 38, r2, r3, r4, r5]) + FzF zq [59, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_38 = true := by decide +kernel
  simp only [chkB59_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 39, r2, r3, r4, r5]) - hH (keyL [59, 39, r2, r3, r4, r5]) +
      hV (keyT [59, 39, r2, r3, r4, r5]) - hV (keyB [59, 39, r2, r3, r4, r5]) + FzF zq [59, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_39 :
    ∀ r2, r2 < 64 → allowed (code3 59 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 39, r2, r3, r4, r5]) - hH (keyL [59, 39, r2, r3, r4, r5]) +
      hV (keyT [59, 39, r2, r3, r4, r5]) - hV (keyB [59, 39, r2, r3, r4, r5]) + FzF zq [59, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_39 = true := by decide +kernel
  simp only [chkB59_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 40, r2, r3, r4, r5]) - hH (keyL [59, 40, r2, r3, r4, r5]) +
      hV (keyT [59, 40, r2, r3, r4, r5]) - hV (keyB [59, 40, r2, r3, r4, r5]) + FzF zq [59, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_40 :
    ∀ r2, r2 < 64 → allowed (code3 59 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 40, r2, r3, r4, r5]) - hH (keyL [59, 40, r2, r3, r4, r5]) +
      hV (keyT [59, 40, r2, r3, r4, r5]) - hV (keyB [59, 40, r2, r3, r4, r5]) + FzF zq [59, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_40 = true := by decide +kernel
  simp only [chkB59_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 41, r2, r3, r4, r5]) - hH (keyL [59, 41, r2, r3, r4, r5]) +
      hV (keyT [59, 41, r2, r3, r4, r5]) - hV (keyB [59, 41, r2, r3, r4, r5]) + FzF zq [59, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_41 :
    ∀ r2, r2 < 64 → allowed (code3 59 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 41, r2, r3, r4, r5]) - hH (keyL [59, 41, r2, r3, r4, r5]) +
      hV (keyT [59, 41, r2, r3, r4, r5]) - hV (keyB [59, 41, r2, r3, r4, r5]) + FzF zq [59, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_41 = true := by decide +kernel
  simp only [chkB59_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 42, r2, r3, r4, r5]) - hH (keyL [59, 42, r2, r3, r4, r5]) +
      hV (keyT [59, 42, r2, r3, r4, r5]) - hV (keyB [59, 42, r2, r3, r4, r5]) + FzF zq [59, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_42 :
    ∀ r2, r2 < 64 → allowed (code3 59 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 42, r2, r3, r4, r5]) - hH (keyL [59, 42, r2, r3, r4, r5]) +
      hV (keyT [59, 42, r2, r3, r4, r5]) - hV (keyB [59, 42, r2, r3, r4, r5]) + FzF zq [59, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_42 = true := by decide +kernel
  simp only [chkB59_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 43, r2, r3, r4, r5]) - hH (keyL [59, 43, r2, r3, r4, r5]) +
      hV (keyT [59, 43, r2, r3, r4, r5]) - hV (keyB [59, 43, r2, r3, r4, r5]) + FzF zq [59, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_43 :
    ∀ r2, r2 < 64 → allowed (code3 59 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 43, r2, r3, r4, r5]) - hH (keyL [59, 43, r2, r3, r4, r5]) +
      hV (keyT [59, 43, r2, r3, r4, r5]) - hV (keyB [59, 43, r2, r3, r4, r5]) + FzF zq [59, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_43 = true := by decide +kernel
  simp only [chkB59_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 44, r2, r3, r4, r5]) - hH (keyL [59, 44, r2, r3, r4, r5]) +
      hV (keyT [59, 44, r2, r3, r4, r5]) - hV (keyB [59, 44, r2, r3, r4, r5]) + FzF zq [59, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_44 :
    ∀ r2, r2 < 64 → allowed (code3 59 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 44, r2, r3, r4, r5]) - hH (keyL [59, 44, r2, r3, r4, r5]) +
      hV (keyT [59, 44, r2, r3, r4, r5]) - hV (keyB [59, 44, r2, r3, r4, r5]) + FzF zq [59, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_44 = true := by decide +kernel
  simp only [chkB59_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 45, r2, r3, r4, r5]) - hH (keyL [59, 45, r2, r3, r4, r5]) +
      hV (keyT [59, 45, r2, r3, r4, r5]) - hV (keyB [59, 45, r2, r3, r4, r5]) + FzF zq [59, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_45 :
    ∀ r2, r2 < 64 → allowed (code3 59 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 45, r2, r3, r4, r5]) - hH (keyL [59, 45, r2, r3, r4, r5]) +
      hV (keyT [59, 45, r2, r3, r4, r5]) - hV (keyB [59, 45, r2, r3, r4, r5]) + FzF zq [59, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_45 = true := by decide +kernel
  simp only [chkB59_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 46, r2, r3, r4, r5]) - hH (keyL [59, 46, r2, r3, r4, r5]) +
      hV (keyT [59, 46, r2, r3, r4, r5]) - hV (keyB [59, 46, r2, r3, r4, r5]) + FzF zq [59, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_46 :
    ∀ r2, r2 < 64 → allowed (code3 59 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 46, r2, r3, r4, r5]) - hH (keyL [59, 46, r2, r3, r4, r5]) +
      hV (keyT [59, 46, r2, r3, r4, r5]) - hV (keyB [59, 46, r2, r3, r4, r5]) + FzF zq [59, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_46 = true := by decide +kernel
  simp only [chkB59_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 47, r2, r3, r4, r5]) - hH (keyL [59, 47, r2, r3, r4, r5]) +
      hV (keyT [59, 47, r2, r3, r4, r5]) - hV (keyB [59, 47, r2, r3, r4, r5]) + FzF zq [59, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_47 :
    ∀ r2, r2 < 64 → allowed (code3 59 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 47, r2, r3, r4, r5]) - hH (keyL [59, 47, r2, r3, r4, r5]) +
      hV (keyT [59, 47, r2, r3, r4, r5]) - hV (keyB [59, 47, r2, r3, r4, r5]) + FzF zq [59, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_47 = true := by decide +kernel
  simp only [chkB59_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 48, r2, r3, r4, r5]) - hH (keyL [59, 48, r2, r3, r4, r5]) +
      hV (keyT [59, 48, r2, r3, r4, r5]) - hV (keyB [59, 48, r2, r3, r4, r5]) + FzF zq [59, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_48 :
    ∀ r2, r2 < 64 → allowed (code3 59 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 48, r2, r3, r4, r5]) - hH (keyL [59, 48, r2, r3, r4, r5]) +
      hV (keyT [59, 48, r2, r3, r4, r5]) - hV (keyB [59, 48, r2, r3, r4, r5]) + FzF zq [59, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_48 = true := by decide +kernel
  simp only [chkB59_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 49, r2, r3, r4, r5]) - hH (keyL [59, 49, r2, r3, r4, r5]) +
      hV (keyT [59, 49, r2, r3, r4, r5]) - hV (keyB [59, 49, r2, r3, r4, r5]) + FzF zq [59, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_49 :
    ∀ r2, r2 < 64 → allowed (code3 59 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 49, r2, r3, r4, r5]) - hH (keyL [59, 49, r2, r3, r4, r5]) +
      hV (keyT [59, 49, r2, r3, r4, r5]) - hV (keyB [59, 49, r2, r3, r4, r5]) + FzF zq [59, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_49 = true := by decide +kernel
  simp only [chkB59_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 50, r2, r3, r4, r5]) - hH (keyL [59, 50, r2, r3, r4, r5]) +
      hV (keyT [59, 50, r2, r3, r4, r5]) - hV (keyB [59, 50, r2, r3, r4, r5]) + FzF zq [59, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_50 :
    ∀ r2, r2 < 64 → allowed (code3 59 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 50, r2, r3, r4, r5]) - hH (keyL [59, 50, r2, r3, r4, r5]) +
      hV (keyT [59, 50, r2, r3, r4, r5]) - hV (keyB [59, 50, r2, r3, r4, r5]) + FzF zq [59, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_50 = true := by decide +kernel
  simp only [chkB59_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 51, r2, r3, r4, r5]) - hH (keyL [59, 51, r2, r3, r4, r5]) +
      hV (keyT [59, 51, r2, r3, r4, r5]) - hV (keyB [59, 51, r2, r3, r4, r5]) + FzF zq [59, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_51 :
    ∀ r2, r2 < 64 → allowed (code3 59 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 51, r2, r3, r4, r5]) - hH (keyL [59, 51, r2, r3, r4, r5]) +
      hV (keyT [59, 51, r2, r3, r4, r5]) - hV (keyB [59, 51, r2, r3, r4, r5]) + FzF zq [59, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_51 = true := by decide +kernel
  simp only [chkB59_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 52, r2, r3, r4, r5]) - hH (keyL [59, 52, r2, r3, r4, r5]) +
      hV (keyT [59, 52, r2, r3, r4, r5]) - hV (keyB [59, 52, r2, r3, r4, r5]) + FzF zq [59, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_52 :
    ∀ r2, r2 < 64 → allowed (code3 59 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 52, r2, r3, r4, r5]) - hH (keyL [59, 52, r2, r3, r4, r5]) +
      hV (keyT [59, 52, r2, r3, r4, r5]) - hV (keyB [59, 52, r2, r3, r4, r5]) + FzF zq [59, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_52 = true := by decide +kernel
  simp only [chkB59_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 53, r2, r3, r4, r5]) - hH (keyL [59, 53, r2, r3, r4, r5]) +
      hV (keyT [59, 53, r2, r3, r4, r5]) - hV (keyB [59, 53, r2, r3, r4, r5]) + FzF zq [59, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_53 :
    ∀ r2, r2 < 64 → allowed (code3 59 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 53, r2, r3, r4, r5]) - hH (keyL [59, 53, r2, r3, r4, r5]) +
      hV (keyT [59, 53, r2, r3, r4, r5]) - hV (keyB [59, 53, r2, r3, r4, r5]) + FzF zq [59, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_53 = true := by decide +kernel
  simp only [chkB59_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 54, r2, r3, r4, r5]) - hH (keyL [59, 54, r2, r3, r4, r5]) +
      hV (keyT [59, 54, r2, r3, r4, r5]) - hV (keyB [59, 54, r2, r3, r4, r5]) + FzF zq [59, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_54 :
    ∀ r2, r2 < 64 → allowed (code3 59 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 54, r2, r3, r4, r5]) - hH (keyL [59, 54, r2, r3, r4, r5]) +
      hV (keyT [59, 54, r2, r3, r4, r5]) - hV (keyB [59, 54, r2, r3, r4, r5]) + FzF zq [59, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_54 = true := by decide +kernel
  simp only [chkB59_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 55, r2, r3, r4, r5]) - hH (keyL [59, 55, r2, r3, r4, r5]) +
      hV (keyT [59, 55, r2, r3, r4, r5]) - hV (keyB [59, 55, r2, r3, r4, r5]) + FzF zq [59, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_55 :
    ∀ r2, r2 < 64 → allowed (code3 59 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 55, r2, r3, r4, r5]) - hH (keyL [59, 55, r2, r3, r4, r5]) +
      hV (keyT [59, 55, r2, r3, r4, r5]) - hV (keyB [59, 55, r2, r3, r4, r5]) + FzF zq [59, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_55 = true := by decide +kernel
  simp only [chkB59_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 56, r2, r3, r4, r5]) - hH (keyL [59, 56, r2, r3, r4, r5]) +
      hV (keyT [59, 56, r2, r3, r4, r5]) - hV (keyB [59, 56, r2, r3, r4, r5]) + FzF zq [59, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_56 :
    ∀ r2, r2 < 64 → allowed (code3 59 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 56, r2, r3, r4, r5]) - hH (keyL [59, 56, r2, r3, r4, r5]) +
      hV (keyT [59, 56, r2, r3, r4, r5]) - hV (keyB [59, 56, r2, r3, r4, r5]) + FzF zq [59, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_56 = true := by decide +kernel
  simp only [chkB59_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 57, r2, r3, r4, r5]) - hH (keyL [59, 57, r2, r3, r4, r5]) +
      hV (keyT [59, 57, r2, r3, r4, r5]) - hV (keyB [59, 57, r2, r3, r4, r5]) + FzF zq [59, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_57 :
    ∀ r2, r2 < 64 → allowed (code3 59 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 57, r2, r3, r4, r5]) - hH (keyL [59, 57, r2, r3, r4, r5]) +
      hV (keyT [59, 57, r2, r3, r4, r5]) - hV (keyB [59, 57, r2, r3, r4, r5]) + FzF zq [59, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_57 = true := by decide +kernel
  simp only [chkB59_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 58, r2, r3, r4, r5]) - hH (keyL [59, 58, r2, r3, r4, r5]) +
      hV (keyT [59, 58, r2, r3, r4, r5]) - hV (keyB [59, 58, r2, r3, r4, r5]) + FzF zq [59, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_58 :
    ∀ r2, r2 < 64 → allowed (code3 59 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 58, r2, r3, r4, r5]) - hH (keyL [59, 58, r2, r3, r4, r5]) +
      hV (keyT [59, 58, r2, r3, r4, r5]) - hV (keyB [59, 58, r2, r3, r4, r5]) + FzF zq [59, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_58 = true := by decide +kernel
  simp only [chkB59_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 59, r2, r3, r4, r5]) - hH (keyL [59, 59, r2, r3, r4, r5]) +
      hV (keyT [59, 59, r2, r3, r4, r5]) - hV (keyB [59, 59, r2, r3, r4, r5]) + FzF zq [59, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_59 :
    ∀ r2, r2 < 64 → allowed (code3 59 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 59, r2, r3, r4, r5]) - hH (keyL [59, 59, r2, r3, r4, r5]) +
      hV (keyT [59, 59, r2, r3, r4, r5]) - hV (keyB [59, 59, r2, r3, r4, r5]) + FzF zq [59, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_59 = true := by decide +kernel
  simp only [chkB59_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 60, r2, r3, r4, r5]) - hH (keyL [59, 60, r2, r3, r4, r5]) +
      hV (keyT [59, 60, r2, r3, r4, r5]) - hV (keyB [59, 60, r2, r3, r4, r5]) + FzF zq [59, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_60 :
    ∀ r2, r2 < 64 → allowed (code3 59 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 60, r2, r3, r4, r5]) - hH (keyL [59, 60, r2, r3, r4, r5]) +
      hV (keyT [59, 60, r2, r3, r4, r5]) - hV (keyB [59, 60, r2, r3, r4, r5]) + FzF zq [59, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_60 = true := by decide +kernel
  simp only [chkB59_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 61, r2, r3, r4, r5]) - hH (keyL [59, 61, r2, r3, r4, r5]) +
      hV (keyT [59, 61, r2, r3, r4, r5]) - hV (keyB [59, 61, r2, r3, r4, r5]) + FzF zq [59, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_61 :
    ∀ r2, r2 < 64 → allowed (code3 59 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 61, r2, r3, r4, r5]) - hH (keyL [59, 61, r2, r3, r4, r5]) +
      hV (keyT [59, 61, r2, r3, r4, r5]) - hV (keyB [59, 61, r2, r3, r4, r5]) + FzF zq [59, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_61 = true := by decide +kernel
  simp only [chkB59_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 62, r2, r3, r4, r5]) - hH (keyL [59, 62, r2, r3, r4, r5]) +
      hV (keyT [59, 62, r2, r3, r4, r5]) - hV (keyB [59, 62, r2, r3, r4, r5]) + FzF zq [59, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_62 :
    ∀ r2, r2 < 64 → allowed (code3 59 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 62, r2, r3, r4, r5]) - hH (keyL [59, 62, r2, r3, r4, r5]) +
      hV (keyT [59, 62, r2, r3, r4, r5]) - hV (keyB [59, 62, r2, r3, r4, r5]) + FzF zq [59, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_62 = true := by decide +kernel
  simp only [chkB59_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB59_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 59 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [59, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 63, r2, r3, r4, r5]) - hH (keyL [59, 63, r2, r3, r4, r5]) +
      hV (keyT [59, 63, r2, r3, r4, r5]) - hV (keyB [59, 63, r2, r3, r4, r5]) + FzF zq [59, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk59_63 :
    ∀ r2, r2 < 64 → allowed (code3 59 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, 63, r2, r3, r4, r5]) - hH (keyL [59, 63, r2, r3, r4, r5]) +
      hV (keyT [59, 63, r2, r3, r4, r5]) - hV (keyB [59, 63, r2, r3, r4, r5]) + FzF zq [59, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB59_63 = true := by decide +kernel
  simp only [chkB59_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 59 satisfies the certificate inequality. -/
theorem chk59 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 59 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [59, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [59, r1, r2, r3, r4, r5]) - hH (keyL [59, r1, r2, r3, r4, r5]) +
      hV (keyT [59, r1, r2, r3, r4, r5]) - hV (keyB [59, r1, r2, r3, r4, r5]) + FzF zq [59, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk59_0
  · exact chk59_1
  · exact chk59_2
  · exact chk59_3
  · exact chk59_4
  · exact chk59_5
  · exact chk59_6
  · exact chk59_7
  · exact chk59_8
  · exact chk59_9
  · exact chk59_10
  · exact chk59_11
  · exact chk59_12
  · exact chk59_13
  · exact chk59_14
  · exact chk59_15
  · exact chk59_16
  · exact chk59_17
  · exact chk59_18
  · exact chk59_19
  · exact chk59_20
  · exact chk59_21
  · exact chk59_22
  · exact chk59_23
  · exact chk59_24
  · exact chk59_25
  · exact chk59_26
  · exact chk59_27
  · exact chk59_28
  · exact chk59_29
  · exact chk59_30
  · exact chk59_31
  · exact chk59_32
  · exact chk59_33
  · exact chk59_34
  · exact chk59_35
  · exact chk59_36
  · exact chk59_37
  · exact chk59_38
  · exact chk59_39
  · exact chk59_40
  · exact chk59_41
  · exact chk59_42
  · exact chk59_43
  · exact chk59_44
  · exact chk59_45
  · exact chk59_46
  · exact chk59_47
  · exact chk59_48
  · exact chk59_49
  · exact chk59_50
  · exact chk59_51
  · exact chk59_52
  · exact chk59_53
  · exact chk59_54
  · exact chk59_55
  · exact chk59_56
  · exact chk59_57
  · exact chk59_58
  · exact chk59_59
  · exact chk59_60
  · exact chk59_61
  · exact chk59_62
  · exact chk59_63

end ThinCoupled.Proto6
