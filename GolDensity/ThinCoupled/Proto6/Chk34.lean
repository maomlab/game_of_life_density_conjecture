import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB34_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 0, r2, r3, r4, r5]) - hH (keyL [34, 0, r2, r3, r4, r5]) +
      hV (keyT [34, 0, r2, r3, r4, r5]) - hV (keyB [34, 0, r2, r3, r4, r5]) + FzF zq [34, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_0 :
    ∀ r2, r2 < 64 → allowed (code3 34 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 0, r2, r3, r4, r5]) - hH (keyL [34, 0, r2, r3, r4, r5]) +
      hV (keyT [34, 0, r2, r3, r4, r5]) - hV (keyB [34, 0, r2, r3, r4, r5]) + FzF zq [34, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_0 = true := by decide +kernel
  simp only [chkB34_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 1, r2, r3, r4, r5]) - hH (keyL [34, 1, r2, r3, r4, r5]) +
      hV (keyT [34, 1, r2, r3, r4, r5]) - hV (keyB [34, 1, r2, r3, r4, r5]) + FzF zq [34, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_1 :
    ∀ r2, r2 < 64 → allowed (code3 34 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 1, r2, r3, r4, r5]) - hH (keyL [34, 1, r2, r3, r4, r5]) +
      hV (keyT [34, 1, r2, r3, r4, r5]) - hV (keyB [34, 1, r2, r3, r4, r5]) + FzF zq [34, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_1 = true := by decide +kernel
  simp only [chkB34_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 2, r2, r3, r4, r5]) - hH (keyL [34, 2, r2, r3, r4, r5]) +
      hV (keyT [34, 2, r2, r3, r4, r5]) - hV (keyB [34, 2, r2, r3, r4, r5]) + FzF zq [34, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_2 :
    ∀ r2, r2 < 64 → allowed (code3 34 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 2, r2, r3, r4, r5]) - hH (keyL [34, 2, r2, r3, r4, r5]) +
      hV (keyT [34, 2, r2, r3, r4, r5]) - hV (keyB [34, 2, r2, r3, r4, r5]) + FzF zq [34, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_2 = true := by decide +kernel
  simp only [chkB34_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 3, r2, r3, r4, r5]) - hH (keyL [34, 3, r2, r3, r4, r5]) +
      hV (keyT [34, 3, r2, r3, r4, r5]) - hV (keyB [34, 3, r2, r3, r4, r5]) + FzF zq [34, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_3 :
    ∀ r2, r2 < 64 → allowed (code3 34 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 3, r2, r3, r4, r5]) - hH (keyL [34, 3, r2, r3, r4, r5]) +
      hV (keyT [34, 3, r2, r3, r4, r5]) - hV (keyB [34, 3, r2, r3, r4, r5]) + FzF zq [34, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_3 = true := by decide +kernel
  simp only [chkB34_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 4, r2, r3, r4, r5]) - hH (keyL [34, 4, r2, r3, r4, r5]) +
      hV (keyT [34, 4, r2, r3, r4, r5]) - hV (keyB [34, 4, r2, r3, r4, r5]) + FzF zq [34, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_4 :
    ∀ r2, r2 < 64 → allowed (code3 34 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 4, r2, r3, r4, r5]) - hH (keyL [34, 4, r2, r3, r4, r5]) +
      hV (keyT [34, 4, r2, r3, r4, r5]) - hV (keyB [34, 4, r2, r3, r4, r5]) + FzF zq [34, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_4 = true := by decide +kernel
  simp only [chkB34_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 5, r2, r3, r4, r5]) - hH (keyL [34, 5, r2, r3, r4, r5]) +
      hV (keyT [34, 5, r2, r3, r4, r5]) - hV (keyB [34, 5, r2, r3, r4, r5]) + FzF zq [34, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_5 :
    ∀ r2, r2 < 64 → allowed (code3 34 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 5, r2, r3, r4, r5]) - hH (keyL [34, 5, r2, r3, r4, r5]) +
      hV (keyT [34, 5, r2, r3, r4, r5]) - hV (keyB [34, 5, r2, r3, r4, r5]) + FzF zq [34, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_5 = true := by decide +kernel
  simp only [chkB34_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 6, r2, r3, r4, r5]) - hH (keyL [34, 6, r2, r3, r4, r5]) +
      hV (keyT [34, 6, r2, r3, r4, r5]) - hV (keyB [34, 6, r2, r3, r4, r5]) + FzF zq [34, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_6 :
    ∀ r2, r2 < 64 → allowed (code3 34 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 6, r2, r3, r4, r5]) - hH (keyL [34, 6, r2, r3, r4, r5]) +
      hV (keyT [34, 6, r2, r3, r4, r5]) - hV (keyB [34, 6, r2, r3, r4, r5]) + FzF zq [34, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_6 = true := by decide +kernel
  simp only [chkB34_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 7, r2, r3, r4, r5]) - hH (keyL [34, 7, r2, r3, r4, r5]) +
      hV (keyT [34, 7, r2, r3, r4, r5]) - hV (keyB [34, 7, r2, r3, r4, r5]) + FzF zq [34, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_7 :
    ∀ r2, r2 < 64 → allowed (code3 34 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 7, r2, r3, r4, r5]) - hH (keyL [34, 7, r2, r3, r4, r5]) +
      hV (keyT [34, 7, r2, r3, r4, r5]) - hV (keyB [34, 7, r2, r3, r4, r5]) + FzF zq [34, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_7 = true := by decide +kernel
  simp only [chkB34_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 8, r2, r3, r4, r5]) - hH (keyL [34, 8, r2, r3, r4, r5]) +
      hV (keyT [34, 8, r2, r3, r4, r5]) - hV (keyB [34, 8, r2, r3, r4, r5]) + FzF zq [34, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_8 :
    ∀ r2, r2 < 64 → allowed (code3 34 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 8, r2, r3, r4, r5]) - hH (keyL [34, 8, r2, r3, r4, r5]) +
      hV (keyT [34, 8, r2, r3, r4, r5]) - hV (keyB [34, 8, r2, r3, r4, r5]) + FzF zq [34, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_8 = true := by decide +kernel
  simp only [chkB34_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 9, r2, r3, r4, r5]) - hH (keyL [34, 9, r2, r3, r4, r5]) +
      hV (keyT [34, 9, r2, r3, r4, r5]) - hV (keyB [34, 9, r2, r3, r4, r5]) + FzF zq [34, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_9 :
    ∀ r2, r2 < 64 → allowed (code3 34 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 9, r2, r3, r4, r5]) - hH (keyL [34, 9, r2, r3, r4, r5]) +
      hV (keyT [34, 9, r2, r3, r4, r5]) - hV (keyB [34, 9, r2, r3, r4, r5]) + FzF zq [34, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_9 = true := by decide +kernel
  simp only [chkB34_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 10, r2, r3, r4, r5]) - hH (keyL [34, 10, r2, r3, r4, r5]) +
      hV (keyT [34, 10, r2, r3, r4, r5]) - hV (keyB [34, 10, r2, r3, r4, r5]) + FzF zq [34, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_10 :
    ∀ r2, r2 < 64 → allowed (code3 34 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 10, r2, r3, r4, r5]) - hH (keyL [34, 10, r2, r3, r4, r5]) +
      hV (keyT [34, 10, r2, r3, r4, r5]) - hV (keyB [34, 10, r2, r3, r4, r5]) + FzF zq [34, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_10 = true := by decide +kernel
  simp only [chkB34_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 11, r2, r3, r4, r5]) - hH (keyL [34, 11, r2, r3, r4, r5]) +
      hV (keyT [34, 11, r2, r3, r4, r5]) - hV (keyB [34, 11, r2, r3, r4, r5]) + FzF zq [34, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_11 :
    ∀ r2, r2 < 64 → allowed (code3 34 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 11, r2, r3, r4, r5]) - hH (keyL [34, 11, r2, r3, r4, r5]) +
      hV (keyT [34, 11, r2, r3, r4, r5]) - hV (keyB [34, 11, r2, r3, r4, r5]) + FzF zq [34, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_11 = true := by decide +kernel
  simp only [chkB34_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 12, r2, r3, r4, r5]) - hH (keyL [34, 12, r2, r3, r4, r5]) +
      hV (keyT [34, 12, r2, r3, r4, r5]) - hV (keyB [34, 12, r2, r3, r4, r5]) + FzF zq [34, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_12 :
    ∀ r2, r2 < 64 → allowed (code3 34 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 12, r2, r3, r4, r5]) - hH (keyL [34, 12, r2, r3, r4, r5]) +
      hV (keyT [34, 12, r2, r3, r4, r5]) - hV (keyB [34, 12, r2, r3, r4, r5]) + FzF zq [34, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_12 = true := by decide +kernel
  simp only [chkB34_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 13, r2, r3, r4, r5]) - hH (keyL [34, 13, r2, r3, r4, r5]) +
      hV (keyT [34, 13, r2, r3, r4, r5]) - hV (keyB [34, 13, r2, r3, r4, r5]) + FzF zq [34, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_13 :
    ∀ r2, r2 < 64 → allowed (code3 34 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 13, r2, r3, r4, r5]) - hH (keyL [34, 13, r2, r3, r4, r5]) +
      hV (keyT [34, 13, r2, r3, r4, r5]) - hV (keyB [34, 13, r2, r3, r4, r5]) + FzF zq [34, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_13 = true := by decide +kernel
  simp only [chkB34_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 14, r2, r3, r4, r5]) - hH (keyL [34, 14, r2, r3, r4, r5]) +
      hV (keyT [34, 14, r2, r3, r4, r5]) - hV (keyB [34, 14, r2, r3, r4, r5]) + FzF zq [34, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_14 :
    ∀ r2, r2 < 64 → allowed (code3 34 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 14, r2, r3, r4, r5]) - hH (keyL [34, 14, r2, r3, r4, r5]) +
      hV (keyT [34, 14, r2, r3, r4, r5]) - hV (keyB [34, 14, r2, r3, r4, r5]) + FzF zq [34, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_14 = true := by decide +kernel
  simp only [chkB34_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 15, r2, r3, r4, r5]) - hH (keyL [34, 15, r2, r3, r4, r5]) +
      hV (keyT [34, 15, r2, r3, r4, r5]) - hV (keyB [34, 15, r2, r3, r4, r5]) + FzF zq [34, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_15 :
    ∀ r2, r2 < 64 → allowed (code3 34 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 15, r2, r3, r4, r5]) - hH (keyL [34, 15, r2, r3, r4, r5]) +
      hV (keyT [34, 15, r2, r3, r4, r5]) - hV (keyB [34, 15, r2, r3, r4, r5]) + FzF zq [34, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_15 = true := by decide +kernel
  simp only [chkB34_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 16, r2, r3, r4, r5]) - hH (keyL [34, 16, r2, r3, r4, r5]) +
      hV (keyT [34, 16, r2, r3, r4, r5]) - hV (keyB [34, 16, r2, r3, r4, r5]) + FzF zq [34, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_16 :
    ∀ r2, r2 < 64 → allowed (code3 34 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 16, r2, r3, r4, r5]) - hH (keyL [34, 16, r2, r3, r4, r5]) +
      hV (keyT [34, 16, r2, r3, r4, r5]) - hV (keyB [34, 16, r2, r3, r4, r5]) + FzF zq [34, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_16 = true := by decide +kernel
  simp only [chkB34_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 17, r2, r3, r4, r5]) - hH (keyL [34, 17, r2, r3, r4, r5]) +
      hV (keyT [34, 17, r2, r3, r4, r5]) - hV (keyB [34, 17, r2, r3, r4, r5]) + FzF zq [34, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_17 :
    ∀ r2, r2 < 64 → allowed (code3 34 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 17, r2, r3, r4, r5]) - hH (keyL [34, 17, r2, r3, r4, r5]) +
      hV (keyT [34, 17, r2, r3, r4, r5]) - hV (keyB [34, 17, r2, r3, r4, r5]) + FzF zq [34, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_17 = true := by decide +kernel
  simp only [chkB34_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 18, r2, r3, r4, r5]) - hH (keyL [34, 18, r2, r3, r4, r5]) +
      hV (keyT [34, 18, r2, r3, r4, r5]) - hV (keyB [34, 18, r2, r3, r4, r5]) + FzF zq [34, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_18 :
    ∀ r2, r2 < 64 → allowed (code3 34 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 18, r2, r3, r4, r5]) - hH (keyL [34, 18, r2, r3, r4, r5]) +
      hV (keyT [34, 18, r2, r3, r4, r5]) - hV (keyB [34, 18, r2, r3, r4, r5]) + FzF zq [34, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_18 = true := by decide +kernel
  simp only [chkB34_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 19, r2, r3, r4, r5]) - hH (keyL [34, 19, r2, r3, r4, r5]) +
      hV (keyT [34, 19, r2, r3, r4, r5]) - hV (keyB [34, 19, r2, r3, r4, r5]) + FzF zq [34, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_19 :
    ∀ r2, r2 < 64 → allowed (code3 34 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 19, r2, r3, r4, r5]) - hH (keyL [34, 19, r2, r3, r4, r5]) +
      hV (keyT [34, 19, r2, r3, r4, r5]) - hV (keyB [34, 19, r2, r3, r4, r5]) + FzF zq [34, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_19 = true := by decide +kernel
  simp only [chkB34_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 20, r2, r3, r4, r5]) - hH (keyL [34, 20, r2, r3, r4, r5]) +
      hV (keyT [34, 20, r2, r3, r4, r5]) - hV (keyB [34, 20, r2, r3, r4, r5]) + FzF zq [34, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_20 :
    ∀ r2, r2 < 64 → allowed (code3 34 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 20, r2, r3, r4, r5]) - hH (keyL [34, 20, r2, r3, r4, r5]) +
      hV (keyT [34, 20, r2, r3, r4, r5]) - hV (keyB [34, 20, r2, r3, r4, r5]) + FzF zq [34, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_20 = true := by decide +kernel
  simp only [chkB34_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 21, r2, r3, r4, r5]) - hH (keyL [34, 21, r2, r3, r4, r5]) +
      hV (keyT [34, 21, r2, r3, r4, r5]) - hV (keyB [34, 21, r2, r3, r4, r5]) + FzF zq [34, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_21 :
    ∀ r2, r2 < 64 → allowed (code3 34 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 21, r2, r3, r4, r5]) - hH (keyL [34, 21, r2, r3, r4, r5]) +
      hV (keyT [34, 21, r2, r3, r4, r5]) - hV (keyB [34, 21, r2, r3, r4, r5]) + FzF zq [34, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_21 = true := by decide +kernel
  simp only [chkB34_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 22, r2, r3, r4, r5]) - hH (keyL [34, 22, r2, r3, r4, r5]) +
      hV (keyT [34, 22, r2, r3, r4, r5]) - hV (keyB [34, 22, r2, r3, r4, r5]) + FzF zq [34, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_22 :
    ∀ r2, r2 < 64 → allowed (code3 34 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 22, r2, r3, r4, r5]) - hH (keyL [34, 22, r2, r3, r4, r5]) +
      hV (keyT [34, 22, r2, r3, r4, r5]) - hV (keyB [34, 22, r2, r3, r4, r5]) + FzF zq [34, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_22 = true := by decide +kernel
  simp only [chkB34_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 23, r2, r3, r4, r5]) - hH (keyL [34, 23, r2, r3, r4, r5]) +
      hV (keyT [34, 23, r2, r3, r4, r5]) - hV (keyB [34, 23, r2, r3, r4, r5]) + FzF zq [34, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_23 :
    ∀ r2, r2 < 64 → allowed (code3 34 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 23, r2, r3, r4, r5]) - hH (keyL [34, 23, r2, r3, r4, r5]) +
      hV (keyT [34, 23, r2, r3, r4, r5]) - hV (keyB [34, 23, r2, r3, r4, r5]) + FzF zq [34, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_23 = true := by decide +kernel
  simp only [chkB34_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 24, r2, r3, r4, r5]) - hH (keyL [34, 24, r2, r3, r4, r5]) +
      hV (keyT [34, 24, r2, r3, r4, r5]) - hV (keyB [34, 24, r2, r3, r4, r5]) + FzF zq [34, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_24 :
    ∀ r2, r2 < 64 → allowed (code3 34 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 24, r2, r3, r4, r5]) - hH (keyL [34, 24, r2, r3, r4, r5]) +
      hV (keyT [34, 24, r2, r3, r4, r5]) - hV (keyB [34, 24, r2, r3, r4, r5]) + FzF zq [34, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_24 = true := by decide +kernel
  simp only [chkB34_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 25, r2, r3, r4, r5]) - hH (keyL [34, 25, r2, r3, r4, r5]) +
      hV (keyT [34, 25, r2, r3, r4, r5]) - hV (keyB [34, 25, r2, r3, r4, r5]) + FzF zq [34, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_25 :
    ∀ r2, r2 < 64 → allowed (code3 34 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 25, r2, r3, r4, r5]) - hH (keyL [34, 25, r2, r3, r4, r5]) +
      hV (keyT [34, 25, r2, r3, r4, r5]) - hV (keyB [34, 25, r2, r3, r4, r5]) + FzF zq [34, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_25 = true := by decide +kernel
  simp only [chkB34_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 26, r2, r3, r4, r5]) - hH (keyL [34, 26, r2, r3, r4, r5]) +
      hV (keyT [34, 26, r2, r3, r4, r5]) - hV (keyB [34, 26, r2, r3, r4, r5]) + FzF zq [34, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_26 :
    ∀ r2, r2 < 64 → allowed (code3 34 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 26, r2, r3, r4, r5]) - hH (keyL [34, 26, r2, r3, r4, r5]) +
      hV (keyT [34, 26, r2, r3, r4, r5]) - hV (keyB [34, 26, r2, r3, r4, r5]) + FzF zq [34, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_26 = true := by decide +kernel
  simp only [chkB34_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 27, r2, r3, r4, r5]) - hH (keyL [34, 27, r2, r3, r4, r5]) +
      hV (keyT [34, 27, r2, r3, r4, r5]) - hV (keyB [34, 27, r2, r3, r4, r5]) + FzF zq [34, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_27 :
    ∀ r2, r2 < 64 → allowed (code3 34 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 27, r2, r3, r4, r5]) - hH (keyL [34, 27, r2, r3, r4, r5]) +
      hV (keyT [34, 27, r2, r3, r4, r5]) - hV (keyB [34, 27, r2, r3, r4, r5]) + FzF zq [34, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_27 = true := by decide +kernel
  simp only [chkB34_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 28, r2, r3, r4, r5]) - hH (keyL [34, 28, r2, r3, r4, r5]) +
      hV (keyT [34, 28, r2, r3, r4, r5]) - hV (keyB [34, 28, r2, r3, r4, r5]) + FzF zq [34, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_28 :
    ∀ r2, r2 < 64 → allowed (code3 34 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 28, r2, r3, r4, r5]) - hH (keyL [34, 28, r2, r3, r4, r5]) +
      hV (keyT [34, 28, r2, r3, r4, r5]) - hV (keyB [34, 28, r2, r3, r4, r5]) + FzF zq [34, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_28 = true := by decide +kernel
  simp only [chkB34_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 29, r2, r3, r4, r5]) - hH (keyL [34, 29, r2, r3, r4, r5]) +
      hV (keyT [34, 29, r2, r3, r4, r5]) - hV (keyB [34, 29, r2, r3, r4, r5]) + FzF zq [34, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_29 :
    ∀ r2, r2 < 64 → allowed (code3 34 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 29, r2, r3, r4, r5]) - hH (keyL [34, 29, r2, r3, r4, r5]) +
      hV (keyT [34, 29, r2, r3, r4, r5]) - hV (keyB [34, 29, r2, r3, r4, r5]) + FzF zq [34, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_29 = true := by decide +kernel
  simp only [chkB34_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 30, r2, r3, r4, r5]) - hH (keyL [34, 30, r2, r3, r4, r5]) +
      hV (keyT [34, 30, r2, r3, r4, r5]) - hV (keyB [34, 30, r2, r3, r4, r5]) + FzF zq [34, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_30 :
    ∀ r2, r2 < 64 → allowed (code3 34 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 30, r2, r3, r4, r5]) - hH (keyL [34, 30, r2, r3, r4, r5]) +
      hV (keyT [34, 30, r2, r3, r4, r5]) - hV (keyB [34, 30, r2, r3, r4, r5]) + FzF zq [34, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_30 = true := by decide +kernel
  simp only [chkB34_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 31, r2, r3, r4, r5]) - hH (keyL [34, 31, r2, r3, r4, r5]) +
      hV (keyT [34, 31, r2, r3, r4, r5]) - hV (keyB [34, 31, r2, r3, r4, r5]) + FzF zq [34, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_31 :
    ∀ r2, r2 < 64 → allowed (code3 34 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 31, r2, r3, r4, r5]) - hH (keyL [34, 31, r2, r3, r4, r5]) +
      hV (keyT [34, 31, r2, r3, r4, r5]) - hV (keyB [34, 31, r2, r3, r4, r5]) + FzF zq [34, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_31 = true := by decide +kernel
  simp only [chkB34_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 32, r2, r3, r4, r5]) - hH (keyL [34, 32, r2, r3, r4, r5]) +
      hV (keyT [34, 32, r2, r3, r4, r5]) - hV (keyB [34, 32, r2, r3, r4, r5]) + FzF zq [34, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_32 :
    ∀ r2, r2 < 64 → allowed (code3 34 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 32, r2, r3, r4, r5]) - hH (keyL [34, 32, r2, r3, r4, r5]) +
      hV (keyT [34, 32, r2, r3, r4, r5]) - hV (keyB [34, 32, r2, r3, r4, r5]) + FzF zq [34, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_32 = true := by decide +kernel
  simp only [chkB34_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 33, r2, r3, r4, r5]) - hH (keyL [34, 33, r2, r3, r4, r5]) +
      hV (keyT [34, 33, r2, r3, r4, r5]) - hV (keyB [34, 33, r2, r3, r4, r5]) + FzF zq [34, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_33 :
    ∀ r2, r2 < 64 → allowed (code3 34 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 33, r2, r3, r4, r5]) - hH (keyL [34, 33, r2, r3, r4, r5]) +
      hV (keyT [34, 33, r2, r3, r4, r5]) - hV (keyB [34, 33, r2, r3, r4, r5]) + FzF zq [34, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_33 = true := by decide +kernel
  simp only [chkB34_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 34, r2, r3, r4, r5]) - hH (keyL [34, 34, r2, r3, r4, r5]) +
      hV (keyT [34, 34, r2, r3, r4, r5]) - hV (keyB [34, 34, r2, r3, r4, r5]) + FzF zq [34, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_34 :
    ∀ r2, r2 < 64 → allowed (code3 34 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 34, r2, r3, r4, r5]) - hH (keyL [34, 34, r2, r3, r4, r5]) +
      hV (keyT [34, 34, r2, r3, r4, r5]) - hV (keyB [34, 34, r2, r3, r4, r5]) + FzF zq [34, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_34 = true := by decide +kernel
  simp only [chkB34_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 35, r2, r3, r4, r5]) - hH (keyL [34, 35, r2, r3, r4, r5]) +
      hV (keyT [34, 35, r2, r3, r4, r5]) - hV (keyB [34, 35, r2, r3, r4, r5]) + FzF zq [34, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_35 :
    ∀ r2, r2 < 64 → allowed (code3 34 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 35, r2, r3, r4, r5]) - hH (keyL [34, 35, r2, r3, r4, r5]) +
      hV (keyT [34, 35, r2, r3, r4, r5]) - hV (keyB [34, 35, r2, r3, r4, r5]) + FzF zq [34, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_35 = true := by decide +kernel
  simp only [chkB34_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 36, r2, r3, r4, r5]) - hH (keyL [34, 36, r2, r3, r4, r5]) +
      hV (keyT [34, 36, r2, r3, r4, r5]) - hV (keyB [34, 36, r2, r3, r4, r5]) + FzF zq [34, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_36 :
    ∀ r2, r2 < 64 → allowed (code3 34 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 36, r2, r3, r4, r5]) - hH (keyL [34, 36, r2, r3, r4, r5]) +
      hV (keyT [34, 36, r2, r3, r4, r5]) - hV (keyB [34, 36, r2, r3, r4, r5]) + FzF zq [34, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_36 = true := by decide +kernel
  simp only [chkB34_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 37, r2, r3, r4, r5]) - hH (keyL [34, 37, r2, r3, r4, r5]) +
      hV (keyT [34, 37, r2, r3, r4, r5]) - hV (keyB [34, 37, r2, r3, r4, r5]) + FzF zq [34, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_37 :
    ∀ r2, r2 < 64 → allowed (code3 34 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 37, r2, r3, r4, r5]) - hH (keyL [34, 37, r2, r3, r4, r5]) +
      hV (keyT [34, 37, r2, r3, r4, r5]) - hV (keyB [34, 37, r2, r3, r4, r5]) + FzF zq [34, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_37 = true := by decide +kernel
  simp only [chkB34_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 38, r2, r3, r4, r5]) - hH (keyL [34, 38, r2, r3, r4, r5]) +
      hV (keyT [34, 38, r2, r3, r4, r5]) - hV (keyB [34, 38, r2, r3, r4, r5]) + FzF zq [34, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_38 :
    ∀ r2, r2 < 64 → allowed (code3 34 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 38, r2, r3, r4, r5]) - hH (keyL [34, 38, r2, r3, r4, r5]) +
      hV (keyT [34, 38, r2, r3, r4, r5]) - hV (keyB [34, 38, r2, r3, r4, r5]) + FzF zq [34, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_38 = true := by decide +kernel
  simp only [chkB34_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 39, r2, r3, r4, r5]) - hH (keyL [34, 39, r2, r3, r4, r5]) +
      hV (keyT [34, 39, r2, r3, r4, r5]) - hV (keyB [34, 39, r2, r3, r4, r5]) + FzF zq [34, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_39 :
    ∀ r2, r2 < 64 → allowed (code3 34 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 39, r2, r3, r4, r5]) - hH (keyL [34, 39, r2, r3, r4, r5]) +
      hV (keyT [34, 39, r2, r3, r4, r5]) - hV (keyB [34, 39, r2, r3, r4, r5]) + FzF zq [34, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_39 = true := by decide +kernel
  simp only [chkB34_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 40, r2, r3, r4, r5]) - hH (keyL [34, 40, r2, r3, r4, r5]) +
      hV (keyT [34, 40, r2, r3, r4, r5]) - hV (keyB [34, 40, r2, r3, r4, r5]) + FzF zq [34, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_40 :
    ∀ r2, r2 < 64 → allowed (code3 34 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 40, r2, r3, r4, r5]) - hH (keyL [34, 40, r2, r3, r4, r5]) +
      hV (keyT [34, 40, r2, r3, r4, r5]) - hV (keyB [34, 40, r2, r3, r4, r5]) + FzF zq [34, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_40 = true := by decide +kernel
  simp only [chkB34_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 41, r2, r3, r4, r5]) - hH (keyL [34, 41, r2, r3, r4, r5]) +
      hV (keyT [34, 41, r2, r3, r4, r5]) - hV (keyB [34, 41, r2, r3, r4, r5]) + FzF zq [34, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_41 :
    ∀ r2, r2 < 64 → allowed (code3 34 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 41, r2, r3, r4, r5]) - hH (keyL [34, 41, r2, r3, r4, r5]) +
      hV (keyT [34, 41, r2, r3, r4, r5]) - hV (keyB [34, 41, r2, r3, r4, r5]) + FzF zq [34, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_41 = true := by decide +kernel
  simp only [chkB34_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 42, r2, r3, r4, r5]) - hH (keyL [34, 42, r2, r3, r4, r5]) +
      hV (keyT [34, 42, r2, r3, r4, r5]) - hV (keyB [34, 42, r2, r3, r4, r5]) + FzF zq [34, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_42 :
    ∀ r2, r2 < 64 → allowed (code3 34 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 42, r2, r3, r4, r5]) - hH (keyL [34, 42, r2, r3, r4, r5]) +
      hV (keyT [34, 42, r2, r3, r4, r5]) - hV (keyB [34, 42, r2, r3, r4, r5]) + FzF zq [34, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_42 = true := by decide +kernel
  simp only [chkB34_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 43, r2, r3, r4, r5]) - hH (keyL [34, 43, r2, r3, r4, r5]) +
      hV (keyT [34, 43, r2, r3, r4, r5]) - hV (keyB [34, 43, r2, r3, r4, r5]) + FzF zq [34, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_43 :
    ∀ r2, r2 < 64 → allowed (code3 34 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 43, r2, r3, r4, r5]) - hH (keyL [34, 43, r2, r3, r4, r5]) +
      hV (keyT [34, 43, r2, r3, r4, r5]) - hV (keyB [34, 43, r2, r3, r4, r5]) + FzF zq [34, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_43 = true := by decide +kernel
  simp only [chkB34_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 44, r2, r3, r4, r5]) - hH (keyL [34, 44, r2, r3, r4, r5]) +
      hV (keyT [34, 44, r2, r3, r4, r5]) - hV (keyB [34, 44, r2, r3, r4, r5]) + FzF zq [34, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_44 :
    ∀ r2, r2 < 64 → allowed (code3 34 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 44, r2, r3, r4, r5]) - hH (keyL [34, 44, r2, r3, r4, r5]) +
      hV (keyT [34, 44, r2, r3, r4, r5]) - hV (keyB [34, 44, r2, r3, r4, r5]) + FzF zq [34, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_44 = true := by decide +kernel
  simp only [chkB34_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 45, r2, r3, r4, r5]) - hH (keyL [34, 45, r2, r3, r4, r5]) +
      hV (keyT [34, 45, r2, r3, r4, r5]) - hV (keyB [34, 45, r2, r3, r4, r5]) + FzF zq [34, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_45 :
    ∀ r2, r2 < 64 → allowed (code3 34 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 45, r2, r3, r4, r5]) - hH (keyL [34, 45, r2, r3, r4, r5]) +
      hV (keyT [34, 45, r2, r3, r4, r5]) - hV (keyB [34, 45, r2, r3, r4, r5]) + FzF zq [34, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_45 = true := by decide +kernel
  simp only [chkB34_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 46, r2, r3, r4, r5]) - hH (keyL [34, 46, r2, r3, r4, r5]) +
      hV (keyT [34, 46, r2, r3, r4, r5]) - hV (keyB [34, 46, r2, r3, r4, r5]) + FzF zq [34, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_46 :
    ∀ r2, r2 < 64 → allowed (code3 34 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 46, r2, r3, r4, r5]) - hH (keyL [34, 46, r2, r3, r4, r5]) +
      hV (keyT [34, 46, r2, r3, r4, r5]) - hV (keyB [34, 46, r2, r3, r4, r5]) + FzF zq [34, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_46 = true := by decide +kernel
  simp only [chkB34_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 47, r2, r3, r4, r5]) - hH (keyL [34, 47, r2, r3, r4, r5]) +
      hV (keyT [34, 47, r2, r3, r4, r5]) - hV (keyB [34, 47, r2, r3, r4, r5]) + FzF zq [34, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_47 :
    ∀ r2, r2 < 64 → allowed (code3 34 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 47, r2, r3, r4, r5]) - hH (keyL [34, 47, r2, r3, r4, r5]) +
      hV (keyT [34, 47, r2, r3, r4, r5]) - hV (keyB [34, 47, r2, r3, r4, r5]) + FzF zq [34, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_47 = true := by decide +kernel
  simp only [chkB34_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 48, r2, r3, r4, r5]) - hH (keyL [34, 48, r2, r3, r4, r5]) +
      hV (keyT [34, 48, r2, r3, r4, r5]) - hV (keyB [34, 48, r2, r3, r4, r5]) + FzF zq [34, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_48 :
    ∀ r2, r2 < 64 → allowed (code3 34 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 48, r2, r3, r4, r5]) - hH (keyL [34, 48, r2, r3, r4, r5]) +
      hV (keyT [34, 48, r2, r3, r4, r5]) - hV (keyB [34, 48, r2, r3, r4, r5]) + FzF zq [34, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_48 = true := by decide +kernel
  simp only [chkB34_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 49, r2, r3, r4, r5]) - hH (keyL [34, 49, r2, r3, r4, r5]) +
      hV (keyT [34, 49, r2, r3, r4, r5]) - hV (keyB [34, 49, r2, r3, r4, r5]) + FzF zq [34, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_49 :
    ∀ r2, r2 < 64 → allowed (code3 34 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 49, r2, r3, r4, r5]) - hH (keyL [34, 49, r2, r3, r4, r5]) +
      hV (keyT [34, 49, r2, r3, r4, r5]) - hV (keyB [34, 49, r2, r3, r4, r5]) + FzF zq [34, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_49 = true := by decide +kernel
  simp only [chkB34_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 50, r2, r3, r4, r5]) - hH (keyL [34, 50, r2, r3, r4, r5]) +
      hV (keyT [34, 50, r2, r3, r4, r5]) - hV (keyB [34, 50, r2, r3, r4, r5]) + FzF zq [34, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_50 :
    ∀ r2, r2 < 64 → allowed (code3 34 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 50, r2, r3, r4, r5]) - hH (keyL [34, 50, r2, r3, r4, r5]) +
      hV (keyT [34, 50, r2, r3, r4, r5]) - hV (keyB [34, 50, r2, r3, r4, r5]) + FzF zq [34, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_50 = true := by decide +kernel
  simp only [chkB34_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 51, r2, r3, r4, r5]) - hH (keyL [34, 51, r2, r3, r4, r5]) +
      hV (keyT [34, 51, r2, r3, r4, r5]) - hV (keyB [34, 51, r2, r3, r4, r5]) + FzF zq [34, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_51 :
    ∀ r2, r2 < 64 → allowed (code3 34 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 51, r2, r3, r4, r5]) - hH (keyL [34, 51, r2, r3, r4, r5]) +
      hV (keyT [34, 51, r2, r3, r4, r5]) - hV (keyB [34, 51, r2, r3, r4, r5]) + FzF zq [34, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_51 = true := by decide +kernel
  simp only [chkB34_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 52, r2, r3, r4, r5]) - hH (keyL [34, 52, r2, r3, r4, r5]) +
      hV (keyT [34, 52, r2, r3, r4, r5]) - hV (keyB [34, 52, r2, r3, r4, r5]) + FzF zq [34, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_52 :
    ∀ r2, r2 < 64 → allowed (code3 34 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 52, r2, r3, r4, r5]) - hH (keyL [34, 52, r2, r3, r4, r5]) +
      hV (keyT [34, 52, r2, r3, r4, r5]) - hV (keyB [34, 52, r2, r3, r4, r5]) + FzF zq [34, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_52 = true := by decide +kernel
  simp only [chkB34_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 53, r2, r3, r4, r5]) - hH (keyL [34, 53, r2, r3, r4, r5]) +
      hV (keyT [34, 53, r2, r3, r4, r5]) - hV (keyB [34, 53, r2, r3, r4, r5]) + FzF zq [34, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_53 :
    ∀ r2, r2 < 64 → allowed (code3 34 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 53, r2, r3, r4, r5]) - hH (keyL [34, 53, r2, r3, r4, r5]) +
      hV (keyT [34, 53, r2, r3, r4, r5]) - hV (keyB [34, 53, r2, r3, r4, r5]) + FzF zq [34, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_53 = true := by decide +kernel
  simp only [chkB34_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 54, r2, r3, r4, r5]) - hH (keyL [34, 54, r2, r3, r4, r5]) +
      hV (keyT [34, 54, r2, r3, r4, r5]) - hV (keyB [34, 54, r2, r3, r4, r5]) + FzF zq [34, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_54 :
    ∀ r2, r2 < 64 → allowed (code3 34 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 54, r2, r3, r4, r5]) - hH (keyL [34, 54, r2, r3, r4, r5]) +
      hV (keyT [34, 54, r2, r3, r4, r5]) - hV (keyB [34, 54, r2, r3, r4, r5]) + FzF zq [34, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_54 = true := by decide +kernel
  simp only [chkB34_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 55, r2, r3, r4, r5]) - hH (keyL [34, 55, r2, r3, r4, r5]) +
      hV (keyT [34, 55, r2, r3, r4, r5]) - hV (keyB [34, 55, r2, r3, r4, r5]) + FzF zq [34, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_55 :
    ∀ r2, r2 < 64 → allowed (code3 34 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 55, r2, r3, r4, r5]) - hH (keyL [34, 55, r2, r3, r4, r5]) +
      hV (keyT [34, 55, r2, r3, r4, r5]) - hV (keyB [34, 55, r2, r3, r4, r5]) + FzF zq [34, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_55 = true := by decide +kernel
  simp only [chkB34_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 56, r2, r3, r4, r5]) - hH (keyL [34, 56, r2, r3, r4, r5]) +
      hV (keyT [34, 56, r2, r3, r4, r5]) - hV (keyB [34, 56, r2, r3, r4, r5]) + FzF zq [34, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_56 :
    ∀ r2, r2 < 64 → allowed (code3 34 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 56, r2, r3, r4, r5]) - hH (keyL [34, 56, r2, r3, r4, r5]) +
      hV (keyT [34, 56, r2, r3, r4, r5]) - hV (keyB [34, 56, r2, r3, r4, r5]) + FzF zq [34, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_56 = true := by decide +kernel
  simp only [chkB34_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 57, r2, r3, r4, r5]) - hH (keyL [34, 57, r2, r3, r4, r5]) +
      hV (keyT [34, 57, r2, r3, r4, r5]) - hV (keyB [34, 57, r2, r3, r4, r5]) + FzF zq [34, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_57 :
    ∀ r2, r2 < 64 → allowed (code3 34 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 57, r2, r3, r4, r5]) - hH (keyL [34, 57, r2, r3, r4, r5]) +
      hV (keyT [34, 57, r2, r3, r4, r5]) - hV (keyB [34, 57, r2, r3, r4, r5]) + FzF zq [34, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_57 = true := by decide +kernel
  simp only [chkB34_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 58, r2, r3, r4, r5]) - hH (keyL [34, 58, r2, r3, r4, r5]) +
      hV (keyT [34, 58, r2, r3, r4, r5]) - hV (keyB [34, 58, r2, r3, r4, r5]) + FzF zq [34, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_58 :
    ∀ r2, r2 < 64 → allowed (code3 34 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 58, r2, r3, r4, r5]) - hH (keyL [34, 58, r2, r3, r4, r5]) +
      hV (keyT [34, 58, r2, r3, r4, r5]) - hV (keyB [34, 58, r2, r3, r4, r5]) + FzF zq [34, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_58 = true := by decide +kernel
  simp only [chkB34_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 59, r2, r3, r4, r5]) - hH (keyL [34, 59, r2, r3, r4, r5]) +
      hV (keyT [34, 59, r2, r3, r4, r5]) - hV (keyB [34, 59, r2, r3, r4, r5]) + FzF zq [34, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_59 :
    ∀ r2, r2 < 64 → allowed (code3 34 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 59, r2, r3, r4, r5]) - hH (keyL [34, 59, r2, r3, r4, r5]) +
      hV (keyT [34, 59, r2, r3, r4, r5]) - hV (keyB [34, 59, r2, r3, r4, r5]) + FzF zq [34, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_59 = true := by decide +kernel
  simp only [chkB34_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 60, r2, r3, r4, r5]) - hH (keyL [34, 60, r2, r3, r4, r5]) +
      hV (keyT [34, 60, r2, r3, r4, r5]) - hV (keyB [34, 60, r2, r3, r4, r5]) + FzF zq [34, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_60 :
    ∀ r2, r2 < 64 → allowed (code3 34 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 60, r2, r3, r4, r5]) - hH (keyL [34, 60, r2, r3, r4, r5]) +
      hV (keyT [34, 60, r2, r3, r4, r5]) - hV (keyB [34, 60, r2, r3, r4, r5]) + FzF zq [34, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_60 = true := by decide +kernel
  simp only [chkB34_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 61, r2, r3, r4, r5]) - hH (keyL [34, 61, r2, r3, r4, r5]) +
      hV (keyT [34, 61, r2, r3, r4, r5]) - hV (keyB [34, 61, r2, r3, r4, r5]) + FzF zq [34, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_61 :
    ∀ r2, r2 < 64 → allowed (code3 34 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 61, r2, r3, r4, r5]) - hH (keyL [34, 61, r2, r3, r4, r5]) +
      hV (keyT [34, 61, r2, r3, r4, r5]) - hV (keyB [34, 61, r2, r3, r4, r5]) + FzF zq [34, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_61 = true := by decide +kernel
  simp only [chkB34_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 62, r2, r3, r4, r5]) - hH (keyL [34, 62, r2, r3, r4, r5]) +
      hV (keyT [34, 62, r2, r3, r4, r5]) - hV (keyB [34, 62, r2, r3, r4, r5]) + FzF zq [34, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_62 :
    ∀ r2, r2 < 64 → allowed (code3 34 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 62, r2, r3, r4, r5]) - hH (keyL [34, 62, r2, r3, r4, r5]) +
      hV (keyT [34, 62, r2, r3, r4, r5]) - hV (keyB [34, 62, r2, r3, r4, r5]) + FzF zq [34, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_62 = true := by decide +kernel
  simp only [chkB34_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB34_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 34 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [34, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 63, r2, r3, r4, r5]) - hH (keyL [34, 63, r2, r3, r4, r5]) +
      hV (keyT [34, 63, r2, r3, r4, r5]) - hV (keyB [34, 63, r2, r3, r4, r5]) + FzF zq [34, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk34_63 :
    ∀ r2, r2 < 64 → allowed (code3 34 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, 63, r2, r3, r4, r5]) - hH (keyL [34, 63, r2, r3, r4, r5]) +
      hV (keyT [34, 63, r2, r3, r4, r5]) - hV (keyB [34, 63, r2, r3, r4, r5]) + FzF zq [34, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB34_63 = true := by decide +kernel
  simp only [chkB34_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 34 satisfies the certificate inequality. -/
theorem chk34 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 34 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [34, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [34, r1, r2, r3, r4, r5]) - hH (keyL [34, r1, r2, r3, r4, r5]) +
      hV (keyT [34, r1, r2, r3, r4, r5]) - hV (keyB [34, r1, r2, r3, r4, r5]) + FzF zq [34, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk34_0
  · exact chk34_1
  · exact chk34_2
  · exact chk34_3
  · exact chk34_4
  · exact chk34_5
  · exact chk34_6
  · exact chk34_7
  · exact chk34_8
  · exact chk34_9
  · exact chk34_10
  · exact chk34_11
  · exact chk34_12
  · exact chk34_13
  · exact chk34_14
  · exact chk34_15
  · exact chk34_16
  · exact chk34_17
  · exact chk34_18
  · exact chk34_19
  · exact chk34_20
  · exact chk34_21
  · exact chk34_22
  · exact chk34_23
  · exact chk34_24
  · exact chk34_25
  · exact chk34_26
  · exact chk34_27
  · exact chk34_28
  · exact chk34_29
  · exact chk34_30
  · exact chk34_31
  · exact chk34_32
  · exact chk34_33
  · exact chk34_34
  · exact chk34_35
  · exact chk34_36
  · exact chk34_37
  · exact chk34_38
  · exact chk34_39
  · exact chk34_40
  · exact chk34_41
  · exact chk34_42
  · exact chk34_43
  · exact chk34_44
  · exact chk34_45
  · exact chk34_46
  · exact chk34_47
  · exact chk34_48
  · exact chk34_49
  · exact chk34_50
  · exact chk34_51
  · exact chk34_52
  · exact chk34_53
  · exact chk34_54
  · exact chk34_55
  · exact chk34_56
  · exact chk34_57
  · exact chk34_58
  · exact chk34_59
  · exact chk34_60
  · exact chk34_61
  · exact chk34_62
  · exact chk34_63

end ThinCoupled.Proto6
