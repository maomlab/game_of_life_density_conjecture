import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB22_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 0, r2, r3, r4, r5]) - hH (keyL [22, 0, r2, r3, r4, r5]) +
      hV (keyT [22, 0, r2, r3, r4, r5]) - hV (keyB [22, 0, r2, r3, r4, r5]) + FzF zq [22, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_0 :
    ∀ r2, r2 < 64 → allowed (code3 22 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 0, r2, r3, r4, r5]) - hH (keyL [22, 0, r2, r3, r4, r5]) +
      hV (keyT [22, 0, r2, r3, r4, r5]) - hV (keyB [22, 0, r2, r3, r4, r5]) + FzF zq [22, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_0 = true := by decide +kernel
  simp only [chkB22_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 1, r2, r3, r4, r5]) - hH (keyL [22, 1, r2, r3, r4, r5]) +
      hV (keyT [22, 1, r2, r3, r4, r5]) - hV (keyB [22, 1, r2, r3, r4, r5]) + FzF zq [22, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_1 :
    ∀ r2, r2 < 64 → allowed (code3 22 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 1, r2, r3, r4, r5]) - hH (keyL [22, 1, r2, r3, r4, r5]) +
      hV (keyT [22, 1, r2, r3, r4, r5]) - hV (keyB [22, 1, r2, r3, r4, r5]) + FzF zq [22, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_1 = true := by decide +kernel
  simp only [chkB22_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 2, r2, r3, r4, r5]) - hH (keyL [22, 2, r2, r3, r4, r5]) +
      hV (keyT [22, 2, r2, r3, r4, r5]) - hV (keyB [22, 2, r2, r3, r4, r5]) + FzF zq [22, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_2 :
    ∀ r2, r2 < 64 → allowed (code3 22 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 2, r2, r3, r4, r5]) - hH (keyL [22, 2, r2, r3, r4, r5]) +
      hV (keyT [22, 2, r2, r3, r4, r5]) - hV (keyB [22, 2, r2, r3, r4, r5]) + FzF zq [22, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_2 = true := by decide +kernel
  simp only [chkB22_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 3, r2, r3, r4, r5]) - hH (keyL [22, 3, r2, r3, r4, r5]) +
      hV (keyT [22, 3, r2, r3, r4, r5]) - hV (keyB [22, 3, r2, r3, r4, r5]) + FzF zq [22, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_3 :
    ∀ r2, r2 < 64 → allowed (code3 22 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 3, r2, r3, r4, r5]) - hH (keyL [22, 3, r2, r3, r4, r5]) +
      hV (keyT [22, 3, r2, r3, r4, r5]) - hV (keyB [22, 3, r2, r3, r4, r5]) + FzF zq [22, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_3 = true := by decide +kernel
  simp only [chkB22_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 4, r2, r3, r4, r5]) - hH (keyL [22, 4, r2, r3, r4, r5]) +
      hV (keyT [22, 4, r2, r3, r4, r5]) - hV (keyB [22, 4, r2, r3, r4, r5]) + FzF zq [22, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_4 :
    ∀ r2, r2 < 64 → allowed (code3 22 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 4, r2, r3, r4, r5]) - hH (keyL [22, 4, r2, r3, r4, r5]) +
      hV (keyT [22, 4, r2, r3, r4, r5]) - hV (keyB [22, 4, r2, r3, r4, r5]) + FzF zq [22, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_4 = true := by decide +kernel
  simp only [chkB22_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 5, r2, r3, r4, r5]) - hH (keyL [22, 5, r2, r3, r4, r5]) +
      hV (keyT [22, 5, r2, r3, r4, r5]) - hV (keyB [22, 5, r2, r3, r4, r5]) + FzF zq [22, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_5 :
    ∀ r2, r2 < 64 → allowed (code3 22 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 5, r2, r3, r4, r5]) - hH (keyL [22, 5, r2, r3, r4, r5]) +
      hV (keyT [22, 5, r2, r3, r4, r5]) - hV (keyB [22, 5, r2, r3, r4, r5]) + FzF zq [22, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_5 = true := by decide +kernel
  simp only [chkB22_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 6, r2, r3, r4, r5]) - hH (keyL [22, 6, r2, r3, r4, r5]) +
      hV (keyT [22, 6, r2, r3, r4, r5]) - hV (keyB [22, 6, r2, r3, r4, r5]) + FzF zq [22, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_6 :
    ∀ r2, r2 < 64 → allowed (code3 22 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 6, r2, r3, r4, r5]) - hH (keyL [22, 6, r2, r3, r4, r5]) +
      hV (keyT [22, 6, r2, r3, r4, r5]) - hV (keyB [22, 6, r2, r3, r4, r5]) + FzF zq [22, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_6 = true := by decide +kernel
  simp only [chkB22_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 7, r2, r3, r4, r5]) - hH (keyL [22, 7, r2, r3, r4, r5]) +
      hV (keyT [22, 7, r2, r3, r4, r5]) - hV (keyB [22, 7, r2, r3, r4, r5]) + FzF zq [22, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_7 :
    ∀ r2, r2 < 64 → allowed (code3 22 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 7, r2, r3, r4, r5]) - hH (keyL [22, 7, r2, r3, r4, r5]) +
      hV (keyT [22, 7, r2, r3, r4, r5]) - hV (keyB [22, 7, r2, r3, r4, r5]) + FzF zq [22, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_7 = true := by decide +kernel
  simp only [chkB22_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 8, r2, r3, r4, r5]) - hH (keyL [22, 8, r2, r3, r4, r5]) +
      hV (keyT [22, 8, r2, r3, r4, r5]) - hV (keyB [22, 8, r2, r3, r4, r5]) + FzF zq [22, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_8 :
    ∀ r2, r2 < 64 → allowed (code3 22 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 8, r2, r3, r4, r5]) - hH (keyL [22, 8, r2, r3, r4, r5]) +
      hV (keyT [22, 8, r2, r3, r4, r5]) - hV (keyB [22, 8, r2, r3, r4, r5]) + FzF zq [22, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_8 = true := by decide +kernel
  simp only [chkB22_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 9, r2, r3, r4, r5]) - hH (keyL [22, 9, r2, r3, r4, r5]) +
      hV (keyT [22, 9, r2, r3, r4, r5]) - hV (keyB [22, 9, r2, r3, r4, r5]) + FzF zq [22, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_9 :
    ∀ r2, r2 < 64 → allowed (code3 22 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 9, r2, r3, r4, r5]) - hH (keyL [22, 9, r2, r3, r4, r5]) +
      hV (keyT [22, 9, r2, r3, r4, r5]) - hV (keyB [22, 9, r2, r3, r4, r5]) + FzF zq [22, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_9 = true := by decide +kernel
  simp only [chkB22_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 10, r2, r3, r4, r5]) - hH (keyL [22, 10, r2, r3, r4, r5]) +
      hV (keyT [22, 10, r2, r3, r4, r5]) - hV (keyB [22, 10, r2, r3, r4, r5]) + FzF zq [22, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_10 :
    ∀ r2, r2 < 64 → allowed (code3 22 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 10, r2, r3, r4, r5]) - hH (keyL [22, 10, r2, r3, r4, r5]) +
      hV (keyT [22, 10, r2, r3, r4, r5]) - hV (keyB [22, 10, r2, r3, r4, r5]) + FzF zq [22, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_10 = true := by decide +kernel
  simp only [chkB22_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 11, r2, r3, r4, r5]) - hH (keyL [22, 11, r2, r3, r4, r5]) +
      hV (keyT [22, 11, r2, r3, r4, r5]) - hV (keyB [22, 11, r2, r3, r4, r5]) + FzF zq [22, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_11 :
    ∀ r2, r2 < 64 → allowed (code3 22 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 11, r2, r3, r4, r5]) - hH (keyL [22, 11, r2, r3, r4, r5]) +
      hV (keyT [22, 11, r2, r3, r4, r5]) - hV (keyB [22, 11, r2, r3, r4, r5]) + FzF zq [22, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_11 = true := by decide +kernel
  simp only [chkB22_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 12, r2, r3, r4, r5]) - hH (keyL [22, 12, r2, r3, r4, r5]) +
      hV (keyT [22, 12, r2, r3, r4, r5]) - hV (keyB [22, 12, r2, r3, r4, r5]) + FzF zq [22, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_12 :
    ∀ r2, r2 < 64 → allowed (code3 22 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 12, r2, r3, r4, r5]) - hH (keyL [22, 12, r2, r3, r4, r5]) +
      hV (keyT [22, 12, r2, r3, r4, r5]) - hV (keyB [22, 12, r2, r3, r4, r5]) + FzF zq [22, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_12 = true := by decide +kernel
  simp only [chkB22_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 13, r2, r3, r4, r5]) - hH (keyL [22, 13, r2, r3, r4, r5]) +
      hV (keyT [22, 13, r2, r3, r4, r5]) - hV (keyB [22, 13, r2, r3, r4, r5]) + FzF zq [22, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_13 :
    ∀ r2, r2 < 64 → allowed (code3 22 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 13, r2, r3, r4, r5]) - hH (keyL [22, 13, r2, r3, r4, r5]) +
      hV (keyT [22, 13, r2, r3, r4, r5]) - hV (keyB [22, 13, r2, r3, r4, r5]) + FzF zq [22, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_13 = true := by decide +kernel
  simp only [chkB22_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 14, r2, r3, r4, r5]) - hH (keyL [22, 14, r2, r3, r4, r5]) +
      hV (keyT [22, 14, r2, r3, r4, r5]) - hV (keyB [22, 14, r2, r3, r4, r5]) + FzF zq [22, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_14 :
    ∀ r2, r2 < 64 → allowed (code3 22 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 14, r2, r3, r4, r5]) - hH (keyL [22, 14, r2, r3, r4, r5]) +
      hV (keyT [22, 14, r2, r3, r4, r5]) - hV (keyB [22, 14, r2, r3, r4, r5]) + FzF zq [22, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_14 = true := by decide +kernel
  simp only [chkB22_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 15, r2, r3, r4, r5]) - hH (keyL [22, 15, r2, r3, r4, r5]) +
      hV (keyT [22, 15, r2, r3, r4, r5]) - hV (keyB [22, 15, r2, r3, r4, r5]) + FzF zq [22, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_15 :
    ∀ r2, r2 < 64 → allowed (code3 22 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 15, r2, r3, r4, r5]) - hH (keyL [22, 15, r2, r3, r4, r5]) +
      hV (keyT [22, 15, r2, r3, r4, r5]) - hV (keyB [22, 15, r2, r3, r4, r5]) + FzF zq [22, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_15 = true := by decide +kernel
  simp only [chkB22_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 16, r2, r3, r4, r5]) - hH (keyL [22, 16, r2, r3, r4, r5]) +
      hV (keyT [22, 16, r2, r3, r4, r5]) - hV (keyB [22, 16, r2, r3, r4, r5]) + FzF zq [22, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_16 :
    ∀ r2, r2 < 64 → allowed (code3 22 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 16, r2, r3, r4, r5]) - hH (keyL [22, 16, r2, r3, r4, r5]) +
      hV (keyT [22, 16, r2, r3, r4, r5]) - hV (keyB [22, 16, r2, r3, r4, r5]) + FzF zq [22, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_16 = true := by decide +kernel
  simp only [chkB22_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 17, r2, r3, r4, r5]) - hH (keyL [22, 17, r2, r3, r4, r5]) +
      hV (keyT [22, 17, r2, r3, r4, r5]) - hV (keyB [22, 17, r2, r3, r4, r5]) + FzF zq [22, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_17 :
    ∀ r2, r2 < 64 → allowed (code3 22 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 17, r2, r3, r4, r5]) - hH (keyL [22, 17, r2, r3, r4, r5]) +
      hV (keyT [22, 17, r2, r3, r4, r5]) - hV (keyB [22, 17, r2, r3, r4, r5]) + FzF zq [22, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_17 = true := by decide +kernel
  simp only [chkB22_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 18, r2, r3, r4, r5]) - hH (keyL [22, 18, r2, r3, r4, r5]) +
      hV (keyT [22, 18, r2, r3, r4, r5]) - hV (keyB [22, 18, r2, r3, r4, r5]) + FzF zq [22, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_18 :
    ∀ r2, r2 < 64 → allowed (code3 22 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 18, r2, r3, r4, r5]) - hH (keyL [22, 18, r2, r3, r4, r5]) +
      hV (keyT [22, 18, r2, r3, r4, r5]) - hV (keyB [22, 18, r2, r3, r4, r5]) + FzF zq [22, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_18 = true := by decide +kernel
  simp only [chkB22_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 19, r2, r3, r4, r5]) - hH (keyL [22, 19, r2, r3, r4, r5]) +
      hV (keyT [22, 19, r2, r3, r4, r5]) - hV (keyB [22, 19, r2, r3, r4, r5]) + FzF zq [22, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_19 :
    ∀ r2, r2 < 64 → allowed (code3 22 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 19, r2, r3, r4, r5]) - hH (keyL [22, 19, r2, r3, r4, r5]) +
      hV (keyT [22, 19, r2, r3, r4, r5]) - hV (keyB [22, 19, r2, r3, r4, r5]) + FzF zq [22, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_19 = true := by decide +kernel
  simp only [chkB22_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 20, r2, r3, r4, r5]) - hH (keyL [22, 20, r2, r3, r4, r5]) +
      hV (keyT [22, 20, r2, r3, r4, r5]) - hV (keyB [22, 20, r2, r3, r4, r5]) + FzF zq [22, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_20 :
    ∀ r2, r2 < 64 → allowed (code3 22 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 20, r2, r3, r4, r5]) - hH (keyL [22, 20, r2, r3, r4, r5]) +
      hV (keyT [22, 20, r2, r3, r4, r5]) - hV (keyB [22, 20, r2, r3, r4, r5]) + FzF zq [22, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_20 = true := by decide +kernel
  simp only [chkB22_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 21, r2, r3, r4, r5]) - hH (keyL [22, 21, r2, r3, r4, r5]) +
      hV (keyT [22, 21, r2, r3, r4, r5]) - hV (keyB [22, 21, r2, r3, r4, r5]) + FzF zq [22, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_21 :
    ∀ r2, r2 < 64 → allowed (code3 22 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 21, r2, r3, r4, r5]) - hH (keyL [22, 21, r2, r3, r4, r5]) +
      hV (keyT [22, 21, r2, r3, r4, r5]) - hV (keyB [22, 21, r2, r3, r4, r5]) + FzF zq [22, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_21 = true := by decide +kernel
  simp only [chkB22_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 22, r2, r3, r4, r5]) - hH (keyL [22, 22, r2, r3, r4, r5]) +
      hV (keyT [22, 22, r2, r3, r4, r5]) - hV (keyB [22, 22, r2, r3, r4, r5]) + FzF zq [22, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_22 :
    ∀ r2, r2 < 64 → allowed (code3 22 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 22, r2, r3, r4, r5]) - hH (keyL [22, 22, r2, r3, r4, r5]) +
      hV (keyT [22, 22, r2, r3, r4, r5]) - hV (keyB [22, 22, r2, r3, r4, r5]) + FzF zq [22, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_22 = true := by decide +kernel
  simp only [chkB22_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 23, r2, r3, r4, r5]) - hH (keyL [22, 23, r2, r3, r4, r5]) +
      hV (keyT [22, 23, r2, r3, r4, r5]) - hV (keyB [22, 23, r2, r3, r4, r5]) + FzF zq [22, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_23 :
    ∀ r2, r2 < 64 → allowed (code3 22 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 23, r2, r3, r4, r5]) - hH (keyL [22, 23, r2, r3, r4, r5]) +
      hV (keyT [22, 23, r2, r3, r4, r5]) - hV (keyB [22, 23, r2, r3, r4, r5]) + FzF zq [22, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_23 = true := by decide +kernel
  simp only [chkB22_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 24, r2, r3, r4, r5]) - hH (keyL [22, 24, r2, r3, r4, r5]) +
      hV (keyT [22, 24, r2, r3, r4, r5]) - hV (keyB [22, 24, r2, r3, r4, r5]) + FzF zq [22, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_24 :
    ∀ r2, r2 < 64 → allowed (code3 22 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 24, r2, r3, r4, r5]) - hH (keyL [22, 24, r2, r3, r4, r5]) +
      hV (keyT [22, 24, r2, r3, r4, r5]) - hV (keyB [22, 24, r2, r3, r4, r5]) + FzF zq [22, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_24 = true := by decide +kernel
  simp only [chkB22_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 25, r2, r3, r4, r5]) - hH (keyL [22, 25, r2, r3, r4, r5]) +
      hV (keyT [22, 25, r2, r3, r4, r5]) - hV (keyB [22, 25, r2, r3, r4, r5]) + FzF zq [22, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_25 :
    ∀ r2, r2 < 64 → allowed (code3 22 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 25, r2, r3, r4, r5]) - hH (keyL [22, 25, r2, r3, r4, r5]) +
      hV (keyT [22, 25, r2, r3, r4, r5]) - hV (keyB [22, 25, r2, r3, r4, r5]) + FzF zq [22, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_25 = true := by decide +kernel
  simp only [chkB22_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 26, r2, r3, r4, r5]) - hH (keyL [22, 26, r2, r3, r4, r5]) +
      hV (keyT [22, 26, r2, r3, r4, r5]) - hV (keyB [22, 26, r2, r3, r4, r5]) + FzF zq [22, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_26 :
    ∀ r2, r2 < 64 → allowed (code3 22 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 26, r2, r3, r4, r5]) - hH (keyL [22, 26, r2, r3, r4, r5]) +
      hV (keyT [22, 26, r2, r3, r4, r5]) - hV (keyB [22, 26, r2, r3, r4, r5]) + FzF zq [22, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_26 = true := by decide +kernel
  simp only [chkB22_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 27, r2, r3, r4, r5]) - hH (keyL [22, 27, r2, r3, r4, r5]) +
      hV (keyT [22, 27, r2, r3, r4, r5]) - hV (keyB [22, 27, r2, r3, r4, r5]) + FzF zq [22, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_27 :
    ∀ r2, r2 < 64 → allowed (code3 22 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 27, r2, r3, r4, r5]) - hH (keyL [22, 27, r2, r3, r4, r5]) +
      hV (keyT [22, 27, r2, r3, r4, r5]) - hV (keyB [22, 27, r2, r3, r4, r5]) + FzF zq [22, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_27 = true := by decide +kernel
  simp only [chkB22_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 28, r2, r3, r4, r5]) - hH (keyL [22, 28, r2, r3, r4, r5]) +
      hV (keyT [22, 28, r2, r3, r4, r5]) - hV (keyB [22, 28, r2, r3, r4, r5]) + FzF zq [22, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_28 :
    ∀ r2, r2 < 64 → allowed (code3 22 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 28, r2, r3, r4, r5]) - hH (keyL [22, 28, r2, r3, r4, r5]) +
      hV (keyT [22, 28, r2, r3, r4, r5]) - hV (keyB [22, 28, r2, r3, r4, r5]) + FzF zq [22, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_28 = true := by decide +kernel
  simp only [chkB22_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 29, r2, r3, r4, r5]) - hH (keyL [22, 29, r2, r3, r4, r5]) +
      hV (keyT [22, 29, r2, r3, r4, r5]) - hV (keyB [22, 29, r2, r3, r4, r5]) + FzF zq [22, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_29 :
    ∀ r2, r2 < 64 → allowed (code3 22 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 29, r2, r3, r4, r5]) - hH (keyL [22, 29, r2, r3, r4, r5]) +
      hV (keyT [22, 29, r2, r3, r4, r5]) - hV (keyB [22, 29, r2, r3, r4, r5]) + FzF zq [22, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_29 = true := by decide +kernel
  simp only [chkB22_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 30, r2, r3, r4, r5]) - hH (keyL [22, 30, r2, r3, r4, r5]) +
      hV (keyT [22, 30, r2, r3, r4, r5]) - hV (keyB [22, 30, r2, r3, r4, r5]) + FzF zq [22, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_30 :
    ∀ r2, r2 < 64 → allowed (code3 22 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 30, r2, r3, r4, r5]) - hH (keyL [22, 30, r2, r3, r4, r5]) +
      hV (keyT [22, 30, r2, r3, r4, r5]) - hV (keyB [22, 30, r2, r3, r4, r5]) + FzF zq [22, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_30 = true := by decide +kernel
  simp only [chkB22_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 31, r2, r3, r4, r5]) - hH (keyL [22, 31, r2, r3, r4, r5]) +
      hV (keyT [22, 31, r2, r3, r4, r5]) - hV (keyB [22, 31, r2, r3, r4, r5]) + FzF zq [22, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_31 :
    ∀ r2, r2 < 64 → allowed (code3 22 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 31, r2, r3, r4, r5]) - hH (keyL [22, 31, r2, r3, r4, r5]) +
      hV (keyT [22, 31, r2, r3, r4, r5]) - hV (keyB [22, 31, r2, r3, r4, r5]) + FzF zq [22, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_31 = true := by decide +kernel
  simp only [chkB22_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 32, r2, r3, r4, r5]) - hH (keyL [22, 32, r2, r3, r4, r5]) +
      hV (keyT [22, 32, r2, r3, r4, r5]) - hV (keyB [22, 32, r2, r3, r4, r5]) + FzF zq [22, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_32 :
    ∀ r2, r2 < 64 → allowed (code3 22 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 32, r2, r3, r4, r5]) - hH (keyL [22, 32, r2, r3, r4, r5]) +
      hV (keyT [22, 32, r2, r3, r4, r5]) - hV (keyB [22, 32, r2, r3, r4, r5]) + FzF zq [22, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_32 = true := by decide +kernel
  simp only [chkB22_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 33, r2, r3, r4, r5]) - hH (keyL [22, 33, r2, r3, r4, r5]) +
      hV (keyT [22, 33, r2, r3, r4, r5]) - hV (keyB [22, 33, r2, r3, r4, r5]) + FzF zq [22, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_33 :
    ∀ r2, r2 < 64 → allowed (code3 22 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 33, r2, r3, r4, r5]) - hH (keyL [22, 33, r2, r3, r4, r5]) +
      hV (keyT [22, 33, r2, r3, r4, r5]) - hV (keyB [22, 33, r2, r3, r4, r5]) + FzF zq [22, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_33 = true := by decide +kernel
  simp only [chkB22_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 34, r2, r3, r4, r5]) - hH (keyL [22, 34, r2, r3, r4, r5]) +
      hV (keyT [22, 34, r2, r3, r4, r5]) - hV (keyB [22, 34, r2, r3, r4, r5]) + FzF zq [22, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_34 :
    ∀ r2, r2 < 64 → allowed (code3 22 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 34, r2, r3, r4, r5]) - hH (keyL [22, 34, r2, r3, r4, r5]) +
      hV (keyT [22, 34, r2, r3, r4, r5]) - hV (keyB [22, 34, r2, r3, r4, r5]) + FzF zq [22, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_34 = true := by decide +kernel
  simp only [chkB22_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 35, r2, r3, r4, r5]) - hH (keyL [22, 35, r2, r3, r4, r5]) +
      hV (keyT [22, 35, r2, r3, r4, r5]) - hV (keyB [22, 35, r2, r3, r4, r5]) + FzF zq [22, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_35 :
    ∀ r2, r2 < 64 → allowed (code3 22 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 35, r2, r3, r4, r5]) - hH (keyL [22, 35, r2, r3, r4, r5]) +
      hV (keyT [22, 35, r2, r3, r4, r5]) - hV (keyB [22, 35, r2, r3, r4, r5]) + FzF zq [22, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_35 = true := by decide +kernel
  simp only [chkB22_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 36, r2, r3, r4, r5]) - hH (keyL [22, 36, r2, r3, r4, r5]) +
      hV (keyT [22, 36, r2, r3, r4, r5]) - hV (keyB [22, 36, r2, r3, r4, r5]) + FzF zq [22, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_36 :
    ∀ r2, r2 < 64 → allowed (code3 22 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 36, r2, r3, r4, r5]) - hH (keyL [22, 36, r2, r3, r4, r5]) +
      hV (keyT [22, 36, r2, r3, r4, r5]) - hV (keyB [22, 36, r2, r3, r4, r5]) + FzF zq [22, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_36 = true := by decide +kernel
  simp only [chkB22_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 37, r2, r3, r4, r5]) - hH (keyL [22, 37, r2, r3, r4, r5]) +
      hV (keyT [22, 37, r2, r3, r4, r5]) - hV (keyB [22, 37, r2, r3, r4, r5]) + FzF zq [22, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_37 :
    ∀ r2, r2 < 64 → allowed (code3 22 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 37, r2, r3, r4, r5]) - hH (keyL [22, 37, r2, r3, r4, r5]) +
      hV (keyT [22, 37, r2, r3, r4, r5]) - hV (keyB [22, 37, r2, r3, r4, r5]) + FzF zq [22, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_37 = true := by decide +kernel
  simp only [chkB22_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 38, r2, r3, r4, r5]) - hH (keyL [22, 38, r2, r3, r4, r5]) +
      hV (keyT [22, 38, r2, r3, r4, r5]) - hV (keyB [22, 38, r2, r3, r4, r5]) + FzF zq [22, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_38 :
    ∀ r2, r2 < 64 → allowed (code3 22 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 38, r2, r3, r4, r5]) - hH (keyL [22, 38, r2, r3, r4, r5]) +
      hV (keyT [22, 38, r2, r3, r4, r5]) - hV (keyB [22, 38, r2, r3, r4, r5]) + FzF zq [22, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_38 = true := by decide +kernel
  simp only [chkB22_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 39, r2, r3, r4, r5]) - hH (keyL [22, 39, r2, r3, r4, r5]) +
      hV (keyT [22, 39, r2, r3, r4, r5]) - hV (keyB [22, 39, r2, r3, r4, r5]) + FzF zq [22, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_39 :
    ∀ r2, r2 < 64 → allowed (code3 22 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 39, r2, r3, r4, r5]) - hH (keyL [22, 39, r2, r3, r4, r5]) +
      hV (keyT [22, 39, r2, r3, r4, r5]) - hV (keyB [22, 39, r2, r3, r4, r5]) + FzF zq [22, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_39 = true := by decide +kernel
  simp only [chkB22_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 40, r2, r3, r4, r5]) - hH (keyL [22, 40, r2, r3, r4, r5]) +
      hV (keyT [22, 40, r2, r3, r4, r5]) - hV (keyB [22, 40, r2, r3, r4, r5]) + FzF zq [22, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_40 :
    ∀ r2, r2 < 64 → allowed (code3 22 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 40, r2, r3, r4, r5]) - hH (keyL [22, 40, r2, r3, r4, r5]) +
      hV (keyT [22, 40, r2, r3, r4, r5]) - hV (keyB [22, 40, r2, r3, r4, r5]) + FzF zq [22, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_40 = true := by decide +kernel
  simp only [chkB22_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 41, r2, r3, r4, r5]) - hH (keyL [22, 41, r2, r3, r4, r5]) +
      hV (keyT [22, 41, r2, r3, r4, r5]) - hV (keyB [22, 41, r2, r3, r4, r5]) + FzF zq [22, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_41 :
    ∀ r2, r2 < 64 → allowed (code3 22 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 41, r2, r3, r4, r5]) - hH (keyL [22, 41, r2, r3, r4, r5]) +
      hV (keyT [22, 41, r2, r3, r4, r5]) - hV (keyB [22, 41, r2, r3, r4, r5]) + FzF zq [22, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_41 = true := by decide +kernel
  simp only [chkB22_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 42, r2, r3, r4, r5]) - hH (keyL [22, 42, r2, r3, r4, r5]) +
      hV (keyT [22, 42, r2, r3, r4, r5]) - hV (keyB [22, 42, r2, r3, r4, r5]) + FzF zq [22, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_42 :
    ∀ r2, r2 < 64 → allowed (code3 22 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 42, r2, r3, r4, r5]) - hH (keyL [22, 42, r2, r3, r4, r5]) +
      hV (keyT [22, 42, r2, r3, r4, r5]) - hV (keyB [22, 42, r2, r3, r4, r5]) + FzF zq [22, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_42 = true := by decide +kernel
  simp only [chkB22_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 43, r2, r3, r4, r5]) - hH (keyL [22, 43, r2, r3, r4, r5]) +
      hV (keyT [22, 43, r2, r3, r4, r5]) - hV (keyB [22, 43, r2, r3, r4, r5]) + FzF zq [22, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_43 :
    ∀ r2, r2 < 64 → allowed (code3 22 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 43, r2, r3, r4, r5]) - hH (keyL [22, 43, r2, r3, r4, r5]) +
      hV (keyT [22, 43, r2, r3, r4, r5]) - hV (keyB [22, 43, r2, r3, r4, r5]) + FzF zq [22, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_43 = true := by decide +kernel
  simp only [chkB22_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 44, r2, r3, r4, r5]) - hH (keyL [22, 44, r2, r3, r4, r5]) +
      hV (keyT [22, 44, r2, r3, r4, r5]) - hV (keyB [22, 44, r2, r3, r4, r5]) + FzF zq [22, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_44 :
    ∀ r2, r2 < 64 → allowed (code3 22 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 44, r2, r3, r4, r5]) - hH (keyL [22, 44, r2, r3, r4, r5]) +
      hV (keyT [22, 44, r2, r3, r4, r5]) - hV (keyB [22, 44, r2, r3, r4, r5]) + FzF zq [22, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_44 = true := by decide +kernel
  simp only [chkB22_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 45, r2, r3, r4, r5]) - hH (keyL [22, 45, r2, r3, r4, r5]) +
      hV (keyT [22, 45, r2, r3, r4, r5]) - hV (keyB [22, 45, r2, r3, r4, r5]) + FzF zq [22, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_45 :
    ∀ r2, r2 < 64 → allowed (code3 22 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 45, r2, r3, r4, r5]) - hH (keyL [22, 45, r2, r3, r4, r5]) +
      hV (keyT [22, 45, r2, r3, r4, r5]) - hV (keyB [22, 45, r2, r3, r4, r5]) + FzF zq [22, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_45 = true := by decide +kernel
  simp only [chkB22_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 46, r2, r3, r4, r5]) - hH (keyL [22, 46, r2, r3, r4, r5]) +
      hV (keyT [22, 46, r2, r3, r4, r5]) - hV (keyB [22, 46, r2, r3, r4, r5]) + FzF zq [22, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_46 :
    ∀ r2, r2 < 64 → allowed (code3 22 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 46, r2, r3, r4, r5]) - hH (keyL [22, 46, r2, r3, r4, r5]) +
      hV (keyT [22, 46, r2, r3, r4, r5]) - hV (keyB [22, 46, r2, r3, r4, r5]) + FzF zq [22, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_46 = true := by decide +kernel
  simp only [chkB22_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 47, r2, r3, r4, r5]) - hH (keyL [22, 47, r2, r3, r4, r5]) +
      hV (keyT [22, 47, r2, r3, r4, r5]) - hV (keyB [22, 47, r2, r3, r4, r5]) + FzF zq [22, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_47 :
    ∀ r2, r2 < 64 → allowed (code3 22 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 47, r2, r3, r4, r5]) - hH (keyL [22, 47, r2, r3, r4, r5]) +
      hV (keyT [22, 47, r2, r3, r4, r5]) - hV (keyB [22, 47, r2, r3, r4, r5]) + FzF zq [22, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_47 = true := by decide +kernel
  simp only [chkB22_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 48, r2, r3, r4, r5]) - hH (keyL [22, 48, r2, r3, r4, r5]) +
      hV (keyT [22, 48, r2, r3, r4, r5]) - hV (keyB [22, 48, r2, r3, r4, r5]) + FzF zq [22, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_48 :
    ∀ r2, r2 < 64 → allowed (code3 22 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 48, r2, r3, r4, r5]) - hH (keyL [22, 48, r2, r3, r4, r5]) +
      hV (keyT [22, 48, r2, r3, r4, r5]) - hV (keyB [22, 48, r2, r3, r4, r5]) + FzF zq [22, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_48 = true := by decide +kernel
  simp only [chkB22_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 49, r2, r3, r4, r5]) - hH (keyL [22, 49, r2, r3, r4, r5]) +
      hV (keyT [22, 49, r2, r3, r4, r5]) - hV (keyB [22, 49, r2, r3, r4, r5]) + FzF zq [22, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_49 :
    ∀ r2, r2 < 64 → allowed (code3 22 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 49, r2, r3, r4, r5]) - hH (keyL [22, 49, r2, r3, r4, r5]) +
      hV (keyT [22, 49, r2, r3, r4, r5]) - hV (keyB [22, 49, r2, r3, r4, r5]) + FzF zq [22, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_49 = true := by decide +kernel
  simp only [chkB22_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 50, r2, r3, r4, r5]) - hH (keyL [22, 50, r2, r3, r4, r5]) +
      hV (keyT [22, 50, r2, r3, r4, r5]) - hV (keyB [22, 50, r2, r3, r4, r5]) + FzF zq [22, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_50 :
    ∀ r2, r2 < 64 → allowed (code3 22 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 50, r2, r3, r4, r5]) - hH (keyL [22, 50, r2, r3, r4, r5]) +
      hV (keyT [22, 50, r2, r3, r4, r5]) - hV (keyB [22, 50, r2, r3, r4, r5]) + FzF zq [22, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_50 = true := by decide +kernel
  simp only [chkB22_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 51, r2, r3, r4, r5]) - hH (keyL [22, 51, r2, r3, r4, r5]) +
      hV (keyT [22, 51, r2, r3, r4, r5]) - hV (keyB [22, 51, r2, r3, r4, r5]) + FzF zq [22, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_51 :
    ∀ r2, r2 < 64 → allowed (code3 22 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 51, r2, r3, r4, r5]) - hH (keyL [22, 51, r2, r3, r4, r5]) +
      hV (keyT [22, 51, r2, r3, r4, r5]) - hV (keyB [22, 51, r2, r3, r4, r5]) + FzF zq [22, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_51 = true := by decide +kernel
  simp only [chkB22_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 52, r2, r3, r4, r5]) - hH (keyL [22, 52, r2, r3, r4, r5]) +
      hV (keyT [22, 52, r2, r3, r4, r5]) - hV (keyB [22, 52, r2, r3, r4, r5]) + FzF zq [22, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_52 :
    ∀ r2, r2 < 64 → allowed (code3 22 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 52, r2, r3, r4, r5]) - hH (keyL [22, 52, r2, r3, r4, r5]) +
      hV (keyT [22, 52, r2, r3, r4, r5]) - hV (keyB [22, 52, r2, r3, r4, r5]) + FzF zq [22, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_52 = true := by decide +kernel
  simp only [chkB22_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 53, r2, r3, r4, r5]) - hH (keyL [22, 53, r2, r3, r4, r5]) +
      hV (keyT [22, 53, r2, r3, r4, r5]) - hV (keyB [22, 53, r2, r3, r4, r5]) + FzF zq [22, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_53 :
    ∀ r2, r2 < 64 → allowed (code3 22 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 53, r2, r3, r4, r5]) - hH (keyL [22, 53, r2, r3, r4, r5]) +
      hV (keyT [22, 53, r2, r3, r4, r5]) - hV (keyB [22, 53, r2, r3, r4, r5]) + FzF zq [22, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_53 = true := by decide +kernel
  simp only [chkB22_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 54, r2, r3, r4, r5]) - hH (keyL [22, 54, r2, r3, r4, r5]) +
      hV (keyT [22, 54, r2, r3, r4, r5]) - hV (keyB [22, 54, r2, r3, r4, r5]) + FzF zq [22, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_54 :
    ∀ r2, r2 < 64 → allowed (code3 22 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 54, r2, r3, r4, r5]) - hH (keyL [22, 54, r2, r3, r4, r5]) +
      hV (keyT [22, 54, r2, r3, r4, r5]) - hV (keyB [22, 54, r2, r3, r4, r5]) + FzF zq [22, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_54 = true := by decide +kernel
  simp only [chkB22_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 55, r2, r3, r4, r5]) - hH (keyL [22, 55, r2, r3, r4, r5]) +
      hV (keyT [22, 55, r2, r3, r4, r5]) - hV (keyB [22, 55, r2, r3, r4, r5]) + FzF zq [22, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_55 :
    ∀ r2, r2 < 64 → allowed (code3 22 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 55, r2, r3, r4, r5]) - hH (keyL [22, 55, r2, r3, r4, r5]) +
      hV (keyT [22, 55, r2, r3, r4, r5]) - hV (keyB [22, 55, r2, r3, r4, r5]) + FzF zq [22, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_55 = true := by decide +kernel
  simp only [chkB22_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 56, r2, r3, r4, r5]) - hH (keyL [22, 56, r2, r3, r4, r5]) +
      hV (keyT [22, 56, r2, r3, r4, r5]) - hV (keyB [22, 56, r2, r3, r4, r5]) + FzF zq [22, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_56 :
    ∀ r2, r2 < 64 → allowed (code3 22 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 56, r2, r3, r4, r5]) - hH (keyL [22, 56, r2, r3, r4, r5]) +
      hV (keyT [22, 56, r2, r3, r4, r5]) - hV (keyB [22, 56, r2, r3, r4, r5]) + FzF zq [22, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_56 = true := by decide +kernel
  simp only [chkB22_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 57, r2, r3, r4, r5]) - hH (keyL [22, 57, r2, r3, r4, r5]) +
      hV (keyT [22, 57, r2, r3, r4, r5]) - hV (keyB [22, 57, r2, r3, r4, r5]) + FzF zq [22, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_57 :
    ∀ r2, r2 < 64 → allowed (code3 22 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 57, r2, r3, r4, r5]) - hH (keyL [22, 57, r2, r3, r4, r5]) +
      hV (keyT [22, 57, r2, r3, r4, r5]) - hV (keyB [22, 57, r2, r3, r4, r5]) + FzF zq [22, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_57 = true := by decide +kernel
  simp only [chkB22_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 58, r2, r3, r4, r5]) - hH (keyL [22, 58, r2, r3, r4, r5]) +
      hV (keyT [22, 58, r2, r3, r4, r5]) - hV (keyB [22, 58, r2, r3, r4, r5]) + FzF zq [22, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_58 :
    ∀ r2, r2 < 64 → allowed (code3 22 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 58, r2, r3, r4, r5]) - hH (keyL [22, 58, r2, r3, r4, r5]) +
      hV (keyT [22, 58, r2, r3, r4, r5]) - hV (keyB [22, 58, r2, r3, r4, r5]) + FzF zq [22, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_58 = true := by decide +kernel
  simp only [chkB22_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 59, r2, r3, r4, r5]) - hH (keyL [22, 59, r2, r3, r4, r5]) +
      hV (keyT [22, 59, r2, r3, r4, r5]) - hV (keyB [22, 59, r2, r3, r4, r5]) + FzF zq [22, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_59 :
    ∀ r2, r2 < 64 → allowed (code3 22 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 59, r2, r3, r4, r5]) - hH (keyL [22, 59, r2, r3, r4, r5]) +
      hV (keyT [22, 59, r2, r3, r4, r5]) - hV (keyB [22, 59, r2, r3, r4, r5]) + FzF zq [22, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_59 = true := by decide +kernel
  simp only [chkB22_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 60, r2, r3, r4, r5]) - hH (keyL [22, 60, r2, r3, r4, r5]) +
      hV (keyT [22, 60, r2, r3, r4, r5]) - hV (keyB [22, 60, r2, r3, r4, r5]) + FzF zq [22, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_60 :
    ∀ r2, r2 < 64 → allowed (code3 22 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 60, r2, r3, r4, r5]) - hH (keyL [22, 60, r2, r3, r4, r5]) +
      hV (keyT [22, 60, r2, r3, r4, r5]) - hV (keyB [22, 60, r2, r3, r4, r5]) + FzF zq [22, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_60 = true := by decide +kernel
  simp only [chkB22_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 61, r2, r3, r4, r5]) - hH (keyL [22, 61, r2, r3, r4, r5]) +
      hV (keyT [22, 61, r2, r3, r4, r5]) - hV (keyB [22, 61, r2, r3, r4, r5]) + FzF zq [22, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_61 :
    ∀ r2, r2 < 64 → allowed (code3 22 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 61, r2, r3, r4, r5]) - hH (keyL [22, 61, r2, r3, r4, r5]) +
      hV (keyT [22, 61, r2, r3, r4, r5]) - hV (keyB [22, 61, r2, r3, r4, r5]) + FzF zq [22, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_61 = true := by decide +kernel
  simp only [chkB22_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 62, r2, r3, r4, r5]) - hH (keyL [22, 62, r2, r3, r4, r5]) +
      hV (keyT [22, 62, r2, r3, r4, r5]) - hV (keyB [22, 62, r2, r3, r4, r5]) + FzF zq [22, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_62 :
    ∀ r2, r2 < 64 → allowed (code3 22 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 62, r2, r3, r4, r5]) - hH (keyL [22, 62, r2, r3, r4, r5]) +
      hV (keyT [22, 62, r2, r3, r4, r5]) - hV (keyB [22, 62, r2, r3, r4, r5]) + FzF zq [22, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_62 = true := by decide +kernel
  simp only [chkB22_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB22_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 22 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [22, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 63, r2, r3, r4, r5]) - hH (keyL [22, 63, r2, r3, r4, r5]) +
      hV (keyT [22, 63, r2, r3, r4, r5]) - hV (keyB [22, 63, r2, r3, r4, r5]) + FzF zq [22, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk22_63 :
    ∀ r2, r2 < 64 → allowed (code3 22 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, 63, r2, r3, r4, r5]) - hH (keyL [22, 63, r2, r3, r4, r5]) +
      hV (keyT [22, 63, r2, r3, r4, r5]) - hV (keyB [22, 63, r2, r3, r4, r5]) + FzF zq [22, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB22_63 = true := by decide +kernel
  simp only [chkB22_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 22 satisfies the certificate inequality. -/
theorem chk22 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 22 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [22, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [22, r1, r2, r3, r4, r5]) - hH (keyL [22, r1, r2, r3, r4, r5]) +
      hV (keyT [22, r1, r2, r3, r4, r5]) - hV (keyB [22, r1, r2, r3, r4, r5]) + FzF zq [22, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk22_0
  · exact chk22_1
  · exact chk22_2
  · exact chk22_3
  · exact chk22_4
  · exact chk22_5
  · exact chk22_6
  · exact chk22_7
  · exact chk22_8
  · exact chk22_9
  · exact chk22_10
  · exact chk22_11
  · exact chk22_12
  · exact chk22_13
  · exact chk22_14
  · exact chk22_15
  · exact chk22_16
  · exact chk22_17
  · exact chk22_18
  · exact chk22_19
  · exact chk22_20
  · exact chk22_21
  · exact chk22_22
  · exact chk22_23
  · exact chk22_24
  · exact chk22_25
  · exact chk22_26
  · exact chk22_27
  · exact chk22_28
  · exact chk22_29
  · exact chk22_30
  · exact chk22_31
  · exact chk22_32
  · exact chk22_33
  · exact chk22_34
  · exact chk22_35
  · exact chk22_36
  · exact chk22_37
  · exact chk22_38
  · exact chk22_39
  · exact chk22_40
  · exact chk22_41
  · exact chk22_42
  · exact chk22_43
  · exact chk22_44
  · exact chk22_45
  · exact chk22_46
  · exact chk22_47
  · exact chk22_48
  · exact chk22_49
  · exact chk22_50
  · exact chk22_51
  · exact chk22_52
  · exact chk22_53
  · exact chk22_54
  · exact chk22_55
  · exact chk22_56
  · exact chk22_57
  · exact chk22_58
  · exact chk22_59
  · exact chk22_60
  · exact chk22_61
  · exact chk22_62
  · exact chk22_63

end ThinCoupled.Proto6
