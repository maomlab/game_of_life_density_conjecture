import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB23_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 0, r2, r3, r4, r5]) - hH (keyL [23, 0, r2, r3, r4, r5]) +
      hV (keyT [23, 0, r2, r3, r4, r5]) - hV (keyB [23, 0, r2, r3, r4, r5]) + FzF zq [23, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_0 :
    ∀ r2, r2 < 64 → allowed (code3 23 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 0, r2, r3, r4, r5]) - hH (keyL [23, 0, r2, r3, r4, r5]) +
      hV (keyT [23, 0, r2, r3, r4, r5]) - hV (keyB [23, 0, r2, r3, r4, r5]) + FzF zq [23, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_0 = true := by decide +kernel
  simp only [chkB23_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 1, r2, r3, r4, r5]) - hH (keyL [23, 1, r2, r3, r4, r5]) +
      hV (keyT [23, 1, r2, r3, r4, r5]) - hV (keyB [23, 1, r2, r3, r4, r5]) + FzF zq [23, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_1 :
    ∀ r2, r2 < 64 → allowed (code3 23 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 1, r2, r3, r4, r5]) - hH (keyL [23, 1, r2, r3, r4, r5]) +
      hV (keyT [23, 1, r2, r3, r4, r5]) - hV (keyB [23, 1, r2, r3, r4, r5]) + FzF zq [23, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_1 = true := by decide +kernel
  simp only [chkB23_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 2, r2, r3, r4, r5]) - hH (keyL [23, 2, r2, r3, r4, r5]) +
      hV (keyT [23, 2, r2, r3, r4, r5]) - hV (keyB [23, 2, r2, r3, r4, r5]) + FzF zq [23, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_2 :
    ∀ r2, r2 < 64 → allowed (code3 23 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 2, r2, r3, r4, r5]) - hH (keyL [23, 2, r2, r3, r4, r5]) +
      hV (keyT [23, 2, r2, r3, r4, r5]) - hV (keyB [23, 2, r2, r3, r4, r5]) + FzF zq [23, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_2 = true := by decide +kernel
  simp only [chkB23_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 3, r2, r3, r4, r5]) - hH (keyL [23, 3, r2, r3, r4, r5]) +
      hV (keyT [23, 3, r2, r3, r4, r5]) - hV (keyB [23, 3, r2, r3, r4, r5]) + FzF zq [23, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_3 :
    ∀ r2, r2 < 64 → allowed (code3 23 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 3, r2, r3, r4, r5]) - hH (keyL [23, 3, r2, r3, r4, r5]) +
      hV (keyT [23, 3, r2, r3, r4, r5]) - hV (keyB [23, 3, r2, r3, r4, r5]) + FzF zq [23, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_3 = true := by decide +kernel
  simp only [chkB23_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 4, r2, r3, r4, r5]) - hH (keyL [23, 4, r2, r3, r4, r5]) +
      hV (keyT [23, 4, r2, r3, r4, r5]) - hV (keyB [23, 4, r2, r3, r4, r5]) + FzF zq [23, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_4 :
    ∀ r2, r2 < 64 → allowed (code3 23 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 4, r2, r3, r4, r5]) - hH (keyL [23, 4, r2, r3, r4, r5]) +
      hV (keyT [23, 4, r2, r3, r4, r5]) - hV (keyB [23, 4, r2, r3, r4, r5]) + FzF zq [23, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_4 = true := by decide +kernel
  simp only [chkB23_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 5, r2, r3, r4, r5]) - hH (keyL [23, 5, r2, r3, r4, r5]) +
      hV (keyT [23, 5, r2, r3, r4, r5]) - hV (keyB [23, 5, r2, r3, r4, r5]) + FzF zq [23, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_5 :
    ∀ r2, r2 < 64 → allowed (code3 23 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 5, r2, r3, r4, r5]) - hH (keyL [23, 5, r2, r3, r4, r5]) +
      hV (keyT [23, 5, r2, r3, r4, r5]) - hV (keyB [23, 5, r2, r3, r4, r5]) + FzF zq [23, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_5 = true := by decide +kernel
  simp only [chkB23_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 6, r2, r3, r4, r5]) - hH (keyL [23, 6, r2, r3, r4, r5]) +
      hV (keyT [23, 6, r2, r3, r4, r5]) - hV (keyB [23, 6, r2, r3, r4, r5]) + FzF zq [23, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_6 :
    ∀ r2, r2 < 64 → allowed (code3 23 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 6, r2, r3, r4, r5]) - hH (keyL [23, 6, r2, r3, r4, r5]) +
      hV (keyT [23, 6, r2, r3, r4, r5]) - hV (keyB [23, 6, r2, r3, r4, r5]) + FzF zq [23, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_6 = true := by decide +kernel
  simp only [chkB23_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 7, r2, r3, r4, r5]) - hH (keyL [23, 7, r2, r3, r4, r5]) +
      hV (keyT [23, 7, r2, r3, r4, r5]) - hV (keyB [23, 7, r2, r3, r4, r5]) + FzF zq [23, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_7 :
    ∀ r2, r2 < 64 → allowed (code3 23 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 7, r2, r3, r4, r5]) - hH (keyL [23, 7, r2, r3, r4, r5]) +
      hV (keyT [23, 7, r2, r3, r4, r5]) - hV (keyB [23, 7, r2, r3, r4, r5]) + FzF zq [23, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_7 = true := by decide +kernel
  simp only [chkB23_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 8, r2, r3, r4, r5]) - hH (keyL [23, 8, r2, r3, r4, r5]) +
      hV (keyT [23, 8, r2, r3, r4, r5]) - hV (keyB [23, 8, r2, r3, r4, r5]) + FzF zq [23, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_8 :
    ∀ r2, r2 < 64 → allowed (code3 23 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 8, r2, r3, r4, r5]) - hH (keyL [23, 8, r2, r3, r4, r5]) +
      hV (keyT [23, 8, r2, r3, r4, r5]) - hV (keyB [23, 8, r2, r3, r4, r5]) + FzF zq [23, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_8 = true := by decide +kernel
  simp only [chkB23_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 9, r2, r3, r4, r5]) - hH (keyL [23, 9, r2, r3, r4, r5]) +
      hV (keyT [23, 9, r2, r3, r4, r5]) - hV (keyB [23, 9, r2, r3, r4, r5]) + FzF zq [23, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_9 :
    ∀ r2, r2 < 64 → allowed (code3 23 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 9, r2, r3, r4, r5]) - hH (keyL [23, 9, r2, r3, r4, r5]) +
      hV (keyT [23, 9, r2, r3, r4, r5]) - hV (keyB [23, 9, r2, r3, r4, r5]) + FzF zq [23, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_9 = true := by decide +kernel
  simp only [chkB23_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 10, r2, r3, r4, r5]) - hH (keyL [23, 10, r2, r3, r4, r5]) +
      hV (keyT [23, 10, r2, r3, r4, r5]) - hV (keyB [23, 10, r2, r3, r4, r5]) + FzF zq [23, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_10 :
    ∀ r2, r2 < 64 → allowed (code3 23 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 10, r2, r3, r4, r5]) - hH (keyL [23, 10, r2, r3, r4, r5]) +
      hV (keyT [23, 10, r2, r3, r4, r5]) - hV (keyB [23, 10, r2, r3, r4, r5]) + FzF zq [23, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_10 = true := by decide +kernel
  simp only [chkB23_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 11, r2, r3, r4, r5]) - hH (keyL [23, 11, r2, r3, r4, r5]) +
      hV (keyT [23, 11, r2, r3, r4, r5]) - hV (keyB [23, 11, r2, r3, r4, r5]) + FzF zq [23, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_11 :
    ∀ r2, r2 < 64 → allowed (code3 23 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 11, r2, r3, r4, r5]) - hH (keyL [23, 11, r2, r3, r4, r5]) +
      hV (keyT [23, 11, r2, r3, r4, r5]) - hV (keyB [23, 11, r2, r3, r4, r5]) + FzF zq [23, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_11 = true := by decide +kernel
  simp only [chkB23_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 12, r2, r3, r4, r5]) - hH (keyL [23, 12, r2, r3, r4, r5]) +
      hV (keyT [23, 12, r2, r3, r4, r5]) - hV (keyB [23, 12, r2, r3, r4, r5]) + FzF zq [23, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_12 :
    ∀ r2, r2 < 64 → allowed (code3 23 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 12, r2, r3, r4, r5]) - hH (keyL [23, 12, r2, r3, r4, r5]) +
      hV (keyT [23, 12, r2, r3, r4, r5]) - hV (keyB [23, 12, r2, r3, r4, r5]) + FzF zq [23, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_12 = true := by decide +kernel
  simp only [chkB23_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 13, r2, r3, r4, r5]) - hH (keyL [23, 13, r2, r3, r4, r5]) +
      hV (keyT [23, 13, r2, r3, r4, r5]) - hV (keyB [23, 13, r2, r3, r4, r5]) + FzF zq [23, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_13 :
    ∀ r2, r2 < 64 → allowed (code3 23 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 13, r2, r3, r4, r5]) - hH (keyL [23, 13, r2, r3, r4, r5]) +
      hV (keyT [23, 13, r2, r3, r4, r5]) - hV (keyB [23, 13, r2, r3, r4, r5]) + FzF zq [23, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_13 = true := by decide +kernel
  simp only [chkB23_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 14, r2, r3, r4, r5]) - hH (keyL [23, 14, r2, r3, r4, r5]) +
      hV (keyT [23, 14, r2, r3, r4, r5]) - hV (keyB [23, 14, r2, r3, r4, r5]) + FzF zq [23, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_14 :
    ∀ r2, r2 < 64 → allowed (code3 23 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 14, r2, r3, r4, r5]) - hH (keyL [23, 14, r2, r3, r4, r5]) +
      hV (keyT [23, 14, r2, r3, r4, r5]) - hV (keyB [23, 14, r2, r3, r4, r5]) + FzF zq [23, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_14 = true := by decide +kernel
  simp only [chkB23_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 15, r2, r3, r4, r5]) - hH (keyL [23, 15, r2, r3, r4, r5]) +
      hV (keyT [23, 15, r2, r3, r4, r5]) - hV (keyB [23, 15, r2, r3, r4, r5]) + FzF zq [23, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_15 :
    ∀ r2, r2 < 64 → allowed (code3 23 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 15, r2, r3, r4, r5]) - hH (keyL [23, 15, r2, r3, r4, r5]) +
      hV (keyT [23, 15, r2, r3, r4, r5]) - hV (keyB [23, 15, r2, r3, r4, r5]) + FzF zq [23, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_15 = true := by decide +kernel
  simp only [chkB23_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 16, r2, r3, r4, r5]) - hH (keyL [23, 16, r2, r3, r4, r5]) +
      hV (keyT [23, 16, r2, r3, r4, r5]) - hV (keyB [23, 16, r2, r3, r4, r5]) + FzF zq [23, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_16 :
    ∀ r2, r2 < 64 → allowed (code3 23 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 16, r2, r3, r4, r5]) - hH (keyL [23, 16, r2, r3, r4, r5]) +
      hV (keyT [23, 16, r2, r3, r4, r5]) - hV (keyB [23, 16, r2, r3, r4, r5]) + FzF zq [23, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_16 = true := by decide +kernel
  simp only [chkB23_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 17, r2, r3, r4, r5]) - hH (keyL [23, 17, r2, r3, r4, r5]) +
      hV (keyT [23, 17, r2, r3, r4, r5]) - hV (keyB [23, 17, r2, r3, r4, r5]) + FzF zq [23, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_17 :
    ∀ r2, r2 < 64 → allowed (code3 23 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 17, r2, r3, r4, r5]) - hH (keyL [23, 17, r2, r3, r4, r5]) +
      hV (keyT [23, 17, r2, r3, r4, r5]) - hV (keyB [23, 17, r2, r3, r4, r5]) + FzF zq [23, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_17 = true := by decide +kernel
  simp only [chkB23_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 18, r2, r3, r4, r5]) - hH (keyL [23, 18, r2, r3, r4, r5]) +
      hV (keyT [23, 18, r2, r3, r4, r5]) - hV (keyB [23, 18, r2, r3, r4, r5]) + FzF zq [23, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_18 :
    ∀ r2, r2 < 64 → allowed (code3 23 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 18, r2, r3, r4, r5]) - hH (keyL [23, 18, r2, r3, r4, r5]) +
      hV (keyT [23, 18, r2, r3, r4, r5]) - hV (keyB [23, 18, r2, r3, r4, r5]) + FzF zq [23, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_18 = true := by decide +kernel
  simp only [chkB23_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 19, r2, r3, r4, r5]) - hH (keyL [23, 19, r2, r3, r4, r5]) +
      hV (keyT [23, 19, r2, r3, r4, r5]) - hV (keyB [23, 19, r2, r3, r4, r5]) + FzF zq [23, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_19 :
    ∀ r2, r2 < 64 → allowed (code3 23 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 19, r2, r3, r4, r5]) - hH (keyL [23, 19, r2, r3, r4, r5]) +
      hV (keyT [23, 19, r2, r3, r4, r5]) - hV (keyB [23, 19, r2, r3, r4, r5]) + FzF zq [23, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_19 = true := by decide +kernel
  simp only [chkB23_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 20, r2, r3, r4, r5]) - hH (keyL [23, 20, r2, r3, r4, r5]) +
      hV (keyT [23, 20, r2, r3, r4, r5]) - hV (keyB [23, 20, r2, r3, r4, r5]) + FzF zq [23, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_20 :
    ∀ r2, r2 < 64 → allowed (code3 23 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 20, r2, r3, r4, r5]) - hH (keyL [23, 20, r2, r3, r4, r5]) +
      hV (keyT [23, 20, r2, r3, r4, r5]) - hV (keyB [23, 20, r2, r3, r4, r5]) + FzF zq [23, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_20 = true := by decide +kernel
  simp only [chkB23_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 21, r2, r3, r4, r5]) - hH (keyL [23, 21, r2, r3, r4, r5]) +
      hV (keyT [23, 21, r2, r3, r4, r5]) - hV (keyB [23, 21, r2, r3, r4, r5]) + FzF zq [23, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_21 :
    ∀ r2, r2 < 64 → allowed (code3 23 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 21, r2, r3, r4, r5]) - hH (keyL [23, 21, r2, r3, r4, r5]) +
      hV (keyT [23, 21, r2, r3, r4, r5]) - hV (keyB [23, 21, r2, r3, r4, r5]) + FzF zq [23, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_21 = true := by decide +kernel
  simp only [chkB23_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 22, r2, r3, r4, r5]) - hH (keyL [23, 22, r2, r3, r4, r5]) +
      hV (keyT [23, 22, r2, r3, r4, r5]) - hV (keyB [23, 22, r2, r3, r4, r5]) + FzF zq [23, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_22 :
    ∀ r2, r2 < 64 → allowed (code3 23 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 22, r2, r3, r4, r5]) - hH (keyL [23, 22, r2, r3, r4, r5]) +
      hV (keyT [23, 22, r2, r3, r4, r5]) - hV (keyB [23, 22, r2, r3, r4, r5]) + FzF zq [23, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_22 = true := by decide +kernel
  simp only [chkB23_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 23, r2, r3, r4, r5]) - hH (keyL [23, 23, r2, r3, r4, r5]) +
      hV (keyT [23, 23, r2, r3, r4, r5]) - hV (keyB [23, 23, r2, r3, r4, r5]) + FzF zq [23, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_23 :
    ∀ r2, r2 < 64 → allowed (code3 23 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 23, r2, r3, r4, r5]) - hH (keyL [23, 23, r2, r3, r4, r5]) +
      hV (keyT [23, 23, r2, r3, r4, r5]) - hV (keyB [23, 23, r2, r3, r4, r5]) + FzF zq [23, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_23 = true := by decide +kernel
  simp only [chkB23_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 24, r2, r3, r4, r5]) - hH (keyL [23, 24, r2, r3, r4, r5]) +
      hV (keyT [23, 24, r2, r3, r4, r5]) - hV (keyB [23, 24, r2, r3, r4, r5]) + FzF zq [23, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_24 :
    ∀ r2, r2 < 64 → allowed (code3 23 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 24, r2, r3, r4, r5]) - hH (keyL [23, 24, r2, r3, r4, r5]) +
      hV (keyT [23, 24, r2, r3, r4, r5]) - hV (keyB [23, 24, r2, r3, r4, r5]) + FzF zq [23, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_24 = true := by decide +kernel
  simp only [chkB23_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 25, r2, r3, r4, r5]) - hH (keyL [23, 25, r2, r3, r4, r5]) +
      hV (keyT [23, 25, r2, r3, r4, r5]) - hV (keyB [23, 25, r2, r3, r4, r5]) + FzF zq [23, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_25 :
    ∀ r2, r2 < 64 → allowed (code3 23 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 25, r2, r3, r4, r5]) - hH (keyL [23, 25, r2, r3, r4, r5]) +
      hV (keyT [23, 25, r2, r3, r4, r5]) - hV (keyB [23, 25, r2, r3, r4, r5]) + FzF zq [23, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_25 = true := by decide +kernel
  simp only [chkB23_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 26, r2, r3, r4, r5]) - hH (keyL [23, 26, r2, r3, r4, r5]) +
      hV (keyT [23, 26, r2, r3, r4, r5]) - hV (keyB [23, 26, r2, r3, r4, r5]) + FzF zq [23, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_26 :
    ∀ r2, r2 < 64 → allowed (code3 23 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 26, r2, r3, r4, r5]) - hH (keyL [23, 26, r2, r3, r4, r5]) +
      hV (keyT [23, 26, r2, r3, r4, r5]) - hV (keyB [23, 26, r2, r3, r4, r5]) + FzF zq [23, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_26 = true := by decide +kernel
  simp only [chkB23_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 27, r2, r3, r4, r5]) - hH (keyL [23, 27, r2, r3, r4, r5]) +
      hV (keyT [23, 27, r2, r3, r4, r5]) - hV (keyB [23, 27, r2, r3, r4, r5]) + FzF zq [23, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_27 :
    ∀ r2, r2 < 64 → allowed (code3 23 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 27, r2, r3, r4, r5]) - hH (keyL [23, 27, r2, r3, r4, r5]) +
      hV (keyT [23, 27, r2, r3, r4, r5]) - hV (keyB [23, 27, r2, r3, r4, r5]) + FzF zq [23, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_27 = true := by decide +kernel
  simp only [chkB23_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 28, r2, r3, r4, r5]) - hH (keyL [23, 28, r2, r3, r4, r5]) +
      hV (keyT [23, 28, r2, r3, r4, r5]) - hV (keyB [23, 28, r2, r3, r4, r5]) + FzF zq [23, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_28 :
    ∀ r2, r2 < 64 → allowed (code3 23 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 28, r2, r3, r4, r5]) - hH (keyL [23, 28, r2, r3, r4, r5]) +
      hV (keyT [23, 28, r2, r3, r4, r5]) - hV (keyB [23, 28, r2, r3, r4, r5]) + FzF zq [23, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_28 = true := by decide +kernel
  simp only [chkB23_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 29, r2, r3, r4, r5]) - hH (keyL [23, 29, r2, r3, r4, r5]) +
      hV (keyT [23, 29, r2, r3, r4, r5]) - hV (keyB [23, 29, r2, r3, r4, r5]) + FzF zq [23, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_29 :
    ∀ r2, r2 < 64 → allowed (code3 23 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 29, r2, r3, r4, r5]) - hH (keyL [23, 29, r2, r3, r4, r5]) +
      hV (keyT [23, 29, r2, r3, r4, r5]) - hV (keyB [23, 29, r2, r3, r4, r5]) + FzF zq [23, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_29 = true := by decide +kernel
  simp only [chkB23_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 30, r2, r3, r4, r5]) - hH (keyL [23, 30, r2, r3, r4, r5]) +
      hV (keyT [23, 30, r2, r3, r4, r5]) - hV (keyB [23, 30, r2, r3, r4, r5]) + FzF zq [23, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_30 :
    ∀ r2, r2 < 64 → allowed (code3 23 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 30, r2, r3, r4, r5]) - hH (keyL [23, 30, r2, r3, r4, r5]) +
      hV (keyT [23, 30, r2, r3, r4, r5]) - hV (keyB [23, 30, r2, r3, r4, r5]) + FzF zq [23, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_30 = true := by decide +kernel
  simp only [chkB23_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 31, r2, r3, r4, r5]) - hH (keyL [23, 31, r2, r3, r4, r5]) +
      hV (keyT [23, 31, r2, r3, r4, r5]) - hV (keyB [23, 31, r2, r3, r4, r5]) + FzF zq [23, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_31 :
    ∀ r2, r2 < 64 → allowed (code3 23 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 31, r2, r3, r4, r5]) - hH (keyL [23, 31, r2, r3, r4, r5]) +
      hV (keyT [23, 31, r2, r3, r4, r5]) - hV (keyB [23, 31, r2, r3, r4, r5]) + FzF zq [23, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_31 = true := by decide +kernel
  simp only [chkB23_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 32, r2, r3, r4, r5]) - hH (keyL [23, 32, r2, r3, r4, r5]) +
      hV (keyT [23, 32, r2, r3, r4, r5]) - hV (keyB [23, 32, r2, r3, r4, r5]) + FzF zq [23, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_32 :
    ∀ r2, r2 < 64 → allowed (code3 23 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 32, r2, r3, r4, r5]) - hH (keyL [23, 32, r2, r3, r4, r5]) +
      hV (keyT [23, 32, r2, r3, r4, r5]) - hV (keyB [23, 32, r2, r3, r4, r5]) + FzF zq [23, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_32 = true := by decide +kernel
  simp only [chkB23_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 33, r2, r3, r4, r5]) - hH (keyL [23, 33, r2, r3, r4, r5]) +
      hV (keyT [23, 33, r2, r3, r4, r5]) - hV (keyB [23, 33, r2, r3, r4, r5]) + FzF zq [23, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_33 :
    ∀ r2, r2 < 64 → allowed (code3 23 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 33, r2, r3, r4, r5]) - hH (keyL [23, 33, r2, r3, r4, r5]) +
      hV (keyT [23, 33, r2, r3, r4, r5]) - hV (keyB [23, 33, r2, r3, r4, r5]) + FzF zq [23, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_33 = true := by decide +kernel
  simp only [chkB23_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 34, r2, r3, r4, r5]) - hH (keyL [23, 34, r2, r3, r4, r5]) +
      hV (keyT [23, 34, r2, r3, r4, r5]) - hV (keyB [23, 34, r2, r3, r4, r5]) + FzF zq [23, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_34 :
    ∀ r2, r2 < 64 → allowed (code3 23 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 34, r2, r3, r4, r5]) - hH (keyL [23, 34, r2, r3, r4, r5]) +
      hV (keyT [23, 34, r2, r3, r4, r5]) - hV (keyB [23, 34, r2, r3, r4, r5]) + FzF zq [23, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_34 = true := by decide +kernel
  simp only [chkB23_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 35, r2, r3, r4, r5]) - hH (keyL [23, 35, r2, r3, r4, r5]) +
      hV (keyT [23, 35, r2, r3, r4, r5]) - hV (keyB [23, 35, r2, r3, r4, r5]) + FzF zq [23, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_35 :
    ∀ r2, r2 < 64 → allowed (code3 23 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 35, r2, r3, r4, r5]) - hH (keyL [23, 35, r2, r3, r4, r5]) +
      hV (keyT [23, 35, r2, r3, r4, r5]) - hV (keyB [23, 35, r2, r3, r4, r5]) + FzF zq [23, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_35 = true := by decide +kernel
  simp only [chkB23_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 36, r2, r3, r4, r5]) - hH (keyL [23, 36, r2, r3, r4, r5]) +
      hV (keyT [23, 36, r2, r3, r4, r5]) - hV (keyB [23, 36, r2, r3, r4, r5]) + FzF zq [23, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_36 :
    ∀ r2, r2 < 64 → allowed (code3 23 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 36, r2, r3, r4, r5]) - hH (keyL [23, 36, r2, r3, r4, r5]) +
      hV (keyT [23, 36, r2, r3, r4, r5]) - hV (keyB [23, 36, r2, r3, r4, r5]) + FzF zq [23, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_36 = true := by decide +kernel
  simp only [chkB23_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 37, r2, r3, r4, r5]) - hH (keyL [23, 37, r2, r3, r4, r5]) +
      hV (keyT [23, 37, r2, r3, r4, r5]) - hV (keyB [23, 37, r2, r3, r4, r5]) + FzF zq [23, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_37 :
    ∀ r2, r2 < 64 → allowed (code3 23 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 37, r2, r3, r4, r5]) - hH (keyL [23, 37, r2, r3, r4, r5]) +
      hV (keyT [23, 37, r2, r3, r4, r5]) - hV (keyB [23, 37, r2, r3, r4, r5]) + FzF zq [23, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_37 = true := by decide +kernel
  simp only [chkB23_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 38, r2, r3, r4, r5]) - hH (keyL [23, 38, r2, r3, r4, r5]) +
      hV (keyT [23, 38, r2, r3, r4, r5]) - hV (keyB [23, 38, r2, r3, r4, r5]) + FzF zq [23, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_38 :
    ∀ r2, r2 < 64 → allowed (code3 23 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 38, r2, r3, r4, r5]) - hH (keyL [23, 38, r2, r3, r4, r5]) +
      hV (keyT [23, 38, r2, r3, r4, r5]) - hV (keyB [23, 38, r2, r3, r4, r5]) + FzF zq [23, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_38 = true := by decide +kernel
  simp only [chkB23_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 39, r2, r3, r4, r5]) - hH (keyL [23, 39, r2, r3, r4, r5]) +
      hV (keyT [23, 39, r2, r3, r4, r5]) - hV (keyB [23, 39, r2, r3, r4, r5]) + FzF zq [23, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_39 :
    ∀ r2, r2 < 64 → allowed (code3 23 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 39, r2, r3, r4, r5]) - hH (keyL [23, 39, r2, r3, r4, r5]) +
      hV (keyT [23, 39, r2, r3, r4, r5]) - hV (keyB [23, 39, r2, r3, r4, r5]) + FzF zq [23, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_39 = true := by decide +kernel
  simp only [chkB23_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 40, r2, r3, r4, r5]) - hH (keyL [23, 40, r2, r3, r4, r5]) +
      hV (keyT [23, 40, r2, r3, r4, r5]) - hV (keyB [23, 40, r2, r3, r4, r5]) + FzF zq [23, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_40 :
    ∀ r2, r2 < 64 → allowed (code3 23 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 40, r2, r3, r4, r5]) - hH (keyL [23, 40, r2, r3, r4, r5]) +
      hV (keyT [23, 40, r2, r3, r4, r5]) - hV (keyB [23, 40, r2, r3, r4, r5]) + FzF zq [23, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_40 = true := by decide +kernel
  simp only [chkB23_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 41, r2, r3, r4, r5]) - hH (keyL [23, 41, r2, r3, r4, r5]) +
      hV (keyT [23, 41, r2, r3, r4, r5]) - hV (keyB [23, 41, r2, r3, r4, r5]) + FzF zq [23, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_41 :
    ∀ r2, r2 < 64 → allowed (code3 23 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 41, r2, r3, r4, r5]) - hH (keyL [23, 41, r2, r3, r4, r5]) +
      hV (keyT [23, 41, r2, r3, r4, r5]) - hV (keyB [23, 41, r2, r3, r4, r5]) + FzF zq [23, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_41 = true := by decide +kernel
  simp only [chkB23_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 42, r2, r3, r4, r5]) - hH (keyL [23, 42, r2, r3, r4, r5]) +
      hV (keyT [23, 42, r2, r3, r4, r5]) - hV (keyB [23, 42, r2, r3, r4, r5]) + FzF zq [23, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_42 :
    ∀ r2, r2 < 64 → allowed (code3 23 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 42, r2, r3, r4, r5]) - hH (keyL [23, 42, r2, r3, r4, r5]) +
      hV (keyT [23, 42, r2, r3, r4, r5]) - hV (keyB [23, 42, r2, r3, r4, r5]) + FzF zq [23, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_42 = true := by decide +kernel
  simp only [chkB23_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 43, r2, r3, r4, r5]) - hH (keyL [23, 43, r2, r3, r4, r5]) +
      hV (keyT [23, 43, r2, r3, r4, r5]) - hV (keyB [23, 43, r2, r3, r4, r5]) + FzF zq [23, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_43 :
    ∀ r2, r2 < 64 → allowed (code3 23 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 43, r2, r3, r4, r5]) - hH (keyL [23, 43, r2, r3, r4, r5]) +
      hV (keyT [23, 43, r2, r3, r4, r5]) - hV (keyB [23, 43, r2, r3, r4, r5]) + FzF zq [23, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_43 = true := by decide +kernel
  simp only [chkB23_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 44, r2, r3, r4, r5]) - hH (keyL [23, 44, r2, r3, r4, r5]) +
      hV (keyT [23, 44, r2, r3, r4, r5]) - hV (keyB [23, 44, r2, r3, r4, r5]) + FzF zq [23, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_44 :
    ∀ r2, r2 < 64 → allowed (code3 23 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 44, r2, r3, r4, r5]) - hH (keyL [23, 44, r2, r3, r4, r5]) +
      hV (keyT [23, 44, r2, r3, r4, r5]) - hV (keyB [23, 44, r2, r3, r4, r5]) + FzF zq [23, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_44 = true := by decide +kernel
  simp only [chkB23_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 45, r2, r3, r4, r5]) - hH (keyL [23, 45, r2, r3, r4, r5]) +
      hV (keyT [23, 45, r2, r3, r4, r5]) - hV (keyB [23, 45, r2, r3, r4, r5]) + FzF zq [23, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_45 :
    ∀ r2, r2 < 64 → allowed (code3 23 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 45, r2, r3, r4, r5]) - hH (keyL [23, 45, r2, r3, r4, r5]) +
      hV (keyT [23, 45, r2, r3, r4, r5]) - hV (keyB [23, 45, r2, r3, r4, r5]) + FzF zq [23, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_45 = true := by decide +kernel
  simp only [chkB23_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 46, r2, r3, r4, r5]) - hH (keyL [23, 46, r2, r3, r4, r5]) +
      hV (keyT [23, 46, r2, r3, r4, r5]) - hV (keyB [23, 46, r2, r3, r4, r5]) + FzF zq [23, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_46 :
    ∀ r2, r2 < 64 → allowed (code3 23 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 46, r2, r3, r4, r5]) - hH (keyL [23, 46, r2, r3, r4, r5]) +
      hV (keyT [23, 46, r2, r3, r4, r5]) - hV (keyB [23, 46, r2, r3, r4, r5]) + FzF zq [23, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_46 = true := by decide +kernel
  simp only [chkB23_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 47, r2, r3, r4, r5]) - hH (keyL [23, 47, r2, r3, r4, r5]) +
      hV (keyT [23, 47, r2, r3, r4, r5]) - hV (keyB [23, 47, r2, r3, r4, r5]) + FzF zq [23, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_47 :
    ∀ r2, r2 < 64 → allowed (code3 23 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 47, r2, r3, r4, r5]) - hH (keyL [23, 47, r2, r3, r4, r5]) +
      hV (keyT [23, 47, r2, r3, r4, r5]) - hV (keyB [23, 47, r2, r3, r4, r5]) + FzF zq [23, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_47 = true := by decide +kernel
  simp only [chkB23_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 48, r2, r3, r4, r5]) - hH (keyL [23, 48, r2, r3, r4, r5]) +
      hV (keyT [23, 48, r2, r3, r4, r5]) - hV (keyB [23, 48, r2, r3, r4, r5]) + FzF zq [23, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_48 :
    ∀ r2, r2 < 64 → allowed (code3 23 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 48, r2, r3, r4, r5]) - hH (keyL [23, 48, r2, r3, r4, r5]) +
      hV (keyT [23, 48, r2, r3, r4, r5]) - hV (keyB [23, 48, r2, r3, r4, r5]) + FzF zq [23, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_48 = true := by decide +kernel
  simp only [chkB23_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 49, r2, r3, r4, r5]) - hH (keyL [23, 49, r2, r3, r4, r5]) +
      hV (keyT [23, 49, r2, r3, r4, r5]) - hV (keyB [23, 49, r2, r3, r4, r5]) + FzF zq [23, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_49 :
    ∀ r2, r2 < 64 → allowed (code3 23 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 49, r2, r3, r4, r5]) - hH (keyL [23, 49, r2, r3, r4, r5]) +
      hV (keyT [23, 49, r2, r3, r4, r5]) - hV (keyB [23, 49, r2, r3, r4, r5]) + FzF zq [23, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_49 = true := by decide +kernel
  simp only [chkB23_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 50, r2, r3, r4, r5]) - hH (keyL [23, 50, r2, r3, r4, r5]) +
      hV (keyT [23, 50, r2, r3, r4, r5]) - hV (keyB [23, 50, r2, r3, r4, r5]) + FzF zq [23, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_50 :
    ∀ r2, r2 < 64 → allowed (code3 23 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 50, r2, r3, r4, r5]) - hH (keyL [23, 50, r2, r3, r4, r5]) +
      hV (keyT [23, 50, r2, r3, r4, r5]) - hV (keyB [23, 50, r2, r3, r4, r5]) + FzF zq [23, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_50 = true := by decide +kernel
  simp only [chkB23_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 51, r2, r3, r4, r5]) - hH (keyL [23, 51, r2, r3, r4, r5]) +
      hV (keyT [23, 51, r2, r3, r4, r5]) - hV (keyB [23, 51, r2, r3, r4, r5]) + FzF zq [23, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_51 :
    ∀ r2, r2 < 64 → allowed (code3 23 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 51, r2, r3, r4, r5]) - hH (keyL [23, 51, r2, r3, r4, r5]) +
      hV (keyT [23, 51, r2, r3, r4, r5]) - hV (keyB [23, 51, r2, r3, r4, r5]) + FzF zq [23, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_51 = true := by decide +kernel
  simp only [chkB23_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 52, r2, r3, r4, r5]) - hH (keyL [23, 52, r2, r3, r4, r5]) +
      hV (keyT [23, 52, r2, r3, r4, r5]) - hV (keyB [23, 52, r2, r3, r4, r5]) + FzF zq [23, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_52 :
    ∀ r2, r2 < 64 → allowed (code3 23 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 52, r2, r3, r4, r5]) - hH (keyL [23, 52, r2, r3, r4, r5]) +
      hV (keyT [23, 52, r2, r3, r4, r5]) - hV (keyB [23, 52, r2, r3, r4, r5]) + FzF zq [23, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_52 = true := by decide +kernel
  simp only [chkB23_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 53, r2, r3, r4, r5]) - hH (keyL [23, 53, r2, r3, r4, r5]) +
      hV (keyT [23, 53, r2, r3, r4, r5]) - hV (keyB [23, 53, r2, r3, r4, r5]) + FzF zq [23, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_53 :
    ∀ r2, r2 < 64 → allowed (code3 23 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 53, r2, r3, r4, r5]) - hH (keyL [23, 53, r2, r3, r4, r5]) +
      hV (keyT [23, 53, r2, r3, r4, r5]) - hV (keyB [23, 53, r2, r3, r4, r5]) + FzF zq [23, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_53 = true := by decide +kernel
  simp only [chkB23_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 54, r2, r3, r4, r5]) - hH (keyL [23, 54, r2, r3, r4, r5]) +
      hV (keyT [23, 54, r2, r3, r4, r5]) - hV (keyB [23, 54, r2, r3, r4, r5]) + FzF zq [23, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_54 :
    ∀ r2, r2 < 64 → allowed (code3 23 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 54, r2, r3, r4, r5]) - hH (keyL [23, 54, r2, r3, r4, r5]) +
      hV (keyT [23, 54, r2, r3, r4, r5]) - hV (keyB [23, 54, r2, r3, r4, r5]) + FzF zq [23, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_54 = true := by decide +kernel
  simp only [chkB23_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 55, r2, r3, r4, r5]) - hH (keyL [23, 55, r2, r3, r4, r5]) +
      hV (keyT [23, 55, r2, r3, r4, r5]) - hV (keyB [23, 55, r2, r3, r4, r5]) + FzF zq [23, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_55 :
    ∀ r2, r2 < 64 → allowed (code3 23 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 55, r2, r3, r4, r5]) - hH (keyL [23, 55, r2, r3, r4, r5]) +
      hV (keyT [23, 55, r2, r3, r4, r5]) - hV (keyB [23, 55, r2, r3, r4, r5]) + FzF zq [23, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_55 = true := by decide +kernel
  simp only [chkB23_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 56, r2, r3, r4, r5]) - hH (keyL [23, 56, r2, r3, r4, r5]) +
      hV (keyT [23, 56, r2, r3, r4, r5]) - hV (keyB [23, 56, r2, r3, r4, r5]) + FzF zq [23, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_56 :
    ∀ r2, r2 < 64 → allowed (code3 23 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 56, r2, r3, r4, r5]) - hH (keyL [23, 56, r2, r3, r4, r5]) +
      hV (keyT [23, 56, r2, r3, r4, r5]) - hV (keyB [23, 56, r2, r3, r4, r5]) + FzF zq [23, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_56 = true := by decide +kernel
  simp only [chkB23_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 57, r2, r3, r4, r5]) - hH (keyL [23, 57, r2, r3, r4, r5]) +
      hV (keyT [23, 57, r2, r3, r4, r5]) - hV (keyB [23, 57, r2, r3, r4, r5]) + FzF zq [23, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_57 :
    ∀ r2, r2 < 64 → allowed (code3 23 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 57, r2, r3, r4, r5]) - hH (keyL [23, 57, r2, r3, r4, r5]) +
      hV (keyT [23, 57, r2, r3, r4, r5]) - hV (keyB [23, 57, r2, r3, r4, r5]) + FzF zq [23, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_57 = true := by decide +kernel
  simp only [chkB23_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 58, r2, r3, r4, r5]) - hH (keyL [23, 58, r2, r3, r4, r5]) +
      hV (keyT [23, 58, r2, r3, r4, r5]) - hV (keyB [23, 58, r2, r3, r4, r5]) + FzF zq [23, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_58 :
    ∀ r2, r2 < 64 → allowed (code3 23 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 58, r2, r3, r4, r5]) - hH (keyL [23, 58, r2, r3, r4, r5]) +
      hV (keyT [23, 58, r2, r3, r4, r5]) - hV (keyB [23, 58, r2, r3, r4, r5]) + FzF zq [23, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_58 = true := by decide +kernel
  simp only [chkB23_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 59, r2, r3, r4, r5]) - hH (keyL [23, 59, r2, r3, r4, r5]) +
      hV (keyT [23, 59, r2, r3, r4, r5]) - hV (keyB [23, 59, r2, r3, r4, r5]) + FzF zq [23, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_59 :
    ∀ r2, r2 < 64 → allowed (code3 23 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 59, r2, r3, r4, r5]) - hH (keyL [23, 59, r2, r3, r4, r5]) +
      hV (keyT [23, 59, r2, r3, r4, r5]) - hV (keyB [23, 59, r2, r3, r4, r5]) + FzF zq [23, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_59 = true := by decide +kernel
  simp only [chkB23_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 60, r2, r3, r4, r5]) - hH (keyL [23, 60, r2, r3, r4, r5]) +
      hV (keyT [23, 60, r2, r3, r4, r5]) - hV (keyB [23, 60, r2, r3, r4, r5]) + FzF zq [23, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_60 :
    ∀ r2, r2 < 64 → allowed (code3 23 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 60, r2, r3, r4, r5]) - hH (keyL [23, 60, r2, r3, r4, r5]) +
      hV (keyT [23, 60, r2, r3, r4, r5]) - hV (keyB [23, 60, r2, r3, r4, r5]) + FzF zq [23, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_60 = true := by decide +kernel
  simp only [chkB23_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 61, r2, r3, r4, r5]) - hH (keyL [23, 61, r2, r3, r4, r5]) +
      hV (keyT [23, 61, r2, r3, r4, r5]) - hV (keyB [23, 61, r2, r3, r4, r5]) + FzF zq [23, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_61 :
    ∀ r2, r2 < 64 → allowed (code3 23 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 61, r2, r3, r4, r5]) - hH (keyL [23, 61, r2, r3, r4, r5]) +
      hV (keyT [23, 61, r2, r3, r4, r5]) - hV (keyB [23, 61, r2, r3, r4, r5]) + FzF zq [23, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_61 = true := by decide +kernel
  simp only [chkB23_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 62, r2, r3, r4, r5]) - hH (keyL [23, 62, r2, r3, r4, r5]) +
      hV (keyT [23, 62, r2, r3, r4, r5]) - hV (keyB [23, 62, r2, r3, r4, r5]) + FzF zq [23, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_62 :
    ∀ r2, r2 < 64 → allowed (code3 23 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 62, r2, r3, r4, r5]) - hH (keyL [23, 62, r2, r3, r4, r5]) +
      hV (keyT [23, 62, r2, r3, r4, r5]) - hV (keyB [23, 62, r2, r3, r4, r5]) + FzF zq [23, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_62 = true := by decide +kernel
  simp only [chkB23_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB23_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 23 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [23, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 63, r2, r3, r4, r5]) - hH (keyL [23, 63, r2, r3, r4, r5]) +
      hV (keyT [23, 63, r2, r3, r4, r5]) - hV (keyB [23, 63, r2, r3, r4, r5]) + FzF zq [23, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk23_63 :
    ∀ r2, r2 < 64 → allowed (code3 23 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, 63, r2, r3, r4, r5]) - hH (keyL [23, 63, r2, r3, r4, r5]) +
      hV (keyT [23, 63, r2, r3, r4, r5]) - hV (keyB [23, 63, r2, r3, r4, r5]) + FzF zq [23, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB23_63 = true := by decide +kernel
  simp only [chkB23_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 23 satisfies the certificate inequality. -/
theorem chk23 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 23 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [23, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [23, r1, r2, r3, r4, r5]) - hH (keyL [23, r1, r2, r3, r4, r5]) +
      hV (keyT [23, r1, r2, r3, r4, r5]) - hV (keyB [23, r1, r2, r3, r4, r5]) + FzF zq [23, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk23_0
  · exact chk23_1
  · exact chk23_2
  · exact chk23_3
  · exact chk23_4
  · exact chk23_5
  · exact chk23_6
  · exact chk23_7
  · exact chk23_8
  · exact chk23_9
  · exact chk23_10
  · exact chk23_11
  · exact chk23_12
  · exact chk23_13
  · exact chk23_14
  · exact chk23_15
  · exact chk23_16
  · exact chk23_17
  · exact chk23_18
  · exact chk23_19
  · exact chk23_20
  · exact chk23_21
  · exact chk23_22
  · exact chk23_23
  · exact chk23_24
  · exact chk23_25
  · exact chk23_26
  · exact chk23_27
  · exact chk23_28
  · exact chk23_29
  · exact chk23_30
  · exact chk23_31
  · exact chk23_32
  · exact chk23_33
  · exact chk23_34
  · exact chk23_35
  · exact chk23_36
  · exact chk23_37
  · exact chk23_38
  · exact chk23_39
  · exact chk23_40
  · exact chk23_41
  · exact chk23_42
  · exact chk23_43
  · exact chk23_44
  · exact chk23_45
  · exact chk23_46
  · exact chk23_47
  · exact chk23_48
  · exact chk23_49
  · exact chk23_50
  · exact chk23_51
  · exact chk23_52
  · exact chk23_53
  · exact chk23_54
  · exact chk23_55
  · exact chk23_56
  · exact chk23_57
  · exact chk23_58
  · exact chk23_59
  · exact chk23_60
  · exact chk23_61
  · exact chk23_62
  · exact chk23_63

end ThinCoupled.Proto6
