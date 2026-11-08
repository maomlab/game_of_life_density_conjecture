import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB7_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 0, r2, r3, r4, r5]) - hH (keyL [7, 0, r2, r3, r4, r5]) +
      hV (keyT [7, 0, r2, r3, r4, r5]) - hV (keyB [7, 0, r2, r3, r4, r5]) + FzF zq [7, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_0 :
    ∀ r2, r2 < 64 → allowed (code3 7 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 0, r2, r3, r4, r5]) - hH (keyL [7, 0, r2, r3, r4, r5]) +
      hV (keyT [7, 0, r2, r3, r4, r5]) - hV (keyB [7, 0, r2, r3, r4, r5]) + FzF zq [7, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_0 = true := by decide +kernel
  simp only [chkB7_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 1, r2, r3, r4, r5]) - hH (keyL [7, 1, r2, r3, r4, r5]) +
      hV (keyT [7, 1, r2, r3, r4, r5]) - hV (keyB [7, 1, r2, r3, r4, r5]) + FzF zq [7, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_1 :
    ∀ r2, r2 < 64 → allowed (code3 7 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 1, r2, r3, r4, r5]) - hH (keyL [7, 1, r2, r3, r4, r5]) +
      hV (keyT [7, 1, r2, r3, r4, r5]) - hV (keyB [7, 1, r2, r3, r4, r5]) + FzF zq [7, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_1 = true := by decide +kernel
  simp only [chkB7_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 2, r2, r3, r4, r5]) - hH (keyL [7, 2, r2, r3, r4, r5]) +
      hV (keyT [7, 2, r2, r3, r4, r5]) - hV (keyB [7, 2, r2, r3, r4, r5]) + FzF zq [7, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_2 :
    ∀ r2, r2 < 64 → allowed (code3 7 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 2, r2, r3, r4, r5]) - hH (keyL [7, 2, r2, r3, r4, r5]) +
      hV (keyT [7, 2, r2, r3, r4, r5]) - hV (keyB [7, 2, r2, r3, r4, r5]) + FzF zq [7, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_2 = true := by decide +kernel
  simp only [chkB7_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 3, r2, r3, r4, r5]) - hH (keyL [7, 3, r2, r3, r4, r5]) +
      hV (keyT [7, 3, r2, r3, r4, r5]) - hV (keyB [7, 3, r2, r3, r4, r5]) + FzF zq [7, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_3 :
    ∀ r2, r2 < 64 → allowed (code3 7 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 3, r2, r3, r4, r5]) - hH (keyL [7, 3, r2, r3, r4, r5]) +
      hV (keyT [7, 3, r2, r3, r4, r5]) - hV (keyB [7, 3, r2, r3, r4, r5]) + FzF zq [7, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_3 = true := by decide +kernel
  simp only [chkB7_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 4, r2, r3, r4, r5]) - hH (keyL [7, 4, r2, r3, r4, r5]) +
      hV (keyT [7, 4, r2, r3, r4, r5]) - hV (keyB [7, 4, r2, r3, r4, r5]) + FzF zq [7, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_4 :
    ∀ r2, r2 < 64 → allowed (code3 7 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 4, r2, r3, r4, r5]) - hH (keyL [7, 4, r2, r3, r4, r5]) +
      hV (keyT [7, 4, r2, r3, r4, r5]) - hV (keyB [7, 4, r2, r3, r4, r5]) + FzF zq [7, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_4 = true := by decide +kernel
  simp only [chkB7_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 5, r2, r3, r4, r5]) - hH (keyL [7, 5, r2, r3, r4, r5]) +
      hV (keyT [7, 5, r2, r3, r4, r5]) - hV (keyB [7, 5, r2, r3, r4, r5]) + FzF zq [7, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_5 :
    ∀ r2, r2 < 64 → allowed (code3 7 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 5, r2, r3, r4, r5]) - hH (keyL [7, 5, r2, r3, r4, r5]) +
      hV (keyT [7, 5, r2, r3, r4, r5]) - hV (keyB [7, 5, r2, r3, r4, r5]) + FzF zq [7, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_5 = true := by decide +kernel
  simp only [chkB7_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 6, r2, r3, r4, r5]) - hH (keyL [7, 6, r2, r3, r4, r5]) +
      hV (keyT [7, 6, r2, r3, r4, r5]) - hV (keyB [7, 6, r2, r3, r4, r5]) + FzF zq [7, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_6 :
    ∀ r2, r2 < 64 → allowed (code3 7 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 6, r2, r3, r4, r5]) - hH (keyL [7, 6, r2, r3, r4, r5]) +
      hV (keyT [7, 6, r2, r3, r4, r5]) - hV (keyB [7, 6, r2, r3, r4, r5]) + FzF zq [7, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_6 = true := by decide +kernel
  simp only [chkB7_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 7, r2, r3, r4, r5]) - hH (keyL [7, 7, r2, r3, r4, r5]) +
      hV (keyT [7, 7, r2, r3, r4, r5]) - hV (keyB [7, 7, r2, r3, r4, r5]) + FzF zq [7, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_7 :
    ∀ r2, r2 < 64 → allowed (code3 7 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 7, r2, r3, r4, r5]) - hH (keyL [7, 7, r2, r3, r4, r5]) +
      hV (keyT [7, 7, r2, r3, r4, r5]) - hV (keyB [7, 7, r2, r3, r4, r5]) + FzF zq [7, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_7 = true := by decide +kernel
  simp only [chkB7_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 8, r2, r3, r4, r5]) - hH (keyL [7, 8, r2, r3, r4, r5]) +
      hV (keyT [7, 8, r2, r3, r4, r5]) - hV (keyB [7, 8, r2, r3, r4, r5]) + FzF zq [7, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_8 :
    ∀ r2, r2 < 64 → allowed (code3 7 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 8, r2, r3, r4, r5]) - hH (keyL [7, 8, r2, r3, r4, r5]) +
      hV (keyT [7, 8, r2, r3, r4, r5]) - hV (keyB [7, 8, r2, r3, r4, r5]) + FzF zq [7, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_8 = true := by decide +kernel
  simp only [chkB7_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 9, r2, r3, r4, r5]) - hH (keyL [7, 9, r2, r3, r4, r5]) +
      hV (keyT [7, 9, r2, r3, r4, r5]) - hV (keyB [7, 9, r2, r3, r4, r5]) + FzF zq [7, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_9 :
    ∀ r2, r2 < 64 → allowed (code3 7 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 9, r2, r3, r4, r5]) - hH (keyL [7, 9, r2, r3, r4, r5]) +
      hV (keyT [7, 9, r2, r3, r4, r5]) - hV (keyB [7, 9, r2, r3, r4, r5]) + FzF zq [7, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_9 = true := by decide +kernel
  simp only [chkB7_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 10, r2, r3, r4, r5]) - hH (keyL [7, 10, r2, r3, r4, r5]) +
      hV (keyT [7, 10, r2, r3, r4, r5]) - hV (keyB [7, 10, r2, r3, r4, r5]) + FzF zq [7, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_10 :
    ∀ r2, r2 < 64 → allowed (code3 7 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 10, r2, r3, r4, r5]) - hH (keyL [7, 10, r2, r3, r4, r5]) +
      hV (keyT [7, 10, r2, r3, r4, r5]) - hV (keyB [7, 10, r2, r3, r4, r5]) + FzF zq [7, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_10 = true := by decide +kernel
  simp only [chkB7_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 11, r2, r3, r4, r5]) - hH (keyL [7, 11, r2, r3, r4, r5]) +
      hV (keyT [7, 11, r2, r3, r4, r5]) - hV (keyB [7, 11, r2, r3, r4, r5]) + FzF zq [7, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_11 :
    ∀ r2, r2 < 64 → allowed (code3 7 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 11, r2, r3, r4, r5]) - hH (keyL [7, 11, r2, r3, r4, r5]) +
      hV (keyT [7, 11, r2, r3, r4, r5]) - hV (keyB [7, 11, r2, r3, r4, r5]) + FzF zq [7, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_11 = true := by decide +kernel
  simp only [chkB7_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 12, r2, r3, r4, r5]) - hH (keyL [7, 12, r2, r3, r4, r5]) +
      hV (keyT [7, 12, r2, r3, r4, r5]) - hV (keyB [7, 12, r2, r3, r4, r5]) + FzF zq [7, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_12 :
    ∀ r2, r2 < 64 → allowed (code3 7 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 12, r2, r3, r4, r5]) - hH (keyL [7, 12, r2, r3, r4, r5]) +
      hV (keyT [7, 12, r2, r3, r4, r5]) - hV (keyB [7, 12, r2, r3, r4, r5]) + FzF zq [7, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_12 = true := by decide +kernel
  simp only [chkB7_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 13, r2, r3, r4, r5]) - hH (keyL [7, 13, r2, r3, r4, r5]) +
      hV (keyT [7, 13, r2, r3, r4, r5]) - hV (keyB [7, 13, r2, r3, r4, r5]) + FzF zq [7, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_13 :
    ∀ r2, r2 < 64 → allowed (code3 7 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 13, r2, r3, r4, r5]) - hH (keyL [7, 13, r2, r3, r4, r5]) +
      hV (keyT [7, 13, r2, r3, r4, r5]) - hV (keyB [7, 13, r2, r3, r4, r5]) + FzF zq [7, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_13 = true := by decide +kernel
  simp only [chkB7_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 14, r2, r3, r4, r5]) - hH (keyL [7, 14, r2, r3, r4, r5]) +
      hV (keyT [7, 14, r2, r3, r4, r5]) - hV (keyB [7, 14, r2, r3, r4, r5]) + FzF zq [7, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_14 :
    ∀ r2, r2 < 64 → allowed (code3 7 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 14, r2, r3, r4, r5]) - hH (keyL [7, 14, r2, r3, r4, r5]) +
      hV (keyT [7, 14, r2, r3, r4, r5]) - hV (keyB [7, 14, r2, r3, r4, r5]) + FzF zq [7, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_14 = true := by decide +kernel
  simp only [chkB7_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 15, r2, r3, r4, r5]) - hH (keyL [7, 15, r2, r3, r4, r5]) +
      hV (keyT [7, 15, r2, r3, r4, r5]) - hV (keyB [7, 15, r2, r3, r4, r5]) + FzF zq [7, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_15 :
    ∀ r2, r2 < 64 → allowed (code3 7 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 15, r2, r3, r4, r5]) - hH (keyL [7, 15, r2, r3, r4, r5]) +
      hV (keyT [7, 15, r2, r3, r4, r5]) - hV (keyB [7, 15, r2, r3, r4, r5]) + FzF zq [7, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_15 = true := by decide +kernel
  simp only [chkB7_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 16, r2, r3, r4, r5]) - hH (keyL [7, 16, r2, r3, r4, r5]) +
      hV (keyT [7, 16, r2, r3, r4, r5]) - hV (keyB [7, 16, r2, r3, r4, r5]) + FzF zq [7, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_16 :
    ∀ r2, r2 < 64 → allowed (code3 7 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 16, r2, r3, r4, r5]) - hH (keyL [7, 16, r2, r3, r4, r5]) +
      hV (keyT [7, 16, r2, r3, r4, r5]) - hV (keyB [7, 16, r2, r3, r4, r5]) + FzF zq [7, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_16 = true := by decide +kernel
  simp only [chkB7_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 17, r2, r3, r4, r5]) - hH (keyL [7, 17, r2, r3, r4, r5]) +
      hV (keyT [7, 17, r2, r3, r4, r5]) - hV (keyB [7, 17, r2, r3, r4, r5]) + FzF zq [7, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_17 :
    ∀ r2, r2 < 64 → allowed (code3 7 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 17, r2, r3, r4, r5]) - hH (keyL [7, 17, r2, r3, r4, r5]) +
      hV (keyT [7, 17, r2, r3, r4, r5]) - hV (keyB [7, 17, r2, r3, r4, r5]) + FzF zq [7, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_17 = true := by decide +kernel
  simp only [chkB7_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 18, r2, r3, r4, r5]) - hH (keyL [7, 18, r2, r3, r4, r5]) +
      hV (keyT [7, 18, r2, r3, r4, r5]) - hV (keyB [7, 18, r2, r3, r4, r5]) + FzF zq [7, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_18 :
    ∀ r2, r2 < 64 → allowed (code3 7 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 18, r2, r3, r4, r5]) - hH (keyL [7, 18, r2, r3, r4, r5]) +
      hV (keyT [7, 18, r2, r3, r4, r5]) - hV (keyB [7, 18, r2, r3, r4, r5]) + FzF zq [7, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_18 = true := by decide +kernel
  simp only [chkB7_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 19, r2, r3, r4, r5]) - hH (keyL [7, 19, r2, r3, r4, r5]) +
      hV (keyT [7, 19, r2, r3, r4, r5]) - hV (keyB [7, 19, r2, r3, r4, r5]) + FzF zq [7, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_19 :
    ∀ r2, r2 < 64 → allowed (code3 7 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 19, r2, r3, r4, r5]) - hH (keyL [7, 19, r2, r3, r4, r5]) +
      hV (keyT [7, 19, r2, r3, r4, r5]) - hV (keyB [7, 19, r2, r3, r4, r5]) + FzF zq [7, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_19 = true := by decide +kernel
  simp only [chkB7_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 20, r2, r3, r4, r5]) - hH (keyL [7, 20, r2, r3, r4, r5]) +
      hV (keyT [7, 20, r2, r3, r4, r5]) - hV (keyB [7, 20, r2, r3, r4, r5]) + FzF zq [7, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_20 :
    ∀ r2, r2 < 64 → allowed (code3 7 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 20, r2, r3, r4, r5]) - hH (keyL [7, 20, r2, r3, r4, r5]) +
      hV (keyT [7, 20, r2, r3, r4, r5]) - hV (keyB [7, 20, r2, r3, r4, r5]) + FzF zq [7, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_20 = true := by decide +kernel
  simp only [chkB7_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 21, r2, r3, r4, r5]) - hH (keyL [7, 21, r2, r3, r4, r5]) +
      hV (keyT [7, 21, r2, r3, r4, r5]) - hV (keyB [7, 21, r2, r3, r4, r5]) + FzF zq [7, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_21 :
    ∀ r2, r2 < 64 → allowed (code3 7 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 21, r2, r3, r4, r5]) - hH (keyL [7, 21, r2, r3, r4, r5]) +
      hV (keyT [7, 21, r2, r3, r4, r5]) - hV (keyB [7, 21, r2, r3, r4, r5]) + FzF zq [7, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_21 = true := by decide +kernel
  simp only [chkB7_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 22, r2, r3, r4, r5]) - hH (keyL [7, 22, r2, r3, r4, r5]) +
      hV (keyT [7, 22, r2, r3, r4, r5]) - hV (keyB [7, 22, r2, r3, r4, r5]) + FzF zq [7, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_22 :
    ∀ r2, r2 < 64 → allowed (code3 7 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 22, r2, r3, r4, r5]) - hH (keyL [7, 22, r2, r3, r4, r5]) +
      hV (keyT [7, 22, r2, r3, r4, r5]) - hV (keyB [7, 22, r2, r3, r4, r5]) + FzF zq [7, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_22 = true := by decide +kernel
  simp only [chkB7_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 23, r2, r3, r4, r5]) - hH (keyL [7, 23, r2, r3, r4, r5]) +
      hV (keyT [7, 23, r2, r3, r4, r5]) - hV (keyB [7, 23, r2, r3, r4, r5]) + FzF zq [7, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_23 :
    ∀ r2, r2 < 64 → allowed (code3 7 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 23, r2, r3, r4, r5]) - hH (keyL [7, 23, r2, r3, r4, r5]) +
      hV (keyT [7, 23, r2, r3, r4, r5]) - hV (keyB [7, 23, r2, r3, r4, r5]) + FzF zq [7, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_23 = true := by decide +kernel
  simp only [chkB7_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 24, r2, r3, r4, r5]) - hH (keyL [7, 24, r2, r3, r4, r5]) +
      hV (keyT [7, 24, r2, r3, r4, r5]) - hV (keyB [7, 24, r2, r3, r4, r5]) + FzF zq [7, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_24 :
    ∀ r2, r2 < 64 → allowed (code3 7 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 24, r2, r3, r4, r5]) - hH (keyL [7, 24, r2, r3, r4, r5]) +
      hV (keyT [7, 24, r2, r3, r4, r5]) - hV (keyB [7, 24, r2, r3, r4, r5]) + FzF zq [7, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_24 = true := by decide +kernel
  simp only [chkB7_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 25, r2, r3, r4, r5]) - hH (keyL [7, 25, r2, r3, r4, r5]) +
      hV (keyT [7, 25, r2, r3, r4, r5]) - hV (keyB [7, 25, r2, r3, r4, r5]) + FzF zq [7, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_25 :
    ∀ r2, r2 < 64 → allowed (code3 7 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 25, r2, r3, r4, r5]) - hH (keyL [7, 25, r2, r3, r4, r5]) +
      hV (keyT [7, 25, r2, r3, r4, r5]) - hV (keyB [7, 25, r2, r3, r4, r5]) + FzF zq [7, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_25 = true := by decide +kernel
  simp only [chkB7_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 26, r2, r3, r4, r5]) - hH (keyL [7, 26, r2, r3, r4, r5]) +
      hV (keyT [7, 26, r2, r3, r4, r5]) - hV (keyB [7, 26, r2, r3, r4, r5]) + FzF zq [7, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_26 :
    ∀ r2, r2 < 64 → allowed (code3 7 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 26, r2, r3, r4, r5]) - hH (keyL [7, 26, r2, r3, r4, r5]) +
      hV (keyT [7, 26, r2, r3, r4, r5]) - hV (keyB [7, 26, r2, r3, r4, r5]) + FzF zq [7, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_26 = true := by decide +kernel
  simp only [chkB7_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 27, r2, r3, r4, r5]) - hH (keyL [7, 27, r2, r3, r4, r5]) +
      hV (keyT [7, 27, r2, r3, r4, r5]) - hV (keyB [7, 27, r2, r3, r4, r5]) + FzF zq [7, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_27 :
    ∀ r2, r2 < 64 → allowed (code3 7 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 27, r2, r3, r4, r5]) - hH (keyL [7, 27, r2, r3, r4, r5]) +
      hV (keyT [7, 27, r2, r3, r4, r5]) - hV (keyB [7, 27, r2, r3, r4, r5]) + FzF zq [7, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_27 = true := by decide +kernel
  simp only [chkB7_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 28, r2, r3, r4, r5]) - hH (keyL [7, 28, r2, r3, r4, r5]) +
      hV (keyT [7, 28, r2, r3, r4, r5]) - hV (keyB [7, 28, r2, r3, r4, r5]) + FzF zq [7, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_28 :
    ∀ r2, r2 < 64 → allowed (code3 7 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 28, r2, r3, r4, r5]) - hH (keyL [7, 28, r2, r3, r4, r5]) +
      hV (keyT [7, 28, r2, r3, r4, r5]) - hV (keyB [7, 28, r2, r3, r4, r5]) + FzF zq [7, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_28 = true := by decide +kernel
  simp only [chkB7_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 29, r2, r3, r4, r5]) - hH (keyL [7, 29, r2, r3, r4, r5]) +
      hV (keyT [7, 29, r2, r3, r4, r5]) - hV (keyB [7, 29, r2, r3, r4, r5]) + FzF zq [7, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_29 :
    ∀ r2, r2 < 64 → allowed (code3 7 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 29, r2, r3, r4, r5]) - hH (keyL [7, 29, r2, r3, r4, r5]) +
      hV (keyT [7, 29, r2, r3, r4, r5]) - hV (keyB [7, 29, r2, r3, r4, r5]) + FzF zq [7, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_29 = true := by decide +kernel
  simp only [chkB7_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 30, r2, r3, r4, r5]) - hH (keyL [7, 30, r2, r3, r4, r5]) +
      hV (keyT [7, 30, r2, r3, r4, r5]) - hV (keyB [7, 30, r2, r3, r4, r5]) + FzF zq [7, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_30 :
    ∀ r2, r2 < 64 → allowed (code3 7 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 30, r2, r3, r4, r5]) - hH (keyL [7, 30, r2, r3, r4, r5]) +
      hV (keyT [7, 30, r2, r3, r4, r5]) - hV (keyB [7, 30, r2, r3, r4, r5]) + FzF zq [7, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_30 = true := by decide +kernel
  simp only [chkB7_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 31, r2, r3, r4, r5]) - hH (keyL [7, 31, r2, r3, r4, r5]) +
      hV (keyT [7, 31, r2, r3, r4, r5]) - hV (keyB [7, 31, r2, r3, r4, r5]) + FzF zq [7, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_31 :
    ∀ r2, r2 < 64 → allowed (code3 7 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 31, r2, r3, r4, r5]) - hH (keyL [7, 31, r2, r3, r4, r5]) +
      hV (keyT [7, 31, r2, r3, r4, r5]) - hV (keyB [7, 31, r2, r3, r4, r5]) + FzF zq [7, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_31 = true := by decide +kernel
  simp only [chkB7_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 32, r2, r3, r4, r5]) - hH (keyL [7, 32, r2, r3, r4, r5]) +
      hV (keyT [7, 32, r2, r3, r4, r5]) - hV (keyB [7, 32, r2, r3, r4, r5]) + FzF zq [7, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_32 :
    ∀ r2, r2 < 64 → allowed (code3 7 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 32, r2, r3, r4, r5]) - hH (keyL [7, 32, r2, r3, r4, r5]) +
      hV (keyT [7, 32, r2, r3, r4, r5]) - hV (keyB [7, 32, r2, r3, r4, r5]) + FzF zq [7, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_32 = true := by decide +kernel
  simp only [chkB7_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 33, r2, r3, r4, r5]) - hH (keyL [7, 33, r2, r3, r4, r5]) +
      hV (keyT [7, 33, r2, r3, r4, r5]) - hV (keyB [7, 33, r2, r3, r4, r5]) + FzF zq [7, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_33 :
    ∀ r2, r2 < 64 → allowed (code3 7 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 33, r2, r3, r4, r5]) - hH (keyL [7, 33, r2, r3, r4, r5]) +
      hV (keyT [7, 33, r2, r3, r4, r5]) - hV (keyB [7, 33, r2, r3, r4, r5]) + FzF zq [7, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_33 = true := by decide +kernel
  simp only [chkB7_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 34, r2, r3, r4, r5]) - hH (keyL [7, 34, r2, r3, r4, r5]) +
      hV (keyT [7, 34, r2, r3, r4, r5]) - hV (keyB [7, 34, r2, r3, r4, r5]) + FzF zq [7, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_34 :
    ∀ r2, r2 < 64 → allowed (code3 7 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 34, r2, r3, r4, r5]) - hH (keyL [7, 34, r2, r3, r4, r5]) +
      hV (keyT [7, 34, r2, r3, r4, r5]) - hV (keyB [7, 34, r2, r3, r4, r5]) + FzF zq [7, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_34 = true := by decide +kernel
  simp only [chkB7_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 35, r2, r3, r4, r5]) - hH (keyL [7, 35, r2, r3, r4, r5]) +
      hV (keyT [7, 35, r2, r3, r4, r5]) - hV (keyB [7, 35, r2, r3, r4, r5]) + FzF zq [7, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_35 :
    ∀ r2, r2 < 64 → allowed (code3 7 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 35, r2, r3, r4, r5]) - hH (keyL [7, 35, r2, r3, r4, r5]) +
      hV (keyT [7, 35, r2, r3, r4, r5]) - hV (keyB [7, 35, r2, r3, r4, r5]) + FzF zq [7, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_35 = true := by decide +kernel
  simp only [chkB7_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 36, r2, r3, r4, r5]) - hH (keyL [7, 36, r2, r3, r4, r5]) +
      hV (keyT [7, 36, r2, r3, r4, r5]) - hV (keyB [7, 36, r2, r3, r4, r5]) + FzF zq [7, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_36 :
    ∀ r2, r2 < 64 → allowed (code3 7 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 36, r2, r3, r4, r5]) - hH (keyL [7, 36, r2, r3, r4, r5]) +
      hV (keyT [7, 36, r2, r3, r4, r5]) - hV (keyB [7, 36, r2, r3, r4, r5]) + FzF zq [7, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_36 = true := by decide +kernel
  simp only [chkB7_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 37, r2, r3, r4, r5]) - hH (keyL [7, 37, r2, r3, r4, r5]) +
      hV (keyT [7, 37, r2, r3, r4, r5]) - hV (keyB [7, 37, r2, r3, r4, r5]) + FzF zq [7, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_37 :
    ∀ r2, r2 < 64 → allowed (code3 7 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 37, r2, r3, r4, r5]) - hH (keyL [7, 37, r2, r3, r4, r5]) +
      hV (keyT [7, 37, r2, r3, r4, r5]) - hV (keyB [7, 37, r2, r3, r4, r5]) + FzF zq [7, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_37 = true := by decide +kernel
  simp only [chkB7_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 38, r2, r3, r4, r5]) - hH (keyL [7, 38, r2, r3, r4, r5]) +
      hV (keyT [7, 38, r2, r3, r4, r5]) - hV (keyB [7, 38, r2, r3, r4, r5]) + FzF zq [7, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_38 :
    ∀ r2, r2 < 64 → allowed (code3 7 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 38, r2, r3, r4, r5]) - hH (keyL [7, 38, r2, r3, r4, r5]) +
      hV (keyT [7, 38, r2, r3, r4, r5]) - hV (keyB [7, 38, r2, r3, r4, r5]) + FzF zq [7, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_38 = true := by decide +kernel
  simp only [chkB7_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 39, r2, r3, r4, r5]) - hH (keyL [7, 39, r2, r3, r4, r5]) +
      hV (keyT [7, 39, r2, r3, r4, r5]) - hV (keyB [7, 39, r2, r3, r4, r5]) + FzF zq [7, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_39 :
    ∀ r2, r2 < 64 → allowed (code3 7 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 39, r2, r3, r4, r5]) - hH (keyL [7, 39, r2, r3, r4, r5]) +
      hV (keyT [7, 39, r2, r3, r4, r5]) - hV (keyB [7, 39, r2, r3, r4, r5]) + FzF zq [7, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_39 = true := by decide +kernel
  simp only [chkB7_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 40, r2, r3, r4, r5]) - hH (keyL [7, 40, r2, r3, r4, r5]) +
      hV (keyT [7, 40, r2, r3, r4, r5]) - hV (keyB [7, 40, r2, r3, r4, r5]) + FzF zq [7, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_40 :
    ∀ r2, r2 < 64 → allowed (code3 7 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 40, r2, r3, r4, r5]) - hH (keyL [7, 40, r2, r3, r4, r5]) +
      hV (keyT [7, 40, r2, r3, r4, r5]) - hV (keyB [7, 40, r2, r3, r4, r5]) + FzF zq [7, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_40 = true := by decide +kernel
  simp only [chkB7_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 41, r2, r3, r4, r5]) - hH (keyL [7, 41, r2, r3, r4, r5]) +
      hV (keyT [7, 41, r2, r3, r4, r5]) - hV (keyB [7, 41, r2, r3, r4, r5]) + FzF zq [7, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_41 :
    ∀ r2, r2 < 64 → allowed (code3 7 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 41, r2, r3, r4, r5]) - hH (keyL [7, 41, r2, r3, r4, r5]) +
      hV (keyT [7, 41, r2, r3, r4, r5]) - hV (keyB [7, 41, r2, r3, r4, r5]) + FzF zq [7, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_41 = true := by decide +kernel
  simp only [chkB7_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 42, r2, r3, r4, r5]) - hH (keyL [7, 42, r2, r3, r4, r5]) +
      hV (keyT [7, 42, r2, r3, r4, r5]) - hV (keyB [7, 42, r2, r3, r4, r5]) + FzF zq [7, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_42 :
    ∀ r2, r2 < 64 → allowed (code3 7 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 42, r2, r3, r4, r5]) - hH (keyL [7, 42, r2, r3, r4, r5]) +
      hV (keyT [7, 42, r2, r3, r4, r5]) - hV (keyB [7, 42, r2, r3, r4, r5]) + FzF zq [7, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_42 = true := by decide +kernel
  simp only [chkB7_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 43, r2, r3, r4, r5]) - hH (keyL [7, 43, r2, r3, r4, r5]) +
      hV (keyT [7, 43, r2, r3, r4, r5]) - hV (keyB [7, 43, r2, r3, r4, r5]) + FzF zq [7, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_43 :
    ∀ r2, r2 < 64 → allowed (code3 7 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 43, r2, r3, r4, r5]) - hH (keyL [7, 43, r2, r3, r4, r5]) +
      hV (keyT [7, 43, r2, r3, r4, r5]) - hV (keyB [7, 43, r2, r3, r4, r5]) + FzF zq [7, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_43 = true := by decide +kernel
  simp only [chkB7_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 44, r2, r3, r4, r5]) - hH (keyL [7, 44, r2, r3, r4, r5]) +
      hV (keyT [7, 44, r2, r3, r4, r5]) - hV (keyB [7, 44, r2, r3, r4, r5]) + FzF zq [7, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_44 :
    ∀ r2, r2 < 64 → allowed (code3 7 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 44, r2, r3, r4, r5]) - hH (keyL [7, 44, r2, r3, r4, r5]) +
      hV (keyT [7, 44, r2, r3, r4, r5]) - hV (keyB [7, 44, r2, r3, r4, r5]) + FzF zq [7, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_44 = true := by decide +kernel
  simp only [chkB7_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 45, r2, r3, r4, r5]) - hH (keyL [7, 45, r2, r3, r4, r5]) +
      hV (keyT [7, 45, r2, r3, r4, r5]) - hV (keyB [7, 45, r2, r3, r4, r5]) + FzF zq [7, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_45 :
    ∀ r2, r2 < 64 → allowed (code3 7 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 45, r2, r3, r4, r5]) - hH (keyL [7, 45, r2, r3, r4, r5]) +
      hV (keyT [7, 45, r2, r3, r4, r5]) - hV (keyB [7, 45, r2, r3, r4, r5]) + FzF zq [7, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_45 = true := by decide +kernel
  simp only [chkB7_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 46, r2, r3, r4, r5]) - hH (keyL [7, 46, r2, r3, r4, r5]) +
      hV (keyT [7, 46, r2, r3, r4, r5]) - hV (keyB [7, 46, r2, r3, r4, r5]) + FzF zq [7, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_46 :
    ∀ r2, r2 < 64 → allowed (code3 7 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 46, r2, r3, r4, r5]) - hH (keyL [7, 46, r2, r3, r4, r5]) +
      hV (keyT [7, 46, r2, r3, r4, r5]) - hV (keyB [7, 46, r2, r3, r4, r5]) + FzF zq [7, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_46 = true := by decide +kernel
  simp only [chkB7_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 47, r2, r3, r4, r5]) - hH (keyL [7, 47, r2, r3, r4, r5]) +
      hV (keyT [7, 47, r2, r3, r4, r5]) - hV (keyB [7, 47, r2, r3, r4, r5]) + FzF zq [7, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_47 :
    ∀ r2, r2 < 64 → allowed (code3 7 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 47, r2, r3, r4, r5]) - hH (keyL [7, 47, r2, r3, r4, r5]) +
      hV (keyT [7, 47, r2, r3, r4, r5]) - hV (keyB [7, 47, r2, r3, r4, r5]) + FzF zq [7, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_47 = true := by decide +kernel
  simp only [chkB7_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 48, r2, r3, r4, r5]) - hH (keyL [7, 48, r2, r3, r4, r5]) +
      hV (keyT [7, 48, r2, r3, r4, r5]) - hV (keyB [7, 48, r2, r3, r4, r5]) + FzF zq [7, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_48 :
    ∀ r2, r2 < 64 → allowed (code3 7 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 48, r2, r3, r4, r5]) - hH (keyL [7, 48, r2, r3, r4, r5]) +
      hV (keyT [7, 48, r2, r3, r4, r5]) - hV (keyB [7, 48, r2, r3, r4, r5]) + FzF zq [7, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_48 = true := by decide +kernel
  simp only [chkB7_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 49, r2, r3, r4, r5]) - hH (keyL [7, 49, r2, r3, r4, r5]) +
      hV (keyT [7, 49, r2, r3, r4, r5]) - hV (keyB [7, 49, r2, r3, r4, r5]) + FzF zq [7, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_49 :
    ∀ r2, r2 < 64 → allowed (code3 7 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 49, r2, r3, r4, r5]) - hH (keyL [7, 49, r2, r3, r4, r5]) +
      hV (keyT [7, 49, r2, r3, r4, r5]) - hV (keyB [7, 49, r2, r3, r4, r5]) + FzF zq [7, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_49 = true := by decide +kernel
  simp only [chkB7_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 50, r2, r3, r4, r5]) - hH (keyL [7, 50, r2, r3, r4, r5]) +
      hV (keyT [7, 50, r2, r3, r4, r5]) - hV (keyB [7, 50, r2, r3, r4, r5]) + FzF zq [7, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_50 :
    ∀ r2, r2 < 64 → allowed (code3 7 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 50, r2, r3, r4, r5]) - hH (keyL [7, 50, r2, r3, r4, r5]) +
      hV (keyT [7, 50, r2, r3, r4, r5]) - hV (keyB [7, 50, r2, r3, r4, r5]) + FzF zq [7, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_50 = true := by decide +kernel
  simp only [chkB7_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 51, r2, r3, r4, r5]) - hH (keyL [7, 51, r2, r3, r4, r5]) +
      hV (keyT [7, 51, r2, r3, r4, r5]) - hV (keyB [7, 51, r2, r3, r4, r5]) + FzF zq [7, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_51 :
    ∀ r2, r2 < 64 → allowed (code3 7 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 51, r2, r3, r4, r5]) - hH (keyL [7, 51, r2, r3, r4, r5]) +
      hV (keyT [7, 51, r2, r3, r4, r5]) - hV (keyB [7, 51, r2, r3, r4, r5]) + FzF zq [7, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_51 = true := by decide +kernel
  simp only [chkB7_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 52, r2, r3, r4, r5]) - hH (keyL [7, 52, r2, r3, r4, r5]) +
      hV (keyT [7, 52, r2, r3, r4, r5]) - hV (keyB [7, 52, r2, r3, r4, r5]) + FzF zq [7, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_52 :
    ∀ r2, r2 < 64 → allowed (code3 7 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 52, r2, r3, r4, r5]) - hH (keyL [7, 52, r2, r3, r4, r5]) +
      hV (keyT [7, 52, r2, r3, r4, r5]) - hV (keyB [7, 52, r2, r3, r4, r5]) + FzF zq [7, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_52 = true := by decide +kernel
  simp only [chkB7_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 53, r2, r3, r4, r5]) - hH (keyL [7, 53, r2, r3, r4, r5]) +
      hV (keyT [7, 53, r2, r3, r4, r5]) - hV (keyB [7, 53, r2, r3, r4, r5]) + FzF zq [7, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_53 :
    ∀ r2, r2 < 64 → allowed (code3 7 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 53, r2, r3, r4, r5]) - hH (keyL [7, 53, r2, r3, r4, r5]) +
      hV (keyT [7, 53, r2, r3, r4, r5]) - hV (keyB [7, 53, r2, r3, r4, r5]) + FzF zq [7, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_53 = true := by decide +kernel
  simp only [chkB7_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 54, r2, r3, r4, r5]) - hH (keyL [7, 54, r2, r3, r4, r5]) +
      hV (keyT [7, 54, r2, r3, r4, r5]) - hV (keyB [7, 54, r2, r3, r4, r5]) + FzF zq [7, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_54 :
    ∀ r2, r2 < 64 → allowed (code3 7 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 54, r2, r3, r4, r5]) - hH (keyL [7, 54, r2, r3, r4, r5]) +
      hV (keyT [7, 54, r2, r3, r4, r5]) - hV (keyB [7, 54, r2, r3, r4, r5]) + FzF zq [7, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_54 = true := by decide +kernel
  simp only [chkB7_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 55, r2, r3, r4, r5]) - hH (keyL [7, 55, r2, r3, r4, r5]) +
      hV (keyT [7, 55, r2, r3, r4, r5]) - hV (keyB [7, 55, r2, r3, r4, r5]) + FzF zq [7, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_55 :
    ∀ r2, r2 < 64 → allowed (code3 7 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 55, r2, r3, r4, r5]) - hH (keyL [7, 55, r2, r3, r4, r5]) +
      hV (keyT [7, 55, r2, r3, r4, r5]) - hV (keyB [7, 55, r2, r3, r4, r5]) + FzF zq [7, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_55 = true := by decide +kernel
  simp only [chkB7_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 56, r2, r3, r4, r5]) - hH (keyL [7, 56, r2, r3, r4, r5]) +
      hV (keyT [7, 56, r2, r3, r4, r5]) - hV (keyB [7, 56, r2, r3, r4, r5]) + FzF zq [7, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_56 :
    ∀ r2, r2 < 64 → allowed (code3 7 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 56, r2, r3, r4, r5]) - hH (keyL [7, 56, r2, r3, r4, r5]) +
      hV (keyT [7, 56, r2, r3, r4, r5]) - hV (keyB [7, 56, r2, r3, r4, r5]) + FzF zq [7, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_56 = true := by decide +kernel
  simp only [chkB7_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 57, r2, r3, r4, r5]) - hH (keyL [7, 57, r2, r3, r4, r5]) +
      hV (keyT [7, 57, r2, r3, r4, r5]) - hV (keyB [7, 57, r2, r3, r4, r5]) + FzF zq [7, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_57 :
    ∀ r2, r2 < 64 → allowed (code3 7 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 57, r2, r3, r4, r5]) - hH (keyL [7, 57, r2, r3, r4, r5]) +
      hV (keyT [7, 57, r2, r3, r4, r5]) - hV (keyB [7, 57, r2, r3, r4, r5]) + FzF zq [7, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_57 = true := by decide +kernel
  simp only [chkB7_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 58, r2, r3, r4, r5]) - hH (keyL [7, 58, r2, r3, r4, r5]) +
      hV (keyT [7, 58, r2, r3, r4, r5]) - hV (keyB [7, 58, r2, r3, r4, r5]) + FzF zq [7, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_58 :
    ∀ r2, r2 < 64 → allowed (code3 7 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 58, r2, r3, r4, r5]) - hH (keyL [7, 58, r2, r3, r4, r5]) +
      hV (keyT [7, 58, r2, r3, r4, r5]) - hV (keyB [7, 58, r2, r3, r4, r5]) + FzF zq [7, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_58 = true := by decide +kernel
  simp only [chkB7_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 59, r2, r3, r4, r5]) - hH (keyL [7, 59, r2, r3, r4, r5]) +
      hV (keyT [7, 59, r2, r3, r4, r5]) - hV (keyB [7, 59, r2, r3, r4, r5]) + FzF zq [7, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_59 :
    ∀ r2, r2 < 64 → allowed (code3 7 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 59, r2, r3, r4, r5]) - hH (keyL [7, 59, r2, r3, r4, r5]) +
      hV (keyT [7, 59, r2, r3, r4, r5]) - hV (keyB [7, 59, r2, r3, r4, r5]) + FzF zq [7, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_59 = true := by decide +kernel
  simp only [chkB7_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 60, r2, r3, r4, r5]) - hH (keyL [7, 60, r2, r3, r4, r5]) +
      hV (keyT [7, 60, r2, r3, r4, r5]) - hV (keyB [7, 60, r2, r3, r4, r5]) + FzF zq [7, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_60 :
    ∀ r2, r2 < 64 → allowed (code3 7 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 60, r2, r3, r4, r5]) - hH (keyL [7, 60, r2, r3, r4, r5]) +
      hV (keyT [7, 60, r2, r3, r4, r5]) - hV (keyB [7, 60, r2, r3, r4, r5]) + FzF zq [7, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_60 = true := by decide +kernel
  simp only [chkB7_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 61, r2, r3, r4, r5]) - hH (keyL [7, 61, r2, r3, r4, r5]) +
      hV (keyT [7, 61, r2, r3, r4, r5]) - hV (keyB [7, 61, r2, r3, r4, r5]) + FzF zq [7, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_61 :
    ∀ r2, r2 < 64 → allowed (code3 7 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 61, r2, r3, r4, r5]) - hH (keyL [7, 61, r2, r3, r4, r5]) +
      hV (keyT [7, 61, r2, r3, r4, r5]) - hV (keyB [7, 61, r2, r3, r4, r5]) + FzF zq [7, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_61 = true := by decide +kernel
  simp only [chkB7_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 62, r2, r3, r4, r5]) - hH (keyL [7, 62, r2, r3, r4, r5]) +
      hV (keyT [7, 62, r2, r3, r4, r5]) - hV (keyB [7, 62, r2, r3, r4, r5]) + FzF zq [7, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_62 :
    ∀ r2, r2 < 64 → allowed (code3 7 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 62, r2, r3, r4, r5]) - hH (keyL [7, 62, r2, r3, r4, r5]) +
      hV (keyT [7, 62, r2, r3, r4, r5]) - hV (keyB [7, 62, r2, r3, r4, r5]) + FzF zq [7, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_62 = true := by decide +kernel
  simp only [chkB7_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB7_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 7 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [7, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 63, r2, r3, r4, r5]) - hH (keyL [7, 63, r2, r3, r4, r5]) +
      hV (keyT [7, 63, r2, r3, r4, r5]) - hV (keyB [7, 63, r2, r3, r4, r5]) + FzF zq [7, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk7_63 :
    ∀ r2, r2 < 64 → allowed (code3 7 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, 63, r2, r3, r4, r5]) - hH (keyL [7, 63, r2, r3, r4, r5]) +
      hV (keyT [7, 63, r2, r3, r4, r5]) - hV (keyB [7, 63, r2, r3, r4, r5]) + FzF zq [7, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB7_63 = true := by decide +kernel
  simp only [chkB7_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 7 satisfies the certificate inequality. -/
theorem chk7 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 7 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [7, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [7, r1, r2, r3, r4, r5]) - hH (keyL [7, r1, r2, r3, r4, r5]) +
      hV (keyT [7, r1, r2, r3, r4, r5]) - hV (keyB [7, r1, r2, r3, r4, r5]) + FzF zq [7, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk7_0
  · exact chk7_1
  · exact chk7_2
  · exact chk7_3
  · exact chk7_4
  · exact chk7_5
  · exact chk7_6
  · exact chk7_7
  · exact chk7_8
  · exact chk7_9
  · exact chk7_10
  · exact chk7_11
  · exact chk7_12
  · exact chk7_13
  · exact chk7_14
  · exact chk7_15
  · exact chk7_16
  · exact chk7_17
  · exact chk7_18
  · exact chk7_19
  · exact chk7_20
  · exact chk7_21
  · exact chk7_22
  · exact chk7_23
  · exact chk7_24
  · exact chk7_25
  · exact chk7_26
  · exact chk7_27
  · exact chk7_28
  · exact chk7_29
  · exact chk7_30
  · exact chk7_31
  · exact chk7_32
  · exact chk7_33
  · exact chk7_34
  · exact chk7_35
  · exact chk7_36
  · exact chk7_37
  · exact chk7_38
  · exact chk7_39
  · exact chk7_40
  · exact chk7_41
  · exact chk7_42
  · exact chk7_43
  · exact chk7_44
  · exact chk7_45
  · exact chk7_46
  · exact chk7_47
  · exact chk7_48
  · exact chk7_49
  · exact chk7_50
  · exact chk7_51
  · exact chk7_52
  · exact chk7_53
  · exact chk7_54
  · exact chk7_55
  · exact chk7_56
  · exact chk7_57
  · exact chk7_58
  · exact chk7_59
  · exact chk7_60
  · exact chk7_61
  · exact chk7_62
  · exact chk7_63

end ThinCoupled.Proto6
