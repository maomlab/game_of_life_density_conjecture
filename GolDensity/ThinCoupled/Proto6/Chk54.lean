import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB54_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 0, r2, r3, r4, r5]) - hH (keyL [54, 0, r2, r3, r4, r5]) +
      hV (keyT [54, 0, r2, r3, r4, r5]) - hV (keyB [54, 0, r2, r3, r4, r5]) + FzF zq [54, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_0 :
    ∀ r2, r2 < 64 → allowed (code3 54 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 0, r2, r3, r4, r5]) - hH (keyL [54, 0, r2, r3, r4, r5]) +
      hV (keyT [54, 0, r2, r3, r4, r5]) - hV (keyB [54, 0, r2, r3, r4, r5]) + FzF zq [54, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_0 = true := by decide +kernel
  simp only [chkB54_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 1, r2, r3, r4, r5]) - hH (keyL [54, 1, r2, r3, r4, r5]) +
      hV (keyT [54, 1, r2, r3, r4, r5]) - hV (keyB [54, 1, r2, r3, r4, r5]) + FzF zq [54, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_1 :
    ∀ r2, r2 < 64 → allowed (code3 54 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 1, r2, r3, r4, r5]) - hH (keyL [54, 1, r2, r3, r4, r5]) +
      hV (keyT [54, 1, r2, r3, r4, r5]) - hV (keyB [54, 1, r2, r3, r4, r5]) + FzF zq [54, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_1 = true := by decide +kernel
  simp only [chkB54_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 2, r2, r3, r4, r5]) - hH (keyL [54, 2, r2, r3, r4, r5]) +
      hV (keyT [54, 2, r2, r3, r4, r5]) - hV (keyB [54, 2, r2, r3, r4, r5]) + FzF zq [54, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_2 :
    ∀ r2, r2 < 64 → allowed (code3 54 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 2, r2, r3, r4, r5]) - hH (keyL [54, 2, r2, r3, r4, r5]) +
      hV (keyT [54, 2, r2, r3, r4, r5]) - hV (keyB [54, 2, r2, r3, r4, r5]) + FzF zq [54, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_2 = true := by decide +kernel
  simp only [chkB54_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 3, r2, r3, r4, r5]) - hH (keyL [54, 3, r2, r3, r4, r5]) +
      hV (keyT [54, 3, r2, r3, r4, r5]) - hV (keyB [54, 3, r2, r3, r4, r5]) + FzF zq [54, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_3 :
    ∀ r2, r2 < 64 → allowed (code3 54 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 3, r2, r3, r4, r5]) - hH (keyL [54, 3, r2, r3, r4, r5]) +
      hV (keyT [54, 3, r2, r3, r4, r5]) - hV (keyB [54, 3, r2, r3, r4, r5]) + FzF zq [54, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_3 = true := by decide +kernel
  simp only [chkB54_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 4, r2, r3, r4, r5]) - hH (keyL [54, 4, r2, r3, r4, r5]) +
      hV (keyT [54, 4, r2, r3, r4, r5]) - hV (keyB [54, 4, r2, r3, r4, r5]) + FzF zq [54, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_4 :
    ∀ r2, r2 < 64 → allowed (code3 54 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 4, r2, r3, r4, r5]) - hH (keyL [54, 4, r2, r3, r4, r5]) +
      hV (keyT [54, 4, r2, r3, r4, r5]) - hV (keyB [54, 4, r2, r3, r4, r5]) + FzF zq [54, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_4 = true := by decide +kernel
  simp only [chkB54_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 5, r2, r3, r4, r5]) - hH (keyL [54, 5, r2, r3, r4, r5]) +
      hV (keyT [54, 5, r2, r3, r4, r5]) - hV (keyB [54, 5, r2, r3, r4, r5]) + FzF zq [54, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_5 :
    ∀ r2, r2 < 64 → allowed (code3 54 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 5, r2, r3, r4, r5]) - hH (keyL [54, 5, r2, r3, r4, r5]) +
      hV (keyT [54, 5, r2, r3, r4, r5]) - hV (keyB [54, 5, r2, r3, r4, r5]) + FzF zq [54, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_5 = true := by decide +kernel
  simp only [chkB54_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 6, r2, r3, r4, r5]) - hH (keyL [54, 6, r2, r3, r4, r5]) +
      hV (keyT [54, 6, r2, r3, r4, r5]) - hV (keyB [54, 6, r2, r3, r4, r5]) + FzF zq [54, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_6 :
    ∀ r2, r2 < 64 → allowed (code3 54 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 6, r2, r3, r4, r5]) - hH (keyL [54, 6, r2, r3, r4, r5]) +
      hV (keyT [54, 6, r2, r3, r4, r5]) - hV (keyB [54, 6, r2, r3, r4, r5]) + FzF zq [54, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_6 = true := by decide +kernel
  simp only [chkB54_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 7, r2, r3, r4, r5]) - hH (keyL [54, 7, r2, r3, r4, r5]) +
      hV (keyT [54, 7, r2, r3, r4, r5]) - hV (keyB [54, 7, r2, r3, r4, r5]) + FzF zq [54, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_7 :
    ∀ r2, r2 < 64 → allowed (code3 54 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 7, r2, r3, r4, r5]) - hH (keyL [54, 7, r2, r3, r4, r5]) +
      hV (keyT [54, 7, r2, r3, r4, r5]) - hV (keyB [54, 7, r2, r3, r4, r5]) + FzF zq [54, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_7 = true := by decide +kernel
  simp only [chkB54_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 8, r2, r3, r4, r5]) - hH (keyL [54, 8, r2, r3, r4, r5]) +
      hV (keyT [54, 8, r2, r3, r4, r5]) - hV (keyB [54, 8, r2, r3, r4, r5]) + FzF zq [54, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_8 :
    ∀ r2, r2 < 64 → allowed (code3 54 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 8, r2, r3, r4, r5]) - hH (keyL [54, 8, r2, r3, r4, r5]) +
      hV (keyT [54, 8, r2, r3, r4, r5]) - hV (keyB [54, 8, r2, r3, r4, r5]) + FzF zq [54, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_8 = true := by decide +kernel
  simp only [chkB54_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 9, r2, r3, r4, r5]) - hH (keyL [54, 9, r2, r3, r4, r5]) +
      hV (keyT [54, 9, r2, r3, r4, r5]) - hV (keyB [54, 9, r2, r3, r4, r5]) + FzF zq [54, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_9 :
    ∀ r2, r2 < 64 → allowed (code3 54 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 9, r2, r3, r4, r5]) - hH (keyL [54, 9, r2, r3, r4, r5]) +
      hV (keyT [54, 9, r2, r3, r4, r5]) - hV (keyB [54, 9, r2, r3, r4, r5]) + FzF zq [54, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_9 = true := by decide +kernel
  simp only [chkB54_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 10, r2, r3, r4, r5]) - hH (keyL [54, 10, r2, r3, r4, r5]) +
      hV (keyT [54, 10, r2, r3, r4, r5]) - hV (keyB [54, 10, r2, r3, r4, r5]) + FzF zq [54, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_10 :
    ∀ r2, r2 < 64 → allowed (code3 54 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 10, r2, r3, r4, r5]) - hH (keyL [54, 10, r2, r3, r4, r5]) +
      hV (keyT [54, 10, r2, r3, r4, r5]) - hV (keyB [54, 10, r2, r3, r4, r5]) + FzF zq [54, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_10 = true := by decide +kernel
  simp only [chkB54_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 11, r2, r3, r4, r5]) - hH (keyL [54, 11, r2, r3, r4, r5]) +
      hV (keyT [54, 11, r2, r3, r4, r5]) - hV (keyB [54, 11, r2, r3, r4, r5]) + FzF zq [54, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_11 :
    ∀ r2, r2 < 64 → allowed (code3 54 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 11, r2, r3, r4, r5]) - hH (keyL [54, 11, r2, r3, r4, r5]) +
      hV (keyT [54, 11, r2, r3, r4, r5]) - hV (keyB [54, 11, r2, r3, r4, r5]) + FzF zq [54, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_11 = true := by decide +kernel
  simp only [chkB54_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 12, r2, r3, r4, r5]) - hH (keyL [54, 12, r2, r3, r4, r5]) +
      hV (keyT [54, 12, r2, r3, r4, r5]) - hV (keyB [54, 12, r2, r3, r4, r5]) + FzF zq [54, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_12 :
    ∀ r2, r2 < 64 → allowed (code3 54 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 12, r2, r3, r4, r5]) - hH (keyL [54, 12, r2, r3, r4, r5]) +
      hV (keyT [54, 12, r2, r3, r4, r5]) - hV (keyB [54, 12, r2, r3, r4, r5]) + FzF zq [54, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_12 = true := by decide +kernel
  simp only [chkB54_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 13, r2, r3, r4, r5]) - hH (keyL [54, 13, r2, r3, r4, r5]) +
      hV (keyT [54, 13, r2, r3, r4, r5]) - hV (keyB [54, 13, r2, r3, r4, r5]) + FzF zq [54, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_13 :
    ∀ r2, r2 < 64 → allowed (code3 54 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 13, r2, r3, r4, r5]) - hH (keyL [54, 13, r2, r3, r4, r5]) +
      hV (keyT [54, 13, r2, r3, r4, r5]) - hV (keyB [54, 13, r2, r3, r4, r5]) + FzF zq [54, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_13 = true := by decide +kernel
  simp only [chkB54_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 14, r2, r3, r4, r5]) - hH (keyL [54, 14, r2, r3, r4, r5]) +
      hV (keyT [54, 14, r2, r3, r4, r5]) - hV (keyB [54, 14, r2, r3, r4, r5]) + FzF zq [54, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_14 :
    ∀ r2, r2 < 64 → allowed (code3 54 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 14, r2, r3, r4, r5]) - hH (keyL [54, 14, r2, r3, r4, r5]) +
      hV (keyT [54, 14, r2, r3, r4, r5]) - hV (keyB [54, 14, r2, r3, r4, r5]) + FzF zq [54, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_14 = true := by decide +kernel
  simp only [chkB54_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 15, r2, r3, r4, r5]) - hH (keyL [54, 15, r2, r3, r4, r5]) +
      hV (keyT [54, 15, r2, r3, r4, r5]) - hV (keyB [54, 15, r2, r3, r4, r5]) + FzF zq [54, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_15 :
    ∀ r2, r2 < 64 → allowed (code3 54 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 15, r2, r3, r4, r5]) - hH (keyL [54, 15, r2, r3, r4, r5]) +
      hV (keyT [54, 15, r2, r3, r4, r5]) - hV (keyB [54, 15, r2, r3, r4, r5]) + FzF zq [54, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_15 = true := by decide +kernel
  simp only [chkB54_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 16, r2, r3, r4, r5]) - hH (keyL [54, 16, r2, r3, r4, r5]) +
      hV (keyT [54, 16, r2, r3, r4, r5]) - hV (keyB [54, 16, r2, r3, r4, r5]) + FzF zq [54, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_16 :
    ∀ r2, r2 < 64 → allowed (code3 54 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 16, r2, r3, r4, r5]) - hH (keyL [54, 16, r2, r3, r4, r5]) +
      hV (keyT [54, 16, r2, r3, r4, r5]) - hV (keyB [54, 16, r2, r3, r4, r5]) + FzF zq [54, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_16 = true := by decide +kernel
  simp only [chkB54_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 17, r2, r3, r4, r5]) - hH (keyL [54, 17, r2, r3, r4, r5]) +
      hV (keyT [54, 17, r2, r3, r4, r5]) - hV (keyB [54, 17, r2, r3, r4, r5]) + FzF zq [54, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_17 :
    ∀ r2, r2 < 64 → allowed (code3 54 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 17, r2, r3, r4, r5]) - hH (keyL [54, 17, r2, r3, r4, r5]) +
      hV (keyT [54, 17, r2, r3, r4, r5]) - hV (keyB [54, 17, r2, r3, r4, r5]) + FzF zq [54, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_17 = true := by decide +kernel
  simp only [chkB54_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 18, r2, r3, r4, r5]) - hH (keyL [54, 18, r2, r3, r4, r5]) +
      hV (keyT [54, 18, r2, r3, r4, r5]) - hV (keyB [54, 18, r2, r3, r4, r5]) + FzF zq [54, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_18 :
    ∀ r2, r2 < 64 → allowed (code3 54 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 18, r2, r3, r4, r5]) - hH (keyL [54, 18, r2, r3, r4, r5]) +
      hV (keyT [54, 18, r2, r3, r4, r5]) - hV (keyB [54, 18, r2, r3, r4, r5]) + FzF zq [54, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_18 = true := by decide +kernel
  simp only [chkB54_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 19, r2, r3, r4, r5]) - hH (keyL [54, 19, r2, r3, r4, r5]) +
      hV (keyT [54, 19, r2, r3, r4, r5]) - hV (keyB [54, 19, r2, r3, r4, r5]) + FzF zq [54, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_19 :
    ∀ r2, r2 < 64 → allowed (code3 54 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 19, r2, r3, r4, r5]) - hH (keyL [54, 19, r2, r3, r4, r5]) +
      hV (keyT [54, 19, r2, r3, r4, r5]) - hV (keyB [54, 19, r2, r3, r4, r5]) + FzF zq [54, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_19 = true := by decide +kernel
  simp only [chkB54_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 20, r2, r3, r4, r5]) - hH (keyL [54, 20, r2, r3, r4, r5]) +
      hV (keyT [54, 20, r2, r3, r4, r5]) - hV (keyB [54, 20, r2, r3, r4, r5]) + FzF zq [54, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_20 :
    ∀ r2, r2 < 64 → allowed (code3 54 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 20, r2, r3, r4, r5]) - hH (keyL [54, 20, r2, r3, r4, r5]) +
      hV (keyT [54, 20, r2, r3, r4, r5]) - hV (keyB [54, 20, r2, r3, r4, r5]) + FzF zq [54, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_20 = true := by decide +kernel
  simp only [chkB54_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 21, r2, r3, r4, r5]) - hH (keyL [54, 21, r2, r3, r4, r5]) +
      hV (keyT [54, 21, r2, r3, r4, r5]) - hV (keyB [54, 21, r2, r3, r4, r5]) + FzF zq [54, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_21 :
    ∀ r2, r2 < 64 → allowed (code3 54 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 21, r2, r3, r4, r5]) - hH (keyL [54, 21, r2, r3, r4, r5]) +
      hV (keyT [54, 21, r2, r3, r4, r5]) - hV (keyB [54, 21, r2, r3, r4, r5]) + FzF zq [54, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_21 = true := by decide +kernel
  simp only [chkB54_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 22, r2, r3, r4, r5]) - hH (keyL [54, 22, r2, r3, r4, r5]) +
      hV (keyT [54, 22, r2, r3, r4, r5]) - hV (keyB [54, 22, r2, r3, r4, r5]) + FzF zq [54, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_22 :
    ∀ r2, r2 < 64 → allowed (code3 54 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 22, r2, r3, r4, r5]) - hH (keyL [54, 22, r2, r3, r4, r5]) +
      hV (keyT [54, 22, r2, r3, r4, r5]) - hV (keyB [54, 22, r2, r3, r4, r5]) + FzF zq [54, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_22 = true := by decide +kernel
  simp only [chkB54_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 23, r2, r3, r4, r5]) - hH (keyL [54, 23, r2, r3, r4, r5]) +
      hV (keyT [54, 23, r2, r3, r4, r5]) - hV (keyB [54, 23, r2, r3, r4, r5]) + FzF zq [54, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_23 :
    ∀ r2, r2 < 64 → allowed (code3 54 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 23, r2, r3, r4, r5]) - hH (keyL [54, 23, r2, r3, r4, r5]) +
      hV (keyT [54, 23, r2, r3, r4, r5]) - hV (keyB [54, 23, r2, r3, r4, r5]) + FzF zq [54, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_23 = true := by decide +kernel
  simp only [chkB54_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 24, r2, r3, r4, r5]) - hH (keyL [54, 24, r2, r3, r4, r5]) +
      hV (keyT [54, 24, r2, r3, r4, r5]) - hV (keyB [54, 24, r2, r3, r4, r5]) + FzF zq [54, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_24 :
    ∀ r2, r2 < 64 → allowed (code3 54 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 24, r2, r3, r4, r5]) - hH (keyL [54, 24, r2, r3, r4, r5]) +
      hV (keyT [54, 24, r2, r3, r4, r5]) - hV (keyB [54, 24, r2, r3, r4, r5]) + FzF zq [54, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_24 = true := by decide +kernel
  simp only [chkB54_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 25, r2, r3, r4, r5]) - hH (keyL [54, 25, r2, r3, r4, r5]) +
      hV (keyT [54, 25, r2, r3, r4, r5]) - hV (keyB [54, 25, r2, r3, r4, r5]) + FzF zq [54, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_25 :
    ∀ r2, r2 < 64 → allowed (code3 54 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 25, r2, r3, r4, r5]) - hH (keyL [54, 25, r2, r3, r4, r5]) +
      hV (keyT [54, 25, r2, r3, r4, r5]) - hV (keyB [54, 25, r2, r3, r4, r5]) + FzF zq [54, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_25 = true := by decide +kernel
  simp only [chkB54_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 26, r2, r3, r4, r5]) - hH (keyL [54, 26, r2, r3, r4, r5]) +
      hV (keyT [54, 26, r2, r3, r4, r5]) - hV (keyB [54, 26, r2, r3, r4, r5]) + FzF zq [54, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_26 :
    ∀ r2, r2 < 64 → allowed (code3 54 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 26, r2, r3, r4, r5]) - hH (keyL [54, 26, r2, r3, r4, r5]) +
      hV (keyT [54, 26, r2, r3, r4, r5]) - hV (keyB [54, 26, r2, r3, r4, r5]) + FzF zq [54, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_26 = true := by decide +kernel
  simp only [chkB54_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 27, r2, r3, r4, r5]) - hH (keyL [54, 27, r2, r3, r4, r5]) +
      hV (keyT [54, 27, r2, r3, r4, r5]) - hV (keyB [54, 27, r2, r3, r4, r5]) + FzF zq [54, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_27 :
    ∀ r2, r2 < 64 → allowed (code3 54 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 27, r2, r3, r4, r5]) - hH (keyL [54, 27, r2, r3, r4, r5]) +
      hV (keyT [54, 27, r2, r3, r4, r5]) - hV (keyB [54, 27, r2, r3, r4, r5]) + FzF zq [54, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_27 = true := by decide +kernel
  simp only [chkB54_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 28, r2, r3, r4, r5]) - hH (keyL [54, 28, r2, r3, r4, r5]) +
      hV (keyT [54, 28, r2, r3, r4, r5]) - hV (keyB [54, 28, r2, r3, r4, r5]) + FzF zq [54, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_28 :
    ∀ r2, r2 < 64 → allowed (code3 54 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 28, r2, r3, r4, r5]) - hH (keyL [54, 28, r2, r3, r4, r5]) +
      hV (keyT [54, 28, r2, r3, r4, r5]) - hV (keyB [54, 28, r2, r3, r4, r5]) + FzF zq [54, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_28 = true := by decide +kernel
  simp only [chkB54_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 29, r2, r3, r4, r5]) - hH (keyL [54, 29, r2, r3, r4, r5]) +
      hV (keyT [54, 29, r2, r3, r4, r5]) - hV (keyB [54, 29, r2, r3, r4, r5]) + FzF zq [54, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_29 :
    ∀ r2, r2 < 64 → allowed (code3 54 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 29, r2, r3, r4, r5]) - hH (keyL [54, 29, r2, r3, r4, r5]) +
      hV (keyT [54, 29, r2, r3, r4, r5]) - hV (keyB [54, 29, r2, r3, r4, r5]) + FzF zq [54, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_29 = true := by decide +kernel
  simp only [chkB54_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 30, r2, r3, r4, r5]) - hH (keyL [54, 30, r2, r3, r4, r5]) +
      hV (keyT [54, 30, r2, r3, r4, r5]) - hV (keyB [54, 30, r2, r3, r4, r5]) + FzF zq [54, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_30 :
    ∀ r2, r2 < 64 → allowed (code3 54 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 30, r2, r3, r4, r5]) - hH (keyL [54, 30, r2, r3, r4, r5]) +
      hV (keyT [54, 30, r2, r3, r4, r5]) - hV (keyB [54, 30, r2, r3, r4, r5]) + FzF zq [54, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_30 = true := by decide +kernel
  simp only [chkB54_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 31, r2, r3, r4, r5]) - hH (keyL [54, 31, r2, r3, r4, r5]) +
      hV (keyT [54, 31, r2, r3, r4, r5]) - hV (keyB [54, 31, r2, r3, r4, r5]) + FzF zq [54, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_31 :
    ∀ r2, r2 < 64 → allowed (code3 54 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 31, r2, r3, r4, r5]) - hH (keyL [54, 31, r2, r3, r4, r5]) +
      hV (keyT [54, 31, r2, r3, r4, r5]) - hV (keyB [54, 31, r2, r3, r4, r5]) + FzF zq [54, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_31 = true := by decide +kernel
  simp only [chkB54_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 32, r2, r3, r4, r5]) - hH (keyL [54, 32, r2, r3, r4, r5]) +
      hV (keyT [54, 32, r2, r3, r4, r5]) - hV (keyB [54, 32, r2, r3, r4, r5]) + FzF zq [54, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_32 :
    ∀ r2, r2 < 64 → allowed (code3 54 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 32, r2, r3, r4, r5]) - hH (keyL [54, 32, r2, r3, r4, r5]) +
      hV (keyT [54, 32, r2, r3, r4, r5]) - hV (keyB [54, 32, r2, r3, r4, r5]) + FzF zq [54, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_32 = true := by decide +kernel
  simp only [chkB54_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 33, r2, r3, r4, r5]) - hH (keyL [54, 33, r2, r3, r4, r5]) +
      hV (keyT [54, 33, r2, r3, r4, r5]) - hV (keyB [54, 33, r2, r3, r4, r5]) + FzF zq [54, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_33 :
    ∀ r2, r2 < 64 → allowed (code3 54 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 33, r2, r3, r4, r5]) - hH (keyL [54, 33, r2, r3, r4, r5]) +
      hV (keyT [54, 33, r2, r3, r4, r5]) - hV (keyB [54, 33, r2, r3, r4, r5]) + FzF zq [54, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_33 = true := by decide +kernel
  simp only [chkB54_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 34, r2, r3, r4, r5]) - hH (keyL [54, 34, r2, r3, r4, r5]) +
      hV (keyT [54, 34, r2, r3, r4, r5]) - hV (keyB [54, 34, r2, r3, r4, r5]) + FzF zq [54, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_34 :
    ∀ r2, r2 < 64 → allowed (code3 54 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 34, r2, r3, r4, r5]) - hH (keyL [54, 34, r2, r3, r4, r5]) +
      hV (keyT [54, 34, r2, r3, r4, r5]) - hV (keyB [54, 34, r2, r3, r4, r5]) + FzF zq [54, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_34 = true := by decide +kernel
  simp only [chkB54_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 35, r2, r3, r4, r5]) - hH (keyL [54, 35, r2, r3, r4, r5]) +
      hV (keyT [54, 35, r2, r3, r4, r5]) - hV (keyB [54, 35, r2, r3, r4, r5]) + FzF zq [54, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_35 :
    ∀ r2, r2 < 64 → allowed (code3 54 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 35, r2, r3, r4, r5]) - hH (keyL [54, 35, r2, r3, r4, r5]) +
      hV (keyT [54, 35, r2, r3, r4, r5]) - hV (keyB [54, 35, r2, r3, r4, r5]) + FzF zq [54, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_35 = true := by decide +kernel
  simp only [chkB54_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 36, r2, r3, r4, r5]) - hH (keyL [54, 36, r2, r3, r4, r5]) +
      hV (keyT [54, 36, r2, r3, r4, r5]) - hV (keyB [54, 36, r2, r3, r4, r5]) + FzF zq [54, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_36 :
    ∀ r2, r2 < 64 → allowed (code3 54 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 36, r2, r3, r4, r5]) - hH (keyL [54, 36, r2, r3, r4, r5]) +
      hV (keyT [54, 36, r2, r3, r4, r5]) - hV (keyB [54, 36, r2, r3, r4, r5]) + FzF zq [54, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_36 = true := by decide +kernel
  simp only [chkB54_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 37, r2, r3, r4, r5]) - hH (keyL [54, 37, r2, r3, r4, r5]) +
      hV (keyT [54, 37, r2, r3, r4, r5]) - hV (keyB [54, 37, r2, r3, r4, r5]) + FzF zq [54, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_37 :
    ∀ r2, r2 < 64 → allowed (code3 54 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 37, r2, r3, r4, r5]) - hH (keyL [54, 37, r2, r3, r4, r5]) +
      hV (keyT [54, 37, r2, r3, r4, r5]) - hV (keyB [54, 37, r2, r3, r4, r5]) + FzF zq [54, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_37 = true := by decide +kernel
  simp only [chkB54_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 38, r2, r3, r4, r5]) - hH (keyL [54, 38, r2, r3, r4, r5]) +
      hV (keyT [54, 38, r2, r3, r4, r5]) - hV (keyB [54, 38, r2, r3, r4, r5]) + FzF zq [54, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_38 :
    ∀ r2, r2 < 64 → allowed (code3 54 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 38, r2, r3, r4, r5]) - hH (keyL [54, 38, r2, r3, r4, r5]) +
      hV (keyT [54, 38, r2, r3, r4, r5]) - hV (keyB [54, 38, r2, r3, r4, r5]) + FzF zq [54, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_38 = true := by decide +kernel
  simp only [chkB54_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 39, r2, r3, r4, r5]) - hH (keyL [54, 39, r2, r3, r4, r5]) +
      hV (keyT [54, 39, r2, r3, r4, r5]) - hV (keyB [54, 39, r2, r3, r4, r5]) + FzF zq [54, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_39 :
    ∀ r2, r2 < 64 → allowed (code3 54 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 39, r2, r3, r4, r5]) - hH (keyL [54, 39, r2, r3, r4, r5]) +
      hV (keyT [54, 39, r2, r3, r4, r5]) - hV (keyB [54, 39, r2, r3, r4, r5]) + FzF zq [54, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_39 = true := by decide +kernel
  simp only [chkB54_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 40, r2, r3, r4, r5]) - hH (keyL [54, 40, r2, r3, r4, r5]) +
      hV (keyT [54, 40, r2, r3, r4, r5]) - hV (keyB [54, 40, r2, r3, r4, r5]) + FzF zq [54, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_40 :
    ∀ r2, r2 < 64 → allowed (code3 54 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 40, r2, r3, r4, r5]) - hH (keyL [54, 40, r2, r3, r4, r5]) +
      hV (keyT [54, 40, r2, r3, r4, r5]) - hV (keyB [54, 40, r2, r3, r4, r5]) + FzF zq [54, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_40 = true := by decide +kernel
  simp only [chkB54_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 41, r2, r3, r4, r5]) - hH (keyL [54, 41, r2, r3, r4, r5]) +
      hV (keyT [54, 41, r2, r3, r4, r5]) - hV (keyB [54, 41, r2, r3, r4, r5]) + FzF zq [54, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_41 :
    ∀ r2, r2 < 64 → allowed (code3 54 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 41, r2, r3, r4, r5]) - hH (keyL [54, 41, r2, r3, r4, r5]) +
      hV (keyT [54, 41, r2, r3, r4, r5]) - hV (keyB [54, 41, r2, r3, r4, r5]) + FzF zq [54, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_41 = true := by decide +kernel
  simp only [chkB54_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 42, r2, r3, r4, r5]) - hH (keyL [54, 42, r2, r3, r4, r5]) +
      hV (keyT [54, 42, r2, r3, r4, r5]) - hV (keyB [54, 42, r2, r3, r4, r5]) + FzF zq [54, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_42 :
    ∀ r2, r2 < 64 → allowed (code3 54 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 42, r2, r3, r4, r5]) - hH (keyL [54, 42, r2, r3, r4, r5]) +
      hV (keyT [54, 42, r2, r3, r4, r5]) - hV (keyB [54, 42, r2, r3, r4, r5]) + FzF zq [54, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_42 = true := by decide +kernel
  simp only [chkB54_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 43, r2, r3, r4, r5]) - hH (keyL [54, 43, r2, r3, r4, r5]) +
      hV (keyT [54, 43, r2, r3, r4, r5]) - hV (keyB [54, 43, r2, r3, r4, r5]) + FzF zq [54, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_43 :
    ∀ r2, r2 < 64 → allowed (code3 54 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 43, r2, r3, r4, r5]) - hH (keyL [54, 43, r2, r3, r4, r5]) +
      hV (keyT [54, 43, r2, r3, r4, r5]) - hV (keyB [54, 43, r2, r3, r4, r5]) + FzF zq [54, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_43 = true := by decide +kernel
  simp only [chkB54_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 44, r2, r3, r4, r5]) - hH (keyL [54, 44, r2, r3, r4, r5]) +
      hV (keyT [54, 44, r2, r3, r4, r5]) - hV (keyB [54, 44, r2, r3, r4, r5]) + FzF zq [54, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_44 :
    ∀ r2, r2 < 64 → allowed (code3 54 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 44, r2, r3, r4, r5]) - hH (keyL [54, 44, r2, r3, r4, r5]) +
      hV (keyT [54, 44, r2, r3, r4, r5]) - hV (keyB [54, 44, r2, r3, r4, r5]) + FzF zq [54, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_44 = true := by decide +kernel
  simp only [chkB54_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 45, r2, r3, r4, r5]) - hH (keyL [54, 45, r2, r3, r4, r5]) +
      hV (keyT [54, 45, r2, r3, r4, r5]) - hV (keyB [54, 45, r2, r3, r4, r5]) + FzF zq [54, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_45 :
    ∀ r2, r2 < 64 → allowed (code3 54 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 45, r2, r3, r4, r5]) - hH (keyL [54, 45, r2, r3, r4, r5]) +
      hV (keyT [54, 45, r2, r3, r4, r5]) - hV (keyB [54, 45, r2, r3, r4, r5]) + FzF zq [54, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_45 = true := by decide +kernel
  simp only [chkB54_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 46, r2, r3, r4, r5]) - hH (keyL [54, 46, r2, r3, r4, r5]) +
      hV (keyT [54, 46, r2, r3, r4, r5]) - hV (keyB [54, 46, r2, r3, r4, r5]) + FzF zq [54, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_46 :
    ∀ r2, r2 < 64 → allowed (code3 54 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 46, r2, r3, r4, r5]) - hH (keyL [54, 46, r2, r3, r4, r5]) +
      hV (keyT [54, 46, r2, r3, r4, r5]) - hV (keyB [54, 46, r2, r3, r4, r5]) + FzF zq [54, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_46 = true := by decide +kernel
  simp only [chkB54_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 47, r2, r3, r4, r5]) - hH (keyL [54, 47, r2, r3, r4, r5]) +
      hV (keyT [54, 47, r2, r3, r4, r5]) - hV (keyB [54, 47, r2, r3, r4, r5]) + FzF zq [54, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_47 :
    ∀ r2, r2 < 64 → allowed (code3 54 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 47, r2, r3, r4, r5]) - hH (keyL [54, 47, r2, r3, r4, r5]) +
      hV (keyT [54, 47, r2, r3, r4, r5]) - hV (keyB [54, 47, r2, r3, r4, r5]) + FzF zq [54, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_47 = true := by decide +kernel
  simp only [chkB54_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 48, r2, r3, r4, r5]) - hH (keyL [54, 48, r2, r3, r4, r5]) +
      hV (keyT [54, 48, r2, r3, r4, r5]) - hV (keyB [54, 48, r2, r3, r4, r5]) + FzF zq [54, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_48 :
    ∀ r2, r2 < 64 → allowed (code3 54 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 48, r2, r3, r4, r5]) - hH (keyL [54, 48, r2, r3, r4, r5]) +
      hV (keyT [54, 48, r2, r3, r4, r5]) - hV (keyB [54, 48, r2, r3, r4, r5]) + FzF zq [54, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_48 = true := by decide +kernel
  simp only [chkB54_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 49, r2, r3, r4, r5]) - hH (keyL [54, 49, r2, r3, r4, r5]) +
      hV (keyT [54, 49, r2, r3, r4, r5]) - hV (keyB [54, 49, r2, r3, r4, r5]) + FzF zq [54, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_49 :
    ∀ r2, r2 < 64 → allowed (code3 54 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 49, r2, r3, r4, r5]) - hH (keyL [54, 49, r2, r3, r4, r5]) +
      hV (keyT [54, 49, r2, r3, r4, r5]) - hV (keyB [54, 49, r2, r3, r4, r5]) + FzF zq [54, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_49 = true := by decide +kernel
  simp only [chkB54_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 50, r2, r3, r4, r5]) - hH (keyL [54, 50, r2, r3, r4, r5]) +
      hV (keyT [54, 50, r2, r3, r4, r5]) - hV (keyB [54, 50, r2, r3, r4, r5]) + FzF zq [54, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_50 :
    ∀ r2, r2 < 64 → allowed (code3 54 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 50, r2, r3, r4, r5]) - hH (keyL [54, 50, r2, r3, r4, r5]) +
      hV (keyT [54, 50, r2, r3, r4, r5]) - hV (keyB [54, 50, r2, r3, r4, r5]) + FzF zq [54, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_50 = true := by decide +kernel
  simp only [chkB54_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 51, r2, r3, r4, r5]) - hH (keyL [54, 51, r2, r3, r4, r5]) +
      hV (keyT [54, 51, r2, r3, r4, r5]) - hV (keyB [54, 51, r2, r3, r4, r5]) + FzF zq [54, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_51 :
    ∀ r2, r2 < 64 → allowed (code3 54 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 51, r2, r3, r4, r5]) - hH (keyL [54, 51, r2, r3, r4, r5]) +
      hV (keyT [54, 51, r2, r3, r4, r5]) - hV (keyB [54, 51, r2, r3, r4, r5]) + FzF zq [54, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_51 = true := by decide +kernel
  simp only [chkB54_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 52, r2, r3, r4, r5]) - hH (keyL [54, 52, r2, r3, r4, r5]) +
      hV (keyT [54, 52, r2, r3, r4, r5]) - hV (keyB [54, 52, r2, r3, r4, r5]) + FzF zq [54, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_52 :
    ∀ r2, r2 < 64 → allowed (code3 54 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 52, r2, r3, r4, r5]) - hH (keyL [54, 52, r2, r3, r4, r5]) +
      hV (keyT [54, 52, r2, r3, r4, r5]) - hV (keyB [54, 52, r2, r3, r4, r5]) + FzF zq [54, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_52 = true := by decide +kernel
  simp only [chkB54_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 53, r2, r3, r4, r5]) - hH (keyL [54, 53, r2, r3, r4, r5]) +
      hV (keyT [54, 53, r2, r3, r4, r5]) - hV (keyB [54, 53, r2, r3, r4, r5]) + FzF zq [54, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_53 :
    ∀ r2, r2 < 64 → allowed (code3 54 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 53, r2, r3, r4, r5]) - hH (keyL [54, 53, r2, r3, r4, r5]) +
      hV (keyT [54, 53, r2, r3, r4, r5]) - hV (keyB [54, 53, r2, r3, r4, r5]) + FzF zq [54, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_53 = true := by decide +kernel
  simp only [chkB54_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 54, r2, r3, r4, r5]) - hH (keyL [54, 54, r2, r3, r4, r5]) +
      hV (keyT [54, 54, r2, r3, r4, r5]) - hV (keyB [54, 54, r2, r3, r4, r5]) + FzF zq [54, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_54 :
    ∀ r2, r2 < 64 → allowed (code3 54 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 54, r2, r3, r4, r5]) - hH (keyL [54, 54, r2, r3, r4, r5]) +
      hV (keyT [54, 54, r2, r3, r4, r5]) - hV (keyB [54, 54, r2, r3, r4, r5]) + FzF zq [54, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_54 = true := by decide +kernel
  simp only [chkB54_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 55, r2, r3, r4, r5]) - hH (keyL [54, 55, r2, r3, r4, r5]) +
      hV (keyT [54, 55, r2, r3, r4, r5]) - hV (keyB [54, 55, r2, r3, r4, r5]) + FzF zq [54, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_55 :
    ∀ r2, r2 < 64 → allowed (code3 54 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 55, r2, r3, r4, r5]) - hH (keyL [54, 55, r2, r3, r4, r5]) +
      hV (keyT [54, 55, r2, r3, r4, r5]) - hV (keyB [54, 55, r2, r3, r4, r5]) + FzF zq [54, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_55 = true := by decide +kernel
  simp only [chkB54_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 56, r2, r3, r4, r5]) - hH (keyL [54, 56, r2, r3, r4, r5]) +
      hV (keyT [54, 56, r2, r3, r4, r5]) - hV (keyB [54, 56, r2, r3, r4, r5]) + FzF zq [54, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_56 :
    ∀ r2, r2 < 64 → allowed (code3 54 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 56, r2, r3, r4, r5]) - hH (keyL [54, 56, r2, r3, r4, r5]) +
      hV (keyT [54, 56, r2, r3, r4, r5]) - hV (keyB [54, 56, r2, r3, r4, r5]) + FzF zq [54, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_56 = true := by decide +kernel
  simp only [chkB54_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 57, r2, r3, r4, r5]) - hH (keyL [54, 57, r2, r3, r4, r5]) +
      hV (keyT [54, 57, r2, r3, r4, r5]) - hV (keyB [54, 57, r2, r3, r4, r5]) + FzF zq [54, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_57 :
    ∀ r2, r2 < 64 → allowed (code3 54 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 57, r2, r3, r4, r5]) - hH (keyL [54, 57, r2, r3, r4, r5]) +
      hV (keyT [54, 57, r2, r3, r4, r5]) - hV (keyB [54, 57, r2, r3, r4, r5]) + FzF zq [54, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_57 = true := by decide +kernel
  simp only [chkB54_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 58, r2, r3, r4, r5]) - hH (keyL [54, 58, r2, r3, r4, r5]) +
      hV (keyT [54, 58, r2, r3, r4, r5]) - hV (keyB [54, 58, r2, r3, r4, r5]) + FzF zq [54, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_58 :
    ∀ r2, r2 < 64 → allowed (code3 54 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 58, r2, r3, r4, r5]) - hH (keyL [54, 58, r2, r3, r4, r5]) +
      hV (keyT [54, 58, r2, r3, r4, r5]) - hV (keyB [54, 58, r2, r3, r4, r5]) + FzF zq [54, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_58 = true := by decide +kernel
  simp only [chkB54_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 59, r2, r3, r4, r5]) - hH (keyL [54, 59, r2, r3, r4, r5]) +
      hV (keyT [54, 59, r2, r3, r4, r5]) - hV (keyB [54, 59, r2, r3, r4, r5]) + FzF zq [54, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_59 :
    ∀ r2, r2 < 64 → allowed (code3 54 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 59, r2, r3, r4, r5]) - hH (keyL [54, 59, r2, r3, r4, r5]) +
      hV (keyT [54, 59, r2, r3, r4, r5]) - hV (keyB [54, 59, r2, r3, r4, r5]) + FzF zq [54, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_59 = true := by decide +kernel
  simp only [chkB54_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 60, r2, r3, r4, r5]) - hH (keyL [54, 60, r2, r3, r4, r5]) +
      hV (keyT [54, 60, r2, r3, r4, r5]) - hV (keyB [54, 60, r2, r3, r4, r5]) + FzF zq [54, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_60 :
    ∀ r2, r2 < 64 → allowed (code3 54 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 60, r2, r3, r4, r5]) - hH (keyL [54, 60, r2, r3, r4, r5]) +
      hV (keyT [54, 60, r2, r3, r4, r5]) - hV (keyB [54, 60, r2, r3, r4, r5]) + FzF zq [54, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_60 = true := by decide +kernel
  simp only [chkB54_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 61, r2, r3, r4, r5]) - hH (keyL [54, 61, r2, r3, r4, r5]) +
      hV (keyT [54, 61, r2, r3, r4, r5]) - hV (keyB [54, 61, r2, r3, r4, r5]) + FzF zq [54, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_61 :
    ∀ r2, r2 < 64 → allowed (code3 54 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 61, r2, r3, r4, r5]) - hH (keyL [54, 61, r2, r3, r4, r5]) +
      hV (keyT [54, 61, r2, r3, r4, r5]) - hV (keyB [54, 61, r2, r3, r4, r5]) + FzF zq [54, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_61 = true := by decide +kernel
  simp only [chkB54_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 62, r2, r3, r4, r5]) - hH (keyL [54, 62, r2, r3, r4, r5]) +
      hV (keyT [54, 62, r2, r3, r4, r5]) - hV (keyB [54, 62, r2, r3, r4, r5]) + FzF zq [54, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_62 :
    ∀ r2, r2 < 64 → allowed (code3 54 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 62, r2, r3, r4, r5]) - hH (keyL [54, 62, r2, r3, r4, r5]) +
      hV (keyT [54, 62, r2, r3, r4, r5]) - hV (keyB [54, 62, r2, r3, r4, r5]) + FzF zq [54, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_62 = true := by decide +kernel
  simp only [chkB54_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB54_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 54 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [54, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 63, r2, r3, r4, r5]) - hH (keyL [54, 63, r2, r3, r4, r5]) +
      hV (keyT [54, 63, r2, r3, r4, r5]) - hV (keyB [54, 63, r2, r3, r4, r5]) + FzF zq [54, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk54_63 :
    ∀ r2, r2 < 64 → allowed (code3 54 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, 63, r2, r3, r4, r5]) - hH (keyL [54, 63, r2, r3, r4, r5]) +
      hV (keyT [54, 63, r2, r3, r4, r5]) - hV (keyB [54, 63, r2, r3, r4, r5]) + FzF zq [54, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB54_63 = true := by decide +kernel
  simp only [chkB54_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 54 satisfies the certificate inequality. -/
theorem chk54 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 54 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [54, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [54, r1, r2, r3, r4, r5]) - hH (keyL [54, r1, r2, r3, r4, r5]) +
      hV (keyT [54, r1, r2, r3, r4, r5]) - hV (keyB [54, r1, r2, r3, r4, r5]) + FzF zq [54, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk54_0
  · exact chk54_1
  · exact chk54_2
  · exact chk54_3
  · exact chk54_4
  · exact chk54_5
  · exact chk54_6
  · exact chk54_7
  · exact chk54_8
  · exact chk54_9
  · exact chk54_10
  · exact chk54_11
  · exact chk54_12
  · exact chk54_13
  · exact chk54_14
  · exact chk54_15
  · exact chk54_16
  · exact chk54_17
  · exact chk54_18
  · exact chk54_19
  · exact chk54_20
  · exact chk54_21
  · exact chk54_22
  · exact chk54_23
  · exact chk54_24
  · exact chk54_25
  · exact chk54_26
  · exact chk54_27
  · exact chk54_28
  · exact chk54_29
  · exact chk54_30
  · exact chk54_31
  · exact chk54_32
  · exact chk54_33
  · exact chk54_34
  · exact chk54_35
  · exact chk54_36
  · exact chk54_37
  · exact chk54_38
  · exact chk54_39
  · exact chk54_40
  · exact chk54_41
  · exact chk54_42
  · exact chk54_43
  · exact chk54_44
  · exact chk54_45
  · exact chk54_46
  · exact chk54_47
  · exact chk54_48
  · exact chk54_49
  · exact chk54_50
  · exact chk54_51
  · exact chk54_52
  · exact chk54_53
  · exact chk54_54
  · exact chk54_55
  · exact chk54_56
  · exact chk54_57
  · exact chk54_58
  · exact chk54_59
  · exact chk54_60
  · exact chk54_61
  · exact chk54_62
  · exact chk54_63

end ThinCoupled.Proto6
