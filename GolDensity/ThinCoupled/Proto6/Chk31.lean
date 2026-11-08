import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB31_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 0, r2, r3, r4, r5]) - hH (keyL [31, 0, r2, r3, r4, r5]) +
      hV (keyT [31, 0, r2, r3, r4, r5]) - hV (keyB [31, 0, r2, r3, r4, r5]) + FzF zq [31, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_0 :
    ∀ r2, r2 < 64 → allowed (code3 31 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 0, r2, r3, r4, r5]) - hH (keyL [31, 0, r2, r3, r4, r5]) +
      hV (keyT [31, 0, r2, r3, r4, r5]) - hV (keyB [31, 0, r2, r3, r4, r5]) + FzF zq [31, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_0 = true := by decide +kernel
  simp only [chkB31_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 1, r2, r3, r4, r5]) - hH (keyL [31, 1, r2, r3, r4, r5]) +
      hV (keyT [31, 1, r2, r3, r4, r5]) - hV (keyB [31, 1, r2, r3, r4, r5]) + FzF zq [31, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_1 :
    ∀ r2, r2 < 64 → allowed (code3 31 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 1, r2, r3, r4, r5]) - hH (keyL [31, 1, r2, r3, r4, r5]) +
      hV (keyT [31, 1, r2, r3, r4, r5]) - hV (keyB [31, 1, r2, r3, r4, r5]) + FzF zq [31, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_1 = true := by decide +kernel
  simp only [chkB31_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 2, r2, r3, r4, r5]) - hH (keyL [31, 2, r2, r3, r4, r5]) +
      hV (keyT [31, 2, r2, r3, r4, r5]) - hV (keyB [31, 2, r2, r3, r4, r5]) + FzF zq [31, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_2 :
    ∀ r2, r2 < 64 → allowed (code3 31 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 2, r2, r3, r4, r5]) - hH (keyL [31, 2, r2, r3, r4, r5]) +
      hV (keyT [31, 2, r2, r3, r4, r5]) - hV (keyB [31, 2, r2, r3, r4, r5]) + FzF zq [31, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_2 = true := by decide +kernel
  simp only [chkB31_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 3, r2, r3, r4, r5]) - hH (keyL [31, 3, r2, r3, r4, r5]) +
      hV (keyT [31, 3, r2, r3, r4, r5]) - hV (keyB [31, 3, r2, r3, r4, r5]) + FzF zq [31, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_3 :
    ∀ r2, r2 < 64 → allowed (code3 31 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 3, r2, r3, r4, r5]) - hH (keyL [31, 3, r2, r3, r4, r5]) +
      hV (keyT [31, 3, r2, r3, r4, r5]) - hV (keyB [31, 3, r2, r3, r4, r5]) + FzF zq [31, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_3 = true := by decide +kernel
  simp only [chkB31_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 4, r2, r3, r4, r5]) - hH (keyL [31, 4, r2, r3, r4, r5]) +
      hV (keyT [31, 4, r2, r3, r4, r5]) - hV (keyB [31, 4, r2, r3, r4, r5]) + FzF zq [31, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_4 :
    ∀ r2, r2 < 64 → allowed (code3 31 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 4, r2, r3, r4, r5]) - hH (keyL [31, 4, r2, r3, r4, r5]) +
      hV (keyT [31, 4, r2, r3, r4, r5]) - hV (keyB [31, 4, r2, r3, r4, r5]) + FzF zq [31, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_4 = true := by decide +kernel
  simp only [chkB31_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 5, r2, r3, r4, r5]) - hH (keyL [31, 5, r2, r3, r4, r5]) +
      hV (keyT [31, 5, r2, r3, r4, r5]) - hV (keyB [31, 5, r2, r3, r4, r5]) + FzF zq [31, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_5 :
    ∀ r2, r2 < 64 → allowed (code3 31 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 5, r2, r3, r4, r5]) - hH (keyL [31, 5, r2, r3, r4, r5]) +
      hV (keyT [31, 5, r2, r3, r4, r5]) - hV (keyB [31, 5, r2, r3, r4, r5]) + FzF zq [31, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_5 = true := by decide +kernel
  simp only [chkB31_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 6, r2, r3, r4, r5]) - hH (keyL [31, 6, r2, r3, r4, r5]) +
      hV (keyT [31, 6, r2, r3, r4, r5]) - hV (keyB [31, 6, r2, r3, r4, r5]) + FzF zq [31, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_6 :
    ∀ r2, r2 < 64 → allowed (code3 31 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 6, r2, r3, r4, r5]) - hH (keyL [31, 6, r2, r3, r4, r5]) +
      hV (keyT [31, 6, r2, r3, r4, r5]) - hV (keyB [31, 6, r2, r3, r4, r5]) + FzF zq [31, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_6 = true := by decide +kernel
  simp only [chkB31_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 7, r2, r3, r4, r5]) - hH (keyL [31, 7, r2, r3, r4, r5]) +
      hV (keyT [31, 7, r2, r3, r4, r5]) - hV (keyB [31, 7, r2, r3, r4, r5]) + FzF zq [31, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_7 :
    ∀ r2, r2 < 64 → allowed (code3 31 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 7, r2, r3, r4, r5]) - hH (keyL [31, 7, r2, r3, r4, r5]) +
      hV (keyT [31, 7, r2, r3, r4, r5]) - hV (keyB [31, 7, r2, r3, r4, r5]) + FzF zq [31, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_7 = true := by decide +kernel
  simp only [chkB31_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 8, r2, r3, r4, r5]) - hH (keyL [31, 8, r2, r3, r4, r5]) +
      hV (keyT [31, 8, r2, r3, r4, r5]) - hV (keyB [31, 8, r2, r3, r4, r5]) + FzF zq [31, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_8 :
    ∀ r2, r2 < 64 → allowed (code3 31 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 8, r2, r3, r4, r5]) - hH (keyL [31, 8, r2, r3, r4, r5]) +
      hV (keyT [31, 8, r2, r3, r4, r5]) - hV (keyB [31, 8, r2, r3, r4, r5]) + FzF zq [31, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_8 = true := by decide +kernel
  simp only [chkB31_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 9, r2, r3, r4, r5]) - hH (keyL [31, 9, r2, r3, r4, r5]) +
      hV (keyT [31, 9, r2, r3, r4, r5]) - hV (keyB [31, 9, r2, r3, r4, r5]) + FzF zq [31, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_9 :
    ∀ r2, r2 < 64 → allowed (code3 31 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 9, r2, r3, r4, r5]) - hH (keyL [31, 9, r2, r3, r4, r5]) +
      hV (keyT [31, 9, r2, r3, r4, r5]) - hV (keyB [31, 9, r2, r3, r4, r5]) + FzF zq [31, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_9 = true := by decide +kernel
  simp only [chkB31_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 10, r2, r3, r4, r5]) - hH (keyL [31, 10, r2, r3, r4, r5]) +
      hV (keyT [31, 10, r2, r3, r4, r5]) - hV (keyB [31, 10, r2, r3, r4, r5]) + FzF zq [31, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_10 :
    ∀ r2, r2 < 64 → allowed (code3 31 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 10, r2, r3, r4, r5]) - hH (keyL [31, 10, r2, r3, r4, r5]) +
      hV (keyT [31, 10, r2, r3, r4, r5]) - hV (keyB [31, 10, r2, r3, r4, r5]) + FzF zq [31, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_10 = true := by decide +kernel
  simp only [chkB31_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 11, r2, r3, r4, r5]) - hH (keyL [31, 11, r2, r3, r4, r5]) +
      hV (keyT [31, 11, r2, r3, r4, r5]) - hV (keyB [31, 11, r2, r3, r4, r5]) + FzF zq [31, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_11 :
    ∀ r2, r2 < 64 → allowed (code3 31 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 11, r2, r3, r4, r5]) - hH (keyL [31, 11, r2, r3, r4, r5]) +
      hV (keyT [31, 11, r2, r3, r4, r5]) - hV (keyB [31, 11, r2, r3, r4, r5]) + FzF zq [31, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_11 = true := by decide +kernel
  simp only [chkB31_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 12, r2, r3, r4, r5]) - hH (keyL [31, 12, r2, r3, r4, r5]) +
      hV (keyT [31, 12, r2, r3, r4, r5]) - hV (keyB [31, 12, r2, r3, r4, r5]) + FzF zq [31, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_12 :
    ∀ r2, r2 < 64 → allowed (code3 31 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 12, r2, r3, r4, r5]) - hH (keyL [31, 12, r2, r3, r4, r5]) +
      hV (keyT [31, 12, r2, r3, r4, r5]) - hV (keyB [31, 12, r2, r3, r4, r5]) + FzF zq [31, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_12 = true := by decide +kernel
  simp only [chkB31_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 13, r2, r3, r4, r5]) - hH (keyL [31, 13, r2, r3, r4, r5]) +
      hV (keyT [31, 13, r2, r3, r4, r5]) - hV (keyB [31, 13, r2, r3, r4, r5]) + FzF zq [31, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_13 :
    ∀ r2, r2 < 64 → allowed (code3 31 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 13, r2, r3, r4, r5]) - hH (keyL [31, 13, r2, r3, r4, r5]) +
      hV (keyT [31, 13, r2, r3, r4, r5]) - hV (keyB [31, 13, r2, r3, r4, r5]) + FzF zq [31, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_13 = true := by decide +kernel
  simp only [chkB31_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 14, r2, r3, r4, r5]) - hH (keyL [31, 14, r2, r3, r4, r5]) +
      hV (keyT [31, 14, r2, r3, r4, r5]) - hV (keyB [31, 14, r2, r3, r4, r5]) + FzF zq [31, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_14 :
    ∀ r2, r2 < 64 → allowed (code3 31 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 14, r2, r3, r4, r5]) - hH (keyL [31, 14, r2, r3, r4, r5]) +
      hV (keyT [31, 14, r2, r3, r4, r5]) - hV (keyB [31, 14, r2, r3, r4, r5]) + FzF zq [31, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_14 = true := by decide +kernel
  simp only [chkB31_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 15, r2, r3, r4, r5]) - hH (keyL [31, 15, r2, r3, r4, r5]) +
      hV (keyT [31, 15, r2, r3, r4, r5]) - hV (keyB [31, 15, r2, r3, r4, r5]) + FzF zq [31, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_15 :
    ∀ r2, r2 < 64 → allowed (code3 31 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 15, r2, r3, r4, r5]) - hH (keyL [31, 15, r2, r3, r4, r5]) +
      hV (keyT [31, 15, r2, r3, r4, r5]) - hV (keyB [31, 15, r2, r3, r4, r5]) + FzF zq [31, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_15 = true := by decide +kernel
  simp only [chkB31_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 16, r2, r3, r4, r5]) - hH (keyL [31, 16, r2, r3, r4, r5]) +
      hV (keyT [31, 16, r2, r3, r4, r5]) - hV (keyB [31, 16, r2, r3, r4, r5]) + FzF zq [31, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_16 :
    ∀ r2, r2 < 64 → allowed (code3 31 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 16, r2, r3, r4, r5]) - hH (keyL [31, 16, r2, r3, r4, r5]) +
      hV (keyT [31, 16, r2, r3, r4, r5]) - hV (keyB [31, 16, r2, r3, r4, r5]) + FzF zq [31, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_16 = true := by decide +kernel
  simp only [chkB31_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 17, r2, r3, r4, r5]) - hH (keyL [31, 17, r2, r3, r4, r5]) +
      hV (keyT [31, 17, r2, r3, r4, r5]) - hV (keyB [31, 17, r2, r3, r4, r5]) + FzF zq [31, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_17 :
    ∀ r2, r2 < 64 → allowed (code3 31 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 17, r2, r3, r4, r5]) - hH (keyL [31, 17, r2, r3, r4, r5]) +
      hV (keyT [31, 17, r2, r3, r4, r5]) - hV (keyB [31, 17, r2, r3, r4, r5]) + FzF zq [31, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_17 = true := by decide +kernel
  simp only [chkB31_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 18, r2, r3, r4, r5]) - hH (keyL [31, 18, r2, r3, r4, r5]) +
      hV (keyT [31, 18, r2, r3, r4, r5]) - hV (keyB [31, 18, r2, r3, r4, r5]) + FzF zq [31, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_18 :
    ∀ r2, r2 < 64 → allowed (code3 31 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 18, r2, r3, r4, r5]) - hH (keyL [31, 18, r2, r3, r4, r5]) +
      hV (keyT [31, 18, r2, r3, r4, r5]) - hV (keyB [31, 18, r2, r3, r4, r5]) + FzF zq [31, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_18 = true := by decide +kernel
  simp only [chkB31_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 19, r2, r3, r4, r5]) - hH (keyL [31, 19, r2, r3, r4, r5]) +
      hV (keyT [31, 19, r2, r3, r4, r5]) - hV (keyB [31, 19, r2, r3, r4, r5]) + FzF zq [31, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_19 :
    ∀ r2, r2 < 64 → allowed (code3 31 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 19, r2, r3, r4, r5]) - hH (keyL [31, 19, r2, r3, r4, r5]) +
      hV (keyT [31, 19, r2, r3, r4, r5]) - hV (keyB [31, 19, r2, r3, r4, r5]) + FzF zq [31, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_19 = true := by decide +kernel
  simp only [chkB31_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 20, r2, r3, r4, r5]) - hH (keyL [31, 20, r2, r3, r4, r5]) +
      hV (keyT [31, 20, r2, r3, r4, r5]) - hV (keyB [31, 20, r2, r3, r4, r5]) + FzF zq [31, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_20 :
    ∀ r2, r2 < 64 → allowed (code3 31 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 20, r2, r3, r4, r5]) - hH (keyL [31, 20, r2, r3, r4, r5]) +
      hV (keyT [31, 20, r2, r3, r4, r5]) - hV (keyB [31, 20, r2, r3, r4, r5]) + FzF zq [31, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_20 = true := by decide +kernel
  simp only [chkB31_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 21, r2, r3, r4, r5]) - hH (keyL [31, 21, r2, r3, r4, r5]) +
      hV (keyT [31, 21, r2, r3, r4, r5]) - hV (keyB [31, 21, r2, r3, r4, r5]) + FzF zq [31, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_21 :
    ∀ r2, r2 < 64 → allowed (code3 31 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 21, r2, r3, r4, r5]) - hH (keyL [31, 21, r2, r3, r4, r5]) +
      hV (keyT [31, 21, r2, r3, r4, r5]) - hV (keyB [31, 21, r2, r3, r4, r5]) + FzF zq [31, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_21 = true := by decide +kernel
  simp only [chkB31_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 22, r2, r3, r4, r5]) - hH (keyL [31, 22, r2, r3, r4, r5]) +
      hV (keyT [31, 22, r2, r3, r4, r5]) - hV (keyB [31, 22, r2, r3, r4, r5]) + FzF zq [31, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_22 :
    ∀ r2, r2 < 64 → allowed (code3 31 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 22, r2, r3, r4, r5]) - hH (keyL [31, 22, r2, r3, r4, r5]) +
      hV (keyT [31, 22, r2, r3, r4, r5]) - hV (keyB [31, 22, r2, r3, r4, r5]) + FzF zq [31, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_22 = true := by decide +kernel
  simp only [chkB31_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 23, r2, r3, r4, r5]) - hH (keyL [31, 23, r2, r3, r4, r5]) +
      hV (keyT [31, 23, r2, r3, r4, r5]) - hV (keyB [31, 23, r2, r3, r4, r5]) + FzF zq [31, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_23 :
    ∀ r2, r2 < 64 → allowed (code3 31 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 23, r2, r3, r4, r5]) - hH (keyL [31, 23, r2, r3, r4, r5]) +
      hV (keyT [31, 23, r2, r3, r4, r5]) - hV (keyB [31, 23, r2, r3, r4, r5]) + FzF zq [31, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_23 = true := by decide +kernel
  simp only [chkB31_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 24, r2, r3, r4, r5]) - hH (keyL [31, 24, r2, r3, r4, r5]) +
      hV (keyT [31, 24, r2, r3, r4, r5]) - hV (keyB [31, 24, r2, r3, r4, r5]) + FzF zq [31, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_24 :
    ∀ r2, r2 < 64 → allowed (code3 31 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 24, r2, r3, r4, r5]) - hH (keyL [31, 24, r2, r3, r4, r5]) +
      hV (keyT [31, 24, r2, r3, r4, r5]) - hV (keyB [31, 24, r2, r3, r4, r5]) + FzF zq [31, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_24 = true := by decide +kernel
  simp only [chkB31_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 25, r2, r3, r4, r5]) - hH (keyL [31, 25, r2, r3, r4, r5]) +
      hV (keyT [31, 25, r2, r3, r4, r5]) - hV (keyB [31, 25, r2, r3, r4, r5]) + FzF zq [31, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_25 :
    ∀ r2, r2 < 64 → allowed (code3 31 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 25, r2, r3, r4, r5]) - hH (keyL [31, 25, r2, r3, r4, r5]) +
      hV (keyT [31, 25, r2, r3, r4, r5]) - hV (keyB [31, 25, r2, r3, r4, r5]) + FzF zq [31, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_25 = true := by decide +kernel
  simp only [chkB31_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 26, r2, r3, r4, r5]) - hH (keyL [31, 26, r2, r3, r4, r5]) +
      hV (keyT [31, 26, r2, r3, r4, r5]) - hV (keyB [31, 26, r2, r3, r4, r5]) + FzF zq [31, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_26 :
    ∀ r2, r2 < 64 → allowed (code3 31 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 26, r2, r3, r4, r5]) - hH (keyL [31, 26, r2, r3, r4, r5]) +
      hV (keyT [31, 26, r2, r3, r4, r5]) - hV (keyB [31, 26, r2, r3, r4, r5]) + FzF zq [31, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_26 = true := by decide +kernel
  simp only [chkB31_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 27, r2, r3, r4, r5]) - hH (keyL [31, 27, r2, r3, r4, r5]) +
      hV (keyT [31, 27, r2, r3, r4, r5]) - hV (keyB [31, 27, r2, r3, r4, r5]) + FzF zq [31, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_27 :
    ∀ r2, r2 < 64 → allowed (code3 31 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 27, r2, r3, r4, r5]) - hH (keyL [31, 27, r2, r3, r4, r5]) +
      hV (keyT [31, 27, r2, r3, r4, r5]) - hV (keyB [31, 27, r2, r3, r4, r5]) + FzF zq [31, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_27 = true := by decide +kernel
  simp only [chkB31_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 28, r2, r3, r4, r5]) - hH (keyL [31, 28, r2, r3, r4, r5]) +
      hV (keyT [31, 28, r2, r3, r4, r5]) - hV (keyB [31, 28, r2, r3, r4, r5]) + FzF zq [31, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_28 :
    ∀ r2, r2 < 64 → allowed (code3 31 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 28, r2, r3, r4, r5]) - hH (keyL [31, 28, r2, r3, r4, r5]) +
      hV (keyT [31, 28, r2, r3, r4, r5]) - hV (keyB [31, 28, r2, r3, r4, r5]) + FzF zq [31, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_28 = true := by decide +kernel
  simp only [chkB31_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 29, r2, r3, r4, r5]) - hH (keyL [31, 29, r2, r3, r4, r5]) +
      hV (keyT [31, 29, r2, r3, r4, r5]) - hV (keyB [31, 29, r2, r3, r4, r5]) + FzF zq [31, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_29 :
    ∀ r2, r2 < 64 → allowed (code3 31 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 29, r2, r3, r4, r5]) - hH (keyL [31, 29, r2, r3, r4, r5]) +
      hV (keyT [31, 29, r2, r3, r4, r5]) - hV (keyB [31, 29, r2, r3, r4, r5]) + FzF zq [31, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_29 = true := by decide +kernel
  simp only [chkB31_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 30, r2, r3, r4, r5]) - hH (keyL [31, 30, r2, r3, r4, r5]) +
      hV (keyT [31, 30, r2, r3, r4, r5]) - hV (keyB [31, 30, r2, r3, r4, r5]) + FzF zq [31, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_30 :
    ∀ r2, r2 < 64 → allowed (code3 31 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 30, r2, r3, r4, r5]) - hH (keyL [31, 30, r2, r3, r4, r5]) +
      hV (keyT [31, 30, r2, r3, r4, r5]) - hV (keyB [31, 30, r2, r3, r4, r5]) + FzF zq [31, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_30 = true := by decide +kernel
  simp only [chkB31_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 31, r2, r3, r4, r5]) - hH (keyL [31, 31, r2, r3, r4, r5]) +
      hV (keyT [31, 31, r2, r3, r4, r5]) - hV (keyB [31, 31, r2, r3, r4, r5]) + FzF zq [31, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_31 :
    ∀ r2, r2 < 64 → allowed (code3 31 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 31, r2, r3, r4, r5]) - hH (keyL [31, 31, r2, r3, r4, r5]) +
      hV (keyT [31, 31, r2, r3, r4, r5]) - hV (keyB [31, 31, r2, r3, r4, r5]) + FzF zq [31, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_31 = true := by decide +kernel
  simp only [chkB31_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 32, r2, r3, r4, r5]) - hH (keyL [31, 32, r2, r3, r4, r5]) +
      hV (keyT [31, 32, r2, r3, r4, r5]) - hV (keyB [31, 32, r2, r3, r4, r5]) + FzF zq [31, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_32 :
    ∀ r2, r2 < 64 → allowed (code3 31 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 32, r2, r3, r4, r5]) - hH (keyL [31, 32, r2, r3, r4, r5]) +
      hV (keyT [31, 32, r2, r3, r4, r5]) - hV (keyB [31, 32, r2, r3, r4, r5]) + FzF zq [31, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_32 = true := by decide +kernel
  simp only [chkB31_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 33, r2, r3, r4, r5]) - hH (keyL [31, 33, r2, r3, r4, r5]) +
      hV (keyT [31, 33, r2, r3, r4, r5]) - hV (keyB [31, 33, r2, r3, r4, r5]) + FzF zq [31, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_33 :
    ∀ r2, r2 < 64 → allowed (code3 31 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 33, r2, r3, r4, r5]) - hH (keyL [31, 33, r2, r3, r4, r5]) +
      hV (keyT [31, 33, r2, r3, r4, r5]) - hV (keyB [31, 33, r2, r3, r4, r5]) + FzF zq [31, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_33 = true := by decide +kernel
  simp only [chkB31_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 34, r2, r3, r4, r5]) - hH (keyL [31, 34, r2, r3, r4, r5]) +
      hV (keyT [31, 34, r2, r3, r4, r5]) - hV (keyB [31, 34, r2, r3, r4, r5]) + FzF zq [31, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_34 :
    ∀ r2, r2 < 64 → allowed (code3 31 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 34, r2, r3, r4, r5]) - hH (keyL [31, 34, r2, r3, r4, r5]) +
      hV (keyT [31, 34, r2, r3, r4, r5]) - hV (keyB [31, 34, r2, r3, r4, r5]) + FzF zq [31, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_34 = true := by decide +kernel
  simp only [chkB31_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 35, r2, r3, r4, r5]) - hH (keyL [31, 35, r2, r3, r4, r5]) +
      hV (keyT [31, 35, r2, r3, r4, r5]) - hV (keyB [31, 35, r2, r3, r4, r5]) + FzF zq [31, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_35 :
    ∀ r2, r2 < 64 → allowed (code3 31 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 35, r2, r3, r4, r5]) - hH (keyL [31, 35, r2, r3, r4, r5]) +
      hV (keyT [31, 35, r2, r3, r4, r5]) - hV (keyB [31, 35, r2, r3, r4, r5]) + FzF zq [31, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_35 = true := by decide +kernel
  simp only [chkB31_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 36, r2, r3, r4, r5]) - hH (keyL [31, 36, r2, r3, r4, r5]) +
      hV (keyT [31, 36, r2, r3, r4, r5]) - hV (keyB [31, 36, r2, r3, r4, r5]) + FzF zq [31, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_36 :
    ∀ r2, r2 < 64 → allowed (code3 31 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 36, r2, r3, r4, r5]) - hH (keyL [31, 36, r2, r3, r4, r5]) +
      hV (keyT [31, 36, r2, r3, r4, r5]) - hV (keyB [31, 36, r2, r3, r4, r5]) + FzF zq [31, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_36 = true := by decide +kernel
  simp only [chkB31_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 37, r2, r3, r4, r5]) - hH (keyL [31, 37, r2, r3, r4, r5]) +
      hV (keyT [31, 37, r2, r3, r4, r5]) - hV (keyB [31, 37, r2, r3, r4, r5]) + FzF zq [31, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_37 :
    ∀ r2, r2 < 64 → allowed (code3 31 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 37, r2, r3, r4, r5]) - hH (keyL [31, 37, r2, r3, r4, r5]) +
      hV (keyT [31, 37, r2, r3, r4, r5]) - hV (keyB [31, 37, r2, r3, r4, r5]) + FzF zq [31, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_37 = true := by decide +kernel
  simp only [chkB31_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 38, r2, r3, r4, r5]) - hH (keyL [31, 38, r2, r3, r4, r5]) +
      hV (keyT [31, 38, r2, r3, r4, r5]) - hV (keyB [31, 38, r2, r3, r4, r5]) + FzF zq [31, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_38 :
    ∀ r2, r2 < 64 → allowed (code3 31 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 38, r2, r3, r4, r5]) - hH (keyL [31, 38, r2, r3, r4, r5]) +
      hV (keyT [31, 38, r2, r3, r4, r5]) - hV (keyB [31, 38, r2, r3, r4, r5]) + FzF zq [31, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_38 = true := by decide +kernel
  simp only [chkB31_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 39, r2, r3, r4, r5]) - hH (keyL [31, 39, r2, r3, r4, r5]) +
      hV (keyT [31, 39, r2, r3, r4, r5]) - hV (keyB [31, 39, r2, r3, r4, r5]) + FzF zq [31, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_39 :
    ∀ r2, r2 < 64 → allowed (code3 31 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 39, r2, r3, r4, r5]) - hH (keyL [31, 39, r2, r3, r4, r5]) +
      hV (keyT [31, 39, r2, r3, r4, r5]) - hV (keyB [31, 39, r2, r3, r4, r5]) + FzF zq [31, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_39 = true := by decide +kernel
  simp only [chkB31_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 40, r2, r3, r4, r5]) - hH (keyL [31, 40, r2, r3, r4, r5]) +
      hV (keyT [31, 40, r2, r3, r4, r5]) - hV (keyB [31, 40, r2, r3, r4, r5]) + FzF zq [31, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_40 :
    ∀ r2, r2 < 64 → allowed (code3 31 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 40, r2, r3, r4, r5]) - hH (keyL [31, 40, r2, r3, r4, r5]) +
      hV (keyT [31, 40, r2, r3, r4, r5]) - hV (keyB [31, 40, r2, r3, r4, r5]) + FzF zq [31, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_40 = true := by decide +kernel
  simp only [chkB31_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 41, r2, r3, r4, r5]) - hH (keyL [31, 41, r2, r3, r4, r5]) +
      hV (keyT [31, 41, r2, r3, r4, r5]) - hV (keyB [31, 41, r2, r3, r4, r5]) + FzF zq [31, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_41 :
    ∀ r2, r2 < 64 → allowed (code3 31 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 41, r2, r3, r4, r5]) - hH (keyL [31, 41, r2, r3, r4, r5]) +
      hV (keyT [31, 41, r2, r3, r4, r5]) - hV (keyB [31, 41, r2, r3, r4, r5]) + FzF zq [31, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_41 = true := by decide +kernel
  simp only [chkB31_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 42, r2, r3, r4, r5]) - hH (keyL [31, 42, r2, r3, r4, r5]) +
      hV (keyT [31, 42, r2, r3, r4, r5]) - hV (keyB [31, 42, r2, r3, r4, r5]) + FzF zq [31, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_42 :
    ∀ r2, r2 < 64 → allowed (code3 31 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 42, r2, r3, r4, r5]) - hH (keyL [31, 42, r2, r3, r4, r5]) +
      hV (keyT [31, 42, r2, r3, r4, r5]) - hV (keyB [31, 42, r2, r3, r4, r5]) + FzF zq [31, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_42 = true := by decide +kernel
  simp only [chkB31_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 43, r2, r3, r4, r5]) - hH (keyL [31, 43, r2, r3, r4, r5]) +
      hV (keyT [31, 43, r2, r3, r4, r5]) - hV (keyB [31, 43, r2, r3, r4, r5]) + FzF zq [31, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_43 :
    ∀ r2, r2 < 64 → allowed (code3 31 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 43, r2, r3, r4, r5]) - hH (keyL [31, 43, r2, r3, r4, r5]) +
      hV (keyT [31, 43, r2, r3, r4, r5]) - hV (keyB [31, 43, r2, r3, r4, r5]) + FzF zq [31, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_43 = true := by decide +kernel
  simp only [chkB31_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 44, r2, r3, r4, r5]) - hH (keyL [31, 44, r2, r3, r4, r5]) +
      hV (keyT [31, 44, r2, r3, r4, r5]) - hV (keyB [31, 44, r2, r3, r4, r5]) + FzF zq [31, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_44 :
    ∀ r2, r2 < 64 → allowed (code3 31 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 44, r2, r3, r4, r5]) - hH (keyL [31, 44, r2, r3, r4, r5]) +
      hV (keyT [31, 44, r2, r3, r4, r5]) - hV (keyB [31, 44, r2, r3, r4, r5]) + FzF zq [31, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_44 = true := by decide +kernel
  simp only [chkB31_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 45, r2, r3, r4, r5]) - hH (keyL [31, 45, r2, r3, r4, r5]) +
      hV (keyT [31, 45, r2, r3, r4, r5]) - hV (keyB [31, 45, r2, r3, r4, r5]) + FzF zq [31, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_45 :
    ∀ r2, r2 < 64 → allowed (code3 31 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 45, r2, r3, r4, r5]) - hH (keyL [31, 45, r2, r3, r4, r5]) +
      hV (keyT [31, 45, r2, r3, r4, r5]) - hV (keyB [31, 45, r2, r3, r4, r5]) + FzF zq [31, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_45 = true := by decide +kernel
  simp only [chkB31_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 46, r2, r3, r4, r5]) - hH (keyL [31, 46, r2, r3, r4, r5]) +
      hV (keyT [31, 46, r2, r3, r4, r5]) - hV (keyB [31, 46, r2, r3, r4, r5]) + FzF zq [31, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_46 :
    ∀ r2, r2 < 64 → allowed (code3 31 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 46, r2, r3, r4, r5]) - hH (keyL [31, 46, r2, r3, r4, r5]) +
      hV (keyT [31, 46, r2, r3, r4, r5]) - hV (keyB [31, 46, r2, r3, r4, r5]) + FzF zq [31, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_46 = true := by decide +kernel
  simp only [chkB31_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 47, r2, r3, r4, r5]) - hH (keyL [31, 47, r2, r3, r4, r5]) +
      hV (keyT [31, 47, r2, r3, r4, r5]) - hV (keyB [31, 47, r2, r3, r4, r5]) + FzF zq [31, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_47 :
    ∀ r2, r2 < 64 → allowed (code3 31 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 47, r2, r3, r4, r5]) - hH (keyL [31, 47, r2, r3, r4, r5]) +
      hV (keyT [31, 47, r2, r3, r4, r5]) - hV (keyB [31, 47, r2, r3, r4, r5]) + FzF zq [31, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_47 = true := by decide +kernel
  simp only [chkB31_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 48, r2, r3, r4, r5]) - hH (keyL [31, 48, r2, r3, r4, r5]) +
      hV (keyT [31, 48, r2, r3, r4, r5]) - hV (keyB [31, 48, r2, r3, r4, r5]) + FzF zq [31, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_48 :
    ∀ r2, r2 < 64 → allowed (code3 31 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 48, r2, r3, r4, r5]) - hH (keyL [31, 48, r2, r3, r4, r5]) +
      hV (keyT [31, 48, r2, r3, r4, r5]) - hV (keyB [31, 48, r2, r3, r4, r5]) + FzF zq [31, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_48 = true := by decide +kernel
  simp only [chkB31_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 49, r2, r3, r4, r5]) - hH (keyL [31, 49, r2, r3, r4, r5]) +
      hV (keyT [31, 49, r2, r3, r4, r5]) - hV (keyB [31, 49, r2, r3, r4, r5]) + FzF zq [31, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_49 :
    ∀ r2, r2 < 64 → allowed (code3 31 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 49, r2, r3, r4, r5]) - hH (keyL [31, 49, r2, r3, r4, r5]) +
      hV (keyT [31, 49, r2, r3, r4, r5]) - hV (keyB [31, 49, r2, r3, r4, r5]) + FzF zq [31, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_49 = true := by decide +kernel
  simp only [chkB31_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 50, r2, r3, r4, r5]) - hH (keyL [31, 50, r2, r3, r4, r5]) +
      hV (keyT [31, 50, r2, r3, r4, r5]) - hV (keyB [31, 50, r2, r3, r4, r5]) + FzF zq [31, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_50 :
    ∀ r2, r2 < 64 → allowed (code3 31 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 50, r2, r3, r4, r5]) - hH (keyL [31, 50, r2, r3, r4, r5]) +
      hV (keyT [31, 50, r2, r3, r4, r5]) - hV (keyB [31, 50, r2, r3, r4, r5]) + FzF zq [31, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_50 = true := by decide +kernel
  simp only [chkB31_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 51, r2, r3, r4, r5]) - hH (keyL [31, 51, r2, r3, r4, r5]) +
      hV (keyT [31, 51, r2, r3, r4, r5]) - hV (keyB [31, 51, r2, r3, r4, r5]) + FzF zq [31, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_51 :
    ∀ r2, r2 < 64 → allowed (code3 31 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 51, r2, r3, r4, r5]) - hH (keyL [31, 51, r2, r3, r4, r5]) +
      hV (keyT [31, 51, r2, r3, r4, r5]) - hV (keyB [31, 51, r2, r3, r4, r5]) + FzF zq [31, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_51 = true := by decide +kernel
  simp only [chkB31_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 52, r2, r3, r4, r5]) - hH (keyL [31, 52, r2, r3, r4, r5]) +
      hV (keyT [31, 52, r2, r3, r4, r5]) - hV (keyB [31, 52, r2, r3, r4, r5]) + FzF zq [31, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_52 :
    ∀ r2, r2 < 64 → allowed (code3 31 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 52, r2, r3, r4, r5]) - hH (keyL [31, 52, r2, r3, r4, r5]) +
      hV (keyT [31, 52, r2, r3, r4, r5]) - hV (keyB [31, 52, r2, r3, r4, r5]) + FzF zq [31, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_52 = true := by decide +kernel
  simp only [chkB31_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 53, r2, r3, r4, r5]) - hH (keyL [31, 53, r2, r3, r4, r5]) +
      hV (keyT [31, 53, r2, r3, r4, r5]) - hV (keyB [31, 53, r2, r3, r4, r5]) + FzF zq [31, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_53 :
    ∀ r2, r2 < 64 → allowed (code3 31 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 53, r2, r3, r4, r5]) - hH (keyL [31, 53, r2, r3, r4, r5]) +
      hV (keyT [31, 53, r2, r3, r4, r5]) - hV (keyB [31, 53, r2, r3, r4, r5]) + FzF zq [31, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_53 = true := by decide +kernel
  simp only [chkB31_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 54, r2, r3, r4, r5]) - hH (keyL [31, 54, r2, r3, r4, r5]) +
      hV (keyT [31, 54, r2, r3, r4, r5]) - hV (keyB [31, 54, r2, r3, r4, r5]) + FzF zq [31, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_54 :
    ∀ r2, r2 < 64 → allowed (code3 31 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 54, r2, r3, r4, r5]) - hH (keyL [31, 54, r2, r3, r4, r5]) +
      hV (keyT [31, 54, r2, r3, r4, r5]) - hV (keyB [31, 54, r2, r3, r4, r5]) + FzF zq [31, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_54 = true := by decide +kernel
  simp only [chkB31_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 55, r2, r3, r4, r5]) - hH (keyL [31, 55, r2, r3, r4, r5]) +
      hV (keyT [31, 55, r2, r3, r4, r5]) - hV (keyB [31, 55, r2, r3, r4, r5]) + FzF zq [31, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_55 :
    ∀ r2, r2 < 64 → allowed (code3 31 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 55, r2, r3, r4, r5]) - hH (keyL [31, 55, r2, r3, r4, r5]) +
      hV (keyT [31, 55, r2, r3, r4, r5]) - hV (keyB [31, 55, r2, r3, r4, r5]) + FzF zq [31, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_55 = true := by decide +kernel
  simp only [chkB31_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 56, r2, r3, r4, r5]) - hH (keyL [31, 56, r2, r3, r4, r5]) +
      hV (keyT [31, 56, r2, r3, r4, r5]) - hV (keyB [31, 56, r2, r3, r4, r5]) + FzF zq [31, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_56 :
    ∀ r2, r2 < 64 → allowed (code3 31 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 56, r2, r3, r4, r5]) - hH (keyL [31, 56, r2, r3, r4, r5]) +
      hV (keyT [31, 56, r2, r3, r4, r5]) - hV (keyB [31, 56, r2, r3, r4, r5]) + FzF zq [31, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_56 = true := by decide +kernel
  simp only [chkB31_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 57, r2, r3, r4, r5]) - hH (keyL [31, 57, r2, r3, r4, r5]) +
      hV (keyT [31, 57, r2, r3, r4, r5]) - hV (keyB [31, 57, r2, r3, r4, r5]) + FzF zq [31, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_57 :
    ∀ r2, r2 < 64 → allowed (code3 31 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 57, r2, r3, r4, r5]) - hH (keyL [31, 57, r2, r3, r4, r5]) +
      hV (keyT [31, 57, r2, r3, r4, r5]) - hV (keyB [31, 57, r2, r3, r4, r5]) + FzF zq [31, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_57 = true := by decide +kernel
  simp only [chkB31_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 58, r2, r3, r4, r5]) - hH (keyL [31, 58, r2, r3, r4, r5]) +
      hV (keyT [31, 58, r2, r3, r4, r5]) - hV (keyB [31, 58, r2, r3, r4, r5]) + FzF zq [31, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_58 :
    ∀ r2, r2 < 64 → allowed (code3 31 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 58, r2, r3, r4, r5]) - hH (keyL [31, 58, r2, r3, r4, r5]) +
      hV (keyT [31, 58, r2, r3, r4, r5]) - hV (keyB [31, 58, r2, r3, r4, r5]) + FzF zq [31, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_58 = true := by decide +kernel
  simp only [chkB31_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 59, r2, r3, r4, r5]) - hH (keyL [31, 59, r2, r3, r4, r5]) +
      hV (keyT [31, 59, r2, r3, r4, r5]) - hV (keyB [31, 59, r2, r3, r4, r5]) + FzF zq [31, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_59 :
    ∀ r2, r2 < 64 → allowed (code3 31 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 59, r2, r3, r4, r5]) - hH (keyL [31, 59, r2, r3, r4, r5]) +
      hV (keyT [31, 59, r2, r3, r4, r5]) - hV (keyB [31, 59, r2, r3, r4, r5]) + FzF zq [31, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_59 = true := by decide +kernel
  simp only [chkB31_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 60, r2, r3, r4, r5]) - hH (keyL [31, 60, r2, r3, r4, r5]) +
      hV (keyT [31, 60, r2, r3, r4, r5]) - hV (keyB [31, 60, r2, r3, r4, r5]) + FzF zq [31, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_60 :
    ∀ r2, r2 < 64 → allowed (code3 31 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 60, r2, r3, r4, r5]) - hH (keyL [31, 60, r2, r3, r4, r5]) +
      hV (keyT [31, 60, r2, r3, r4, r5]) - hV (keyB [31, 60, r2, r3, r4, r5]) + FzF zq [31, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_60 = true := by decide +kernel
  simp only [chkB31_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 61, r2, r3, r4, r5]) - hH (keyL [31, 61, r2, r3, r4, r5]) +
      hV (keyT [31, 61, r2, r3, r4, r5]) - hV (keyB [31, 61, r2, r3, r4, r5]) + FzF zq [31, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_61 :
    ∀ r2, r2 < 64 → allowed (code3 31 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 61, r2, r3, r4, r5]) - hH (keyL [31, 61, r2, r3, r4, r5]) +
      hV (keyT [31, 61, r2, r3, r4, r5]) - hV (keyB [31, 61, r2, r3, r4, r5]) + FzF zq [31, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_61 = true := by decide +kernel
  simp only [chkB31_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 62, r2, r3, r4, r5]) - hH (keyL [31, 62, r2, r3, r4, r5]) +
      hV (keyT [31, 62, r2, r3, r4, r5]) - hV (keyB [31, 62, r2, r3, r4, r5]) + FzF zq [31, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_62 :
    ∀ r2, r2 < 64 → allowed (code3 31 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 62, r2, r3, r4, r5]) - hH (keyL [31, 62, r2, r3, r4, r5]) +
      hV (keyT [31, 62, r2, r3, r4, r5]) - hV (keyB [31, 62, r2, r3, r4, r5]) + FzF zq [31, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_62 = true := by decide +kernel
  simp only [chkB31_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB31_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 31 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [31, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 63, r2, r3, r4, r5]) - hH (keyL [31, 63, r2, r3, r4, r5]) +
      hV (keyT [31, 63, r2, r3, r4, r5]) - hV (keyB [31, 63, r2, r3, r4, r5]) + FzF zq [31, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk31_63 :
    ∀ r2, r2 < 64 → allowed (code3 31 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, 63, r2, r3, r4, r5]) - hH (keyL [31, 63, r2, r3, r4, r5]) +
      hV (keyT [31, 63, r2, r3, r4, r5]) - hV (keyB [31, 63, r2, r3, r4, r5]) + FzF zq [31, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB31_63 = true := by decide +kernel
  simp only [chkB31_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 31 satisfies the certificate inequality. -/
theorem chk31 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 31 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [31, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [31, r1, r2, r3, r4, r5]) - hH (keyL [31, r1, r2, r3, r4, r5]) +
      hV (keyT [31, r1, r2, r3, r4, r5]) - hV (keyB [31, r1, r2, r3, r4, r5]) + FzF zq [31, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk31_0
  · exact chk31_1
  · exact chk31_2
  · exact chk31_3
  · exact chk31_4
  · exact chk31_5
  · exact chk31_6
  · exact chk31_7
  · exact chk31_8
  · exact chk31_9
  · exact chk31_10
  · exact chk31_11
  · exact chk31_12
  · exact chk31_13
  · exact chk31_14
  · exact chk31_15
  · exact chk31_16
  · exact chk31_17
  · exact chk31_18
  · exact chk31_19
  · exact chk31_20
  · exact chk31_21
  · exact chk31_22
  · exact chk31_23
  · exact chk31_24
  · exact chk31_25
  · exact chk31_26
  · exact chk31_27
  · exact chk31_28
  · exact chk31_29
  · exact chk31_30
  · exact chk31_31
  · exact chk31_32
  · exact chk31_33
  · exact chk31_34
  · exact chk31_35
  · exact chk31_36
  · exact chk31_37
  · exact chk31_38
  · exact chk31_39
  · exact chk31_40
  · exact chk31_41
  · exact chk31_42
  · exact chk31_43
  · exact chk31_44
  · exact chk31_45
  · exact chk31_46
  · exact chk31_47
  · exact chk31_48
  · exact chk31_49
  · exact chk31_50
  · exact chk31_51
  · exact chk31_52
  · exact chk31_53
  · exact chk31_54
  · exact chk31_55
  · exact chk31_56
  · exact chk31_57
  · exact chk31_58
  · exact chk31_59
  · exact chk31_60
  · exact chk31_61
  · exact chk31_62
  · exact chk31_63

end ThinCoupled.Proto6
