import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB9_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 0, r2, r3, r4, r5]) - hH (keyL [9, 0, r2, r3, r4, r5]) +
      hV (keyT [9, 0, r2, r3, r4, r5]) - hV (keyB [9, 0, r2, r3, r4, r5]) + FzF zq [9, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_0 :
    ∀ r2, r2 < 64 → allowed (code3 9 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 0, r2, r3, r4, r5]) - hH (keyL [9, 0, r2, r3, r4, r5]) +
      hV (keyT [9, 0, r2, r3, r4, r5]) - hV (keyB [9, 0, r2, r3, r4, r5]) + FzF zq [9, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_0 = true := by decide +kernel
  simp only [chkB9_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 1, r2, r3, r4, r5]) - hH (keyL [9, 1, r2, r3, r4, r5]) +
      hV (keyT [9, 1, r2, r3, r4, r5]) - hV (keyB [9, 1, r2, r3, r4, r5]) + FzF zq [9, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_1 :
    ∀ r2, r2 < 64 → allowed (code3 9 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 1, r2, r3, r4, r5]) - hH (keyL [9, 1, r2, r3, r4, r5]) +
      hV (keyT [9, 1, r2, r3, r4, r5]) - hV (keyB [9, 1, r2, r3, r4, r5]) + FzF zq [9, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_1 = true := by decide +kernel
  simp only [chkB9_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 2, r2, r3, r4, r5]) - hH (keyL [9, 2, r2, r3, r4, r5]) +
      hV (keyT [9, 2, r2, r3, r4, r5]) - hV (keyB [9, 2, r2, r3, r4, r5]) + FzF zq [9, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_2 :
    ∀ r2, r2 < 64 → allowed (code3 9 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 2, r2, r3, r4, r5]) - hH (keyL [9, 2, r2, r3, r4, r5]) +
      hV (keyT [9, 2, r2, r3, r4, r5]) - hV (keyB [9, 2, r2, r3, r4, r5]) + FzF zq [9, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_2 = true := by decide +kernel
  simp only [chkB9_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 3, r2, r3, r4, r5]) - hH (keyL [9, 3, r2, r3, r4, r5]) +
      hV (keyT [9, 3, r2, r3, r4, r5]) - hV (keyB [9, 3, r2, r3, r4, r5]) + FzF zq [9, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_3 :
    ∀ r2, r2 < 64 → allowed (code3 9 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 3, r2, r3, r4, r5]) - hH (keyL [9, 3, r2, r3, r4, r5]) +
      hV (keyT [9, 3, r2, r3, r4, r5]) - hV (keyB [9, 3, r2, r3, r4, r5]) + FzF zq [9, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_3 = true := by decide +kernel
  simp only [chkB9_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 4, r2, r3, r4, r5]) - hH (keyL [9, 4, r2, r3, r4, r5]) +
      hV (keyT [9, 4, r2, r3, r4, r5]) - hV (keyB [9, 4, r2, r3, r4, r5]) + FzF zq [9, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_4 :
    ∀ r2, r2 < 64 → allowed (code3 9 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 4, r2, r3, r4, r5]) - hH (keyL [9, 4, r2, r3, r4, r5]) +
      hV (keyT [9, 4, r2, r3, r4, r5]) - hV (keyB [9, 4, r2, r3, r4, r5]) + FzF zq [9, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_4 = true := by decide +kernel
  simp only [chkB9_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 5, r2, r3, r4, r5]) - hH (keyL [9, 5, r2, r3, r4, r5]) +
      hV (keyT [9, 5, r2, r3, r4, r5]) - hV (keyB [9, 5, r2, r3, r4, r5]) + FzF zq [9, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_5 :
    ∀ r2, r2 < 64 → allowed (code3 9 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 5, r2, r3, r4, r5]) - hH (keyL [9, 5, r2, r3, r4, r5]) +
      hV (keyT [9, 5, r2, r3, r4, r5]) - hV (keyB [9, 5, r2, r3, r4, r5]) + FzF zq [9, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_5 = true := by decide +kernel
  simp only [chkB9_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 6, r2, r3, r4, r5]) - hH (keyL [9, 6, r2, r3, r4, r5]) +
      hV (keyT [9, 6, r2, r3, r4, r5]) - hV (keyB [9, 6, r2, r3, r4, r5]) + FzF zq [9, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_6 :
    ∀ r2, r2 < 64 → allowed (code3 9 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 6, r2, r3, r4, r5]) - hH (keyL [9, 6, r2, r3, r4, r5]) +
      hV (keyT [9, 6, r2, r3, r4, r5]) - hV (keyB [9, 6, r2, r3, r4, r5]) + FzF zq [9, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_6 = true := by decide +kernel
  simp only [chkB9_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 7, r2, r3, r4, r5]) - hH (keyL [9, 7, r2, r3, r4, r5]) +
      hV (keyT [9, 7, r2, r3, r4, r5]) - hV (keyB [9, 7, r2, r3, r4, r5]) + FzF zq [9, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_7 :
    ∀ r2, r2 < 64 → allowed (code3 9 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 7, r2, r3, r4, r5]) - hH (keyL [9, 7, r2, r3, r4, r5]) +
      hV (keyT [9, 7, r2, r3, r4, r5]) - hV (keyB [9, 7, r2, r3, r4, r5]) + FzF zq [9, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_7 = true := by decide +kernel
  simp only [chkB9_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 8, r2, r3, r4, r5]) - hH (keyL [9, 8, r2, r3, r4, r5]) +
      hV (keyT [9, 8, r2, r3, r4, r5]) - hV (keyB [9, 8, r2, r3, r4, r5]) + FzF zq [9, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_8 :
    ∀ r2, r2 < 64 → allowed (code3 9 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 8, r2, r3, r4, r5]) - hH (keyL [9, 8, r2, r3, r4, r5]) +
      hV (keyT [9, 8, r2, r3, r4, r5]) - hV (keyB [9, 8, r2, r3, r4, r5]) + FzF zq [9, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_8 = true := by decide +kernel
  simp only [chkB9_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 9, r2, r3, r4, r5]) - hH (keyL [9, 9, r2, r3, r4, r5]) +
      hV (keyT [9, 9, r2, r3, r4, r5]) - hV (keyB [9, 9, r2, r3, r4, r5]) + FzF zq [9, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_9 :
    ∀ r2, r2 < 64 → allowed (code3 9 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 9, r2, r3, r4, r5]) - hH (keyL [9, 9, r2, r3, r4, r5]) +
      hV (keyT [9, 9, r2, r3, r4, r5]) - hV (keyB [9, 9, r2, r3, r4, r5]) + FzF zq [9, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_9 = true := by decide +kernel
  simp only [chkB9_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 10, r2, r3, r4, r5]) - hH (keyL [9, 10, r2, r3, r4, r5]) +
      hV (keyT [9, 10, r2, r3, r4, r5]) - hV (keyB [9, 10, r2, r3, r4, r5]) + FzF zq [9, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_10 :
    ∀ r2, r2 < 64 → allowed (code3 9 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 10, r2, r3, r4, r5]) - hH (keyL [9, 10, r2, r3, r4, r5]) +
      hV (keyT [9, 10, r2, r3, r4, r5]) - hV (keyB [9, 10, r2, r3, r4, r5]) + FzF zq [9, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_10 = true := by decide +kernel
  simp only [chkB9_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 11, r2, r3, r4, r5]) - hH (keyL [9, 11, r2, r3, r4, r5]) +
      hV (keyT [9, 11, r2, r3, r4, r5]) - hV (keyB [9, 11, r2, r3, r4, r5]) + FzF zq [9, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_11 :
    ∀ r2, r2 < 64 → allowed (code3 9 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 11, r2, r3, r4, r5]) - hH (keyL [9, 11, r2, r3, r4, r5]) +
      hV (keyT [9, 11, r2, r3, r4, r5]) - hV (keyB [9, 11, r2, r3, r4, r5]) + FzF zq [9, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_11 = true := by decide +kernel
  simp only [chkB9_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 12, r2, r3, r4, r5]) - hH (keyL [9, 12, r2, r3, r4, r5]) +
      hV (keyT [9, 12, r2, r3, r4, r5]) - hV (keyB [9, 12, r2, r3, r4, r5]) + FzF zq [9, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_12 :
    ∀ r2, r2 < 64 → allowed (code3 9 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 12, r2, r3, r4, r5]) - hH (keyL [9, 12, r2, r3, r4, r5]) +
      hV (keyT [9, 12, r2, r3, r4, r5]) - hV (keyB [9, 12, r2, r3, r4, r5]) + FzF zq [9, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_12 = true := by decide +kernel
  simp only [chkB9_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 13, r2, r3, r4, r5]) - hH (keyL [9, 13, r2, r3, r4, r5]) +
      hV (keyT [9, 13, r2, r3, r4, r5]) - hV (keyB [9, 13, r2, r3, r4, r5]) + FzF zq [9, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_13 :
    ∀ r2, r2 < 64 → allowed (code3 9 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 13, r2, r3, r4, r5]) - hH (keyL [9, 13, r2, r3, r4, r5]) +
      hV (keyT [9, 13, r2, r3, r4, r5]) - hV (keyB [9, 13, r2, r3, r4, r5]) + FzF zq [9, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_13 = true := by decide +kernel
  simp only [chkB9_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 14, r2, r3, r4, r5]) - hH (keyL [9, 14, r2, r3, r4, r5]) +
      hV (keyT [9, 14, r2, r3, r4, r5]) - hV (keyB [9, 14, r2, r3, r4, r5]) + FzF zq [9, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_14 :
    ∀ r2, r2 < 64 → allowed (code3 9 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 14, r2, r3, r4, r5]) - hH (keyL [9, 14, r2, r3, r4, r5]) +
      hV (keyT [9, 14, r2, r3, r4, r5]) - hV (keyB [9, 14, r2, r3, r4, r5]) + FzF zq [9, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_14 = true := by decide +kernel
  simp only [chkB9_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 15, r2, r3, r4, r5]) - hH (keyL [9, 15, r2, r3, r4, r5]) +
      hV (keyT [9, 15, r2, r3, r4, r5]) - hV (keyB [9, 15, r2, r3, r4, r5]) + FzF zq [9, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_15 :
    ∀ r2, r2 < 64 → allowed (code3 9 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 15, r2, r3, r4, r5]) - hH (keyL [9, 15, r2, r3, r4, r5]) +
      hV (keyT [9, 15, r2, r3, r4, r5]) - hV (keyB [9, 15, r2, r3, r4, r5]) + FzF zq [9, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_15 = true := by decide +kernel
  simp only [chkB9_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 16, r2, r3, r4, r5]) - hH (keyL [9, 16, r2, r3, r4, r5]) +
      hV (keyT [9, 16, r2, r3, r4, r5]) - hV (keyB [9, 16, r2, r3, r4, r5]) + FzF zq [9, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_16 :
    ∀ r2, r2 < 64 → allowed (code3 9 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 16, r2, r3, r4, r5]) - hH (keyL [9, 16, r2, r3, r4, r5]) +
      hV (keyT [9, 16, r2, r3, r4, r5]) - hV (keyB [9, 16, r2, r3, r4, r5]) + FzF zq [9, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_16 = true := by decide +kernel
  simp only [chkB9_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 17, r2, r3, r4, r5]) - hH (keyL [9, 17, r2, r3, r4, r5]) +
      hV (keyT [9, 17, r2, r3, r4, r5]) - hV (keyB [9, 17, r2, r3, r4, r5]) + FzF zq [9, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_17 :
    ∀ r2, r2 < 64 → allowed (code3 9 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 17, r2, r3, r4, r5]) - hH (keyL [9, 17, r2, r3, r4, r5]) +
      hV (keyT [9, 17, r2, r3, r4, r5]) - hV (keyB [9, 17, r2, r3, r4, r5]) + FzF zq [9, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_17 = true := by decide +kernel
  simp only [chkB9_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 18, r2, r3, r4, r5]) - hH (keyL [9, 18, r2, r3, r4, r5]) +
      hV (keyT [9, 18, r2, r3, r4, r5]) - hV (keyB [9, 18, r2, r3, r4, r5]) + FzF zq [9, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_18 :
    ∀ r2, r2 < 64 → allowed (code3 9 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 18, r2, r3, r4, r5]) - hH (keyL [9, 18, r2, r3, r4, r5]) +
      hV (keyT [9, 18, r2, r3, r4, r5]) - hV (keyB [9, 18, r2, r3, r4, r5]) + FzF zq [9, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_18 = true := by decide +kernel
  simp only [chkB9_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 19, r2, r3, r4, r5]) - hH (keyL [9, 19, r2, r3, r4, r5]) +
      hV (keyT [9, 19, r2, r3, r4, r5]) - hV (keyB [9, 19, r2, r3, r4, r5]) + FzF zq [9, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_19 :
    ∀ r2, r2 < 64 → allowed (code3 9 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 19, r2, r3, r4, r5]) - hH (keyL [9, 19, r2, r3, r4, r5]) +
      hV (keyT [9, 19, r2, r3, r4, r5]) - hV (keyB [9, 19, r2, r3, r4, r5]) + FzF zq [9, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_19 = true := by decide +kernel
  simp only [chkB9_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 20, r2, r3, r4, r5]) - hH (keyL [9, 20, r2, r3, r4, r5]) +
      hV (keyT [9, 20, r2, r3, r4, r5]) - hV (keyB [9, 20, r2, r3, r4, r5]) + FzF zq [9, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_20 :
    ∀ r2, r2 < 64 → allowed (code3 9 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 20, r2, r3, r4, r5]) - hH (keyL [9, 20, r2, r3, r4, r5]) +
      hV (keyT [9, 20, r2, r3, r4, r5]) - hV (keyB [9, 20, r2, r3, r4, r5]) + FzF zq [9, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_20 = true := by decide +kernel
  simp only [chkB9_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 21, r2, r3, r4, r5]) - hH (keyL [9, 21, r2, r3, r4, r5]) +
      hV (keyT [9, 21, r2, r3, r4, r5]) - hV (keyB [9, 21, r2, r3, r4, r5]) + FzF zq [9, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_21 :
    ∀ r2, r2 < 64 → allowed (code3 9 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 21, r2, r3, r4, r5]) - hH (keyL [9, 21, r2, r3, r4, r5]) +
      hV (keyT [9, 21, r2, r3, r4, r5]) - hV (keyB [9, 21, r2, r3, r4, r5]) + FzF zq [9, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_21 = true := by decide +kernel
  simp only [chkB9_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 22, r2, r3, r4, r5]) - hH (keyL [9, 22, r2, r3, r4, r5]) +
      hV (keyT [9, 22, r2, r3, r4, r5]) - hV (keyB [9, 22, r2, r3, r4, r5]) + FzF zq [9, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_22 :
    ∀ r2, r2 < 64 → allowed (code3 9 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 22, r2, r3, r4, r5]) - hH (keyL [9, 22, r2, r3, r4, r5]) +
      hV (keyT [9, 22, r2, r3, r4, r5]) - hV (keyB [9, 22, r2, r3, r4, r5]) + FzF zq [9, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_22 = true := by decide +kernel
  simp only [chkB9_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 23, r2, r3, r4, r5]) - hH (keyL [9, 23, r2, r3, r4, r5]) +
      hV (keyT [9, 23, r2, r3, r4, r5]) - hV (keyB [9, 23, r2, r3, r4, r5]) + FzF zq [9, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_23 :
    ∀ r2, r2 < 64 → allowed (code3 9 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 23, r2, r3, r4, r5]) - hH (keyL [9, 23, r2, r3, r4, r5]) +
      hV (keyT [9, 23, r2, r3, r4, r5]) - hV (keyB [9, 23, r2, r3, r4, r5]) + FzF zq [9, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_23 = true := by decide +kernel
  simp only [chkB9_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 24, r2, r3, r4, r5]) - hH (keyL [9, 24, r2, r3, r4, r5]) +
      hV (keyT [9, 24, r2, r3, r4, r5]) - hV (keyB [9, 24, r2, r3, r4, r5]) + FzF zq [9, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_24 :
    ∀ r2, r2 < 64 → allowed (code3 9 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 24, r2, r3, r4, r5]) - hH (keyL [9, 24, r2, r3, r4, r5]) +
      hV (keyT [9, 24, r2, r3, r4, r5]) - hV (keyB [9, 24, r2, r3, r4, r5]) + FzF zq [9, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_24 = true := by decide +kernel
  simp only [chkB9_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 25, r2, r3, r4, r5]) - hH (keyL [9, 25, r2, r3, r4, r5]) +
      hV (keyT [9, 25, r2, r3, r4, r5]) - hV (keyB [9, 25, r2, r3, r4, r5]) + FzF zq [9, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_25 :
    ∀ r2, r2 < 64 → allowed (code3 9 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 25, r2, r3, r4, r5]) - hH (keyL [9, 25, r2, r3, r4, r5]) +
      hV (keyT [9, 25, r2, r3, r4, r5]) - hV (keyB [9, 25, r2, r3, r4, r5]) + FzF zq [9, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_25 = true := by decide +kernel
  simp only [chkB9_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 26, r2, r3, r4, r5]) - hH (keyL [9, 26, r2, r3, r4, r5]) +
      hV (keyT [9, 26, r2, r3, r4, r5]) - hV (keyB [9, 26, r2, r3, r4, r5]) + FzF zq [9, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_26 :
    ∀ r2, r2 < 64 → allowed (code3 9 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 26, r2, r3, r4, r5]) - hH (keyL [9, 26, r2, r3, r4, r5]) +
      hV (keyT [9, 26, r2, r3, r4, r5]) - hV (keyB [9, 26, r2, r3, r4, r5]) + FzF zq [9, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_26 = true := by decide +kernel
  simp only [chkB9_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 27, r2, r3, r4, r5]) - hH (keyL [9, 27, r2, r3, r4, r5]) +
      hV (keyT [9, 27, r2, r3, r4, r5]) - hV (keyB [9, 27, r2, r3, r4, r5]) + FzF zq [9, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_27 :
    ∀ r2, r2 < 64 → allowed (code3 9 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 27, r2, r3, r4, r5]) - hH (keyL [9, 27, r2, r3, r4, r5]) +
      hV (keyT [9, 27, r2, r3, r4, r5]) - hV (keyB [9, 27, r2, r3, r4, r5]) + FzF zq [9, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_27 = true := by decide +kernel
  simp only [chkB9_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 28, r2, r3, r4, r5]) - hH (keyL [9, 28, r2, r3, r4, r5]) +
      hV (keyT [9, 28, r2, r3, r4, r5]) - hV (keyB [9, 28, r2, r3, r4, r5]) + FzF zq [9, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_28 :
    ∀ r2, r2 < 64 → allowed (code3 9 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 28, r2, r3, r4, r5]) - hH (keyL [9, 28, r2, r3, r4, r5]) +
      hV (keyT [9, 28, r2, r3, r4, r5]) - hV (keyB [9, 28, r2, r3, r4, r5]) + FzF zq [9, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_28 = true := by decide +kernel
  simp only [chkB9_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 29, r2, r3, r4, r5]) - hH (keyL [9, 29, r2, r3, r4, r5]) +
      hV (keyT [9, 29, r2, r3, r4, r5]) - hV (keyB [9, 29, r2, r3, r4, r5]) + FzF zq [9, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_29 :
    ∀ r2, r2 < 64 → allowed (code3 9 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 29, r2, r3, r4, r5]) - hH (keyL [9, 29, r2, r3, r4, r5]) +
      hV (keyT [9, 29, r2, r3, r4, r5]) - hV (keyB [9, 29, r2, r3, r4, r5]) + FzF zq [9, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_29 = true := by decide +kernel
  simp only [chkB9_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 30, r2, r3, r4, r5]) - hH (keyL [9, 30, r2, r3, r4, r5]) +
      hV (keyT [9, 30, r2, r3, r4, r5]) - hV (keyB [9, 30, r2, r3, r4, r5]) + FzF zq [9, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_30 :
    ∀ r2, r2 < 64 → allowed (code3 9 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 30, r2, r3, r4, r5]) - hH (keyL [9, 30, r2, r3, r4, r5]) +
      hV (keyT [9, 30, r2, r3, r4, r5]) - hV (keyB [9, 30, r2, r3, r4, r5]) + FzF zq [9, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_30 = true := by decide +kernel
  simp only [chkB9_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 31, r2, r3, r4, r5]) - hH (keyL [9, 31, r2, r3, r4, r5]) +
      hV (keyT [9, 31, r2, r3, r4, r5]) - hV (keyB [9, 31, r2, r3, r4, r5]) + FzF zq [9, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_31 :
    ∀ r2, r2 < 64 → allowed (code3 9 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 31, r2, r3, r4, r5]) - hH (keyL [9, 31, r2, r3, r4, r5]) +
      hV (keyT [9, 31, r2, r3, r4, r5]) - hV (keyB [9, 31, r2, r3, r4, r5]) + FzF zq [9, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_31 = true := by decide +kernel
  simp only [chkB9_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 32, r2, r3, r4, r5]) - hH (keyL [9, 32, r2, r3, r4, r5]) +
      hV (keyT [9, 32, r2, r3, r4, r5]) - hV (keyB [9, 32, r2, r3, r4, r5]) + FzF zq [9, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_32 :
    ∀ r2, r2 < 64 → allowed (code3 9 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 32, r2, r3, r4, r5]) - hH (keyL [9, 32, r2, r3, r4, r5]) +
      hV (keyT [9, 32, r2, r3, r4, r5]) - hV (keyB [9, 32, r2, r3, r4, r5]) + FzF zq [9, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_32 = true := by decide +kernel
  simp only [chkB9_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 33, r2, r3, r4, r5]) - hH (keyL [9, 33, r2, r3, r4, r5]) +
      hV (keyT [9, 33, r2, r3, r4, r5]) - hV (keyB [9, 33, r2, r3, r4, r5]) + FzF zq [9, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_33 :
    ∀ r2, r2 < 64 → allowed (code3 9 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 33, r2, r3, r4, r5]) - hH (keyL [9, 33, r2, r3, r4, r5]) +
      hV (keyT [9, 33, r2, r3, r4, r5]) - hV (keyB [9, 33, r2, r3, r4, r5]) + FzF zq [9, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_33 = true := by decide +kernel
  simp only [chkB9_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 34, r2, r3, r4, r5]) - hH (keyL [9, 34, r2, r3, r4, r5]) +
      hV (keyT [9, 34, r2, r3, r4, r5]) - hV (keyB [9, 34, r2, r3, r4, r5]) + FzF zq [9, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_34 :
    ∀ r2, r2 < 64 → allowed (code3 9 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 34, r2, r3, r4, r5]) - hH (keyL [9, 34, r2, r3, r4, r5]) +
      hV (keyT [9, 34, r2, r3, r4, r5]) - hV (keyB [9, 34, r2, r3, r4, r5]) + FzF zq [9, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_34 = true := by decide +kernel
  simp only [chkB9_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 35, r2, r3, r4, r5]) - hH (keyL [9, 35, r2, r3, r4, r5]) +
      hV (keyT [9, 35, r2, r3, r4, r5]) - hV (keyB [9, 35, r2, r3, r4, r5]) + FzF zq [9, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_35 :
    ∀ r2, r2 < 64 → allowed (code3 9 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 35, r2, r3, r4, r5]) - hH (keyL [9, 35, r2, r3, r4, r5]) +
      hV (keyT [9, 35, r2, r3, r4, r5]) - hV (keyB [9, 35, r2, r3, r4, r5]) + FzF zq [9, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_35 = true := by decide +kernel
  simp only [chkB9_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 36, r2, r3, r4, r5]) - hH (keyL [9, 36, r2, r3, r4, r5]) +
      hV (keyT [9, 36, r2, r3, r4, r5]) - hV (keyB [9, 36, r2, r3, r4, r5]) + FzF zq [9, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_36 :
    ∀ r2, r2 < 64 → allowed (code3 9 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 36, r2, r3, r4, r5]) - hH (keyL [9, 36, r2, r3, r4, r5]) +
      hV (keyT [9, 36, r2, r3, r4, r5]) - hV (keyB [9, 36, r2, r3, r4, r5]) + FzF zq [9, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_36 = true := by decide +kernel
  simp only [chkB9_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 37, r2, r3, r4, r5]) - hH (keyL [9, 37, r2, r3, r4, r5]) +
      hV (keyT [9, 37, r2, r3, r4, r5]) - hV (keyB [9, 37, r2, r3, r4, r5]) + FzF zq [9, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_37 :
    ∀ r2, r2 < 64 → allowed (code3 9 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 37, r2, r3, r4, r5]) - hH (keyL [9, 37, r2, r3, r4, r5]) +
      hV (keyT [9, 37, r2, r3, r4, r5]) - hV (keyB [9, 37, r2, r3, r4, r5]) + FzF zq [9, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_37 = true := by decide +kernel
  simp only [chkB9_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 38, r2, r3, r4, r5]) - hH (keyL [9, 38, r2, r3, r4, r5]) +
      hV (keyT [9, 38, r2, r3, r4, r5]) - hV (keyB [9, 38, r2, r3, r4, r5]) + FzF zq [9, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_38 :
    ∀ r2, r2 < 64 → allowed (code3 9 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 38, r2, r3, r4, r5]) - hH (keyL [9, 38, r2, r3, r4, r5]) +
      hV (keyT [9, 38, r2, r3, r4, r5]) - hV (keyB [9, 38, r2, r3, r4, r5]) + FzF zq [9, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_38 = true := by decide +kernel
  simp only [chkB9_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 39, r2, r3, r4, r5]) - hH (keyL [9, 39, r2, r3, r4, r5]) +
      hV (keyT [9, 39, r2, r3, r4, r5]) - hV (keyB [9, 39, r2, r3, r4, r5]) + FzF zq [9, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_39 :
    ∀ r2, r2 < 64 → allowed (code3 9 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 39, r2, r3, r4, r5]) - hH (keyL [9, 39, r2, r3, r4, r5]) +
      hV (keyT [9, 39, r2, r3, r4, r5]) - hV (keyB [9, 39, r2, r3, r4, r5]) + FzF zq [9, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_39 = true := by decide +kernel
  simp only [chkB9_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 40, r2, r3, r4, r5]) - hH (keyL [9, 40, r2, r3, r4, r5]) +
      hV (keyT [9, 40, r2, r3, r4, r5]) - hV (keyB [9, 40, r2, r3, r4, r5]) + FzF zq [9, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_40 :
    ∀ r2, r2 < 64 → allowed (code3 9 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 40, r2, r3, r4, r5]) - hH (keyL [9, 40, r2, r3, r4, r5]) +
      hV (keyT [9, 40, r2, r3, r4, r5]) - hV (keyB [9, 40, r2, r3, r4, r5]) + FzF zq [9, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_40 = true := by decide +kernel
  simp only [chkB9_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 41, r2, r3, r4, r5]) - hH (keyL [9, 41, r2, r3, r4, r5]) +
      hV (keyT [9, 41, r2, r3, r4, r5]) - hV (keyB [9, 41, r2, r3, r4, r5]) + FzF zq [9, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_41 :
    ∀ r2, r2 < 64 → allowed (code3 9 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 41, r2, r3, r4, r5]) - hH (keyL [9, 41, r2, r3, r4, r5]) +
      hV (keyT [9, 41, r2, r3, r4, r5]) - hV (keyB [9, 41, r2, r3, r4, r5]) + FzF zq [9, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_41 = true := by decide +kernel
  simp only [chkB9_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 42, r2, r3, r4, r5]) - hH (keyL [9, 42, r2, r3, r4, r5]) +
      hV (keyT [9, 42, r2, r3, r4, r5]) - hV (keyB [9, 42, r2, r3, r4, r5]) + FzF zq [9, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_42 :
    ∀ r2, r2 < 64 → allowed (code3 9 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 42, r2, r3, r4, r5]) - hH (keyL [9, 42, r2, r3, r4, r5]) +
      hV (keyT [9, 42, r2, r3, r4, r5]) - hV (keyB [9, 42, r2, r3, r4, r5]) + FzF zq [9, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_42 = true := by decide +kernel
  simp only [chkB9_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 43, r2, r3, r4, r5]) - hH (keyL [9, 43, r2, r3, r4, r5]) +
      hV (keyT [9, 43, r2, r3, r4, r5]) - hV (keyB [9, 43, r2, r3, r4, r5]) + FzF zq [9, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_43 :
    ∀ r2, r2 < 64 → allowed (code3 9 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 43, r2, r3, r4, r5]) - hH (keyL [9, 43, r2, r3, r4, r5]) +
      hV (keyT [9, 43, r2, r3, r4, r5]) - hV (keyB [9, 43, r2, r3, r4, r5]) + FzF zq [9, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_43 = true := by decide +kernel
  simp only [chkB9_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 44, r2, r3, r4, r5]) - hH (keyL [9, 44, r2, r3, r4, r5]) +
      hV (keyT [9, 44, r2, r3, r4, r5]) - hV (keyB [9, 44, r2, r3, r4, r5]) + FzF zq [9, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_44 :
    ∀ r2, r2 < 64 → allowed (code3 9 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 44, r2, r3, r4, r5]) - hH (keyL [9, 44, r2, r3, r4, r5]) +
      hV (keyT [9, 44, r2, r3, r4, r5]) - hV (keyB [9, 44, r2, r3, r4, r5]) + FzF zq [9, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_44 = true := by decide +kernel
  simp only [chkB9_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 45, r2, r3, r4, r5]) - hH (keyL [9, 45, r2, r3, r4, r5]) +
      hV (keyT [9, 45, r2, r3, r4, r5]) - hV (keyB [9, 45, r2, r3, r4, r5]) + FzF zq [9, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_45 :
    ∀ r2, r2 < 64 → allowed (code3 9 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 45, r2, r3, r4, r5]) - hH (keyL [9, 45, r2, r3, r4, r5]) +
      hV (keyT [9, 45, r2, r3, r4, r5]) - hV (keyB [9, 45, r2, r3, r4, r5]) + FzF zq [9, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_45 = true := by decide +kernel
  simp only [chkB9_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 46, r2, r3, r4, r5]) - hH (keyL [9, 46, r2, r3, r4, r5]) +
      hV (keyT [9, 46, r2, r3, r4, r5]) - hV (keyB [9, 46, r2, r3, r4, r5]) + FzF zq [9, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_46 :
    ∀ r2, r2 < 64 → allowed (code3 9 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 46, r2, r3, r4, r5]) - hH (keyL [9, 46, r2, r3, r4, r5]) +
      hV (keyT [9, 46, r2, r3, r4, r5]) - hV (keyB [9, 46, r2, r3, r4, r5]) + FzF zq [9, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_46 = true := by decide +kernel
  simp only [chkB9_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 47, r2, r3, r4, r5]) - hH (keyL [9, 47, r2, r3, r4, r5]) +
      hV (keyT [9, 47, r2, r3, r4, r5]) - hV (keyB [9, 47, r2, r3, r4, r5]) + FzF zq [9, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_47 :
    ∀ r2, r2 < 64 → allowed (code3 9 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 47, r2, r3, r4, r5]) - hH (keyL [9, 47, r2, r3, r4, r5]) +
      hV (keyT [9, 47, r2, r3, r4, r5]) - hV (keyB [9, 47, r2, r3, r4, r5]) + FzF zq [9, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_47 = true := by decide +kernel
  simp only [chkB9_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 48, r2, r3, r4, r5]) - hH (keyL [9, 48, r2, r3, r4, r5]) +
      hV (keyT [9, 48, r2, r3, r4, r5]) - hV (keyB [9, 48, r2, r3, r4, r5]) + FzF zq [9, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_48 :
    ∀ r2, r2 < 64 → allowed (code3 9 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 48, r2, r3, r4, r5]) - hH (keyL [9, 48, r2, r3, r4, r5]) +
      hV (keyT [9, 48, r2, r3, r4, r5]) - hV (keyB [9, 48, r2, r3, r4, r5]) + FzF zq [9, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_48 = true := by decide +kernel
  simp only [chkB9_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 49, r2, r3, r4, r5]) - hH (keyL [9, 49, r2, r3, r4, r5]) +
      hV (keyT [9, 49, r2, r3, r4, r5]) - hV (keyB [9, 49, r2, r3, r4, r5]) + FzF zq [9, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_49 :
    ∀ r2, r2 < 64 → allowed (code3 9 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 49, r2, r3, r4, r5]) - hH (keyL [9, 49, r2, r3, r4, r5]) +
      hV (keyT [9, 49, r2, r3, r4, r5]) - hV (keyB [9, 49, r2, r3, r4, r5]) + FzF zq [9, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_49 = true := by decide +kernel
  simp only [chkB9_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 50, r2, r3, r4, r5]) - hH (keyL [9, 50, r2, r3, r4, r5]) +
      hV (keyT [9, 50, r2, r3, r4, r5]) - hV (keyB [9, 50, r2, r3, r4, r5]) + FzF zq [9, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_50 :
    ∀ r2, r2 < 64 → allowed (code3 9 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 50, r2, r3, r4, r5]) - hH (keyL [9, 50, r2, r3, r4, r5]) +
      hV (keyT [9, 50, r2, r3, r4, r5]) - hV (keyB [9, 50, r2, r3, r4, r5]) + FzF zq [9, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_50 = true := by decide +kernel
  simp only [chkB9_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 51, r2, r3, r4, r5]) - hH (keyL [9, 51, r2, r3, r4, r5]) +
      hV (keyT [9, 51, r2, r3, r4, r5]) - hV (keyB [9, 51, r2, r3, r4, r5]) + FzF zq [9, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_51 :
    ∀ r2, r2 < 64 → allowed (code3 9 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 51, r2, r3, r4, r5]) - hH (keyL [9, 51, r2, r3, r4, r5]) +
      hV (keyT [9, 51, r2, r3, r4, r5]) - hV (keyB [9, 51, r2, r3, r4, r5]) + FzF zq [9, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_51 = true := by decide +kernel
  simp only [chkB9_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 52, r2, r3, r4, r5]) - hH (keyL [9, 52, r2, r3, r4, r5]) +
      hV (keyT [9, 52, r2, r3, r4, r5]) - hV (keyB [9, 52, r2, r3, r4, r5]) + FzF zq [9, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_52 :
    ∀ r2, r2 < 64 → allowed (code3 9 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 52, r2, r3, r4, r5]) - hH (keyL [9, 52, r2, r3, r4, r5]) +
      hV (keyT [9, 52, r2, r3, r4, r5]) - hV (keyB [9, 52, r2, r3, r4, r5]) + FzF zq [9, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_52 = true := by decide +kernel
  simp only [chkB9_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 53, r2, r3, r4, r5]) - hH (keyL [9, 53, r2, r3, r4, r5]) +
      hV (keyT [9, 53, r2, r3, r4, r5]) - hV (keyB [9, 53, r2, r3, r4, r5]) + FzF zq [9, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_53 :
    ∀ r2, r2 < 64 → allowed (code3 9 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 53, r2, r3, r4, r5]) - hH (keyL [9, 53, r2, r3, r4, r5]) +
      hV (keyT [9, 53, r2, r3, r4, r5]) - hV (keyB [9, 53, r2, r3, r4, r5]) + FzF zq [9, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_53 = true := by decide +kernel
  simp only [chkB9_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 54, r2, r3, r4, r5]) - hH (keyL [9, 54, r2, r3, r4, r5]) +
      hV (keyT [9, 54, r2, r3, r4, r5]) - hV (keyB [9, 54, r2, r3, r4, r5]) + FzF zq [9, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_54 :
    ∀ r2, r2 < 64 → allowed (code3 9 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 54, r2, r3, r4, r5]) - hH (keyL [9, 54, r2, r3, r4, r5]) +
      hV (keyT [9, 54, r2, r3, r4, r5]) - hV (keyB [9, 54, r2, r3, r4, r5]) + FzF zq [9, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_54 = true := by decide +kernel
  simp only [chkB9_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 55, r2, r3, r4, r5]) - hH (keyL [9, 55, r2, r3, r4, r5]) +
      hV (keyT [9, 55, r2, r3, r4, r5]) - hV (keyB [9, 55, r2, r3, r4, r5]) + FzF zq [9, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_55 :
    ∀ r2, r2 < 64 → allowed (code3 9 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 55, r2, r3, r4, r5]) - hH (keyL [9, 55, r2, r3, r4, r5]) +
      hV (keyT [9, 55, r2, r3, r4, r5]) - hV (keyB [9, 55, r2, r3, r4, r5]) + FzF zq [9, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_55 = true := by decide +kernel
  simp only [chkB9_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 56, r2, r3, r4, r5]) - hH (keyL [9, 56, r2, r3, r4, r5]) +
      hV (keyT [9, 56, r2, r3, r4, r5]) - hV (keyB [9, 56, r2, r3, r4, r5]) + FzF zq [9, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_56 :
    ∀ r2, r2 < 64 → allowed (code3 9 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 56, r2, r3, r4, r5]) - hH (keyL [9, 56, r2, r3, r4, r5]) +
      hV (keyT [9, 56, r2, r3, r4, r5]) - hV (keyB [9, 56, r2, r3, r4, r5]) + FzF zq [9, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_56 = true := by decide +kernel
  simp only [chkB9_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 57, r2, r3, r4, r5]) - hH (keyL [9, 57, r2, r3, r4, r5]) +
      hV (keyT [9, 57, r2, r3, r4, r5]) - hV (keyB [9, 57, r2, r3, r4, r5]) + FzF zq [9, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_57 :
    ∀ r2, r2 < 64 → allowed (code3 9 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 57, r2, r3, r4, r5]) - hH (keyL [9, 57, r2, r3, r4, r5]) +
      hV (keyT [9, 57, r2, r3, r4, r5]) - hV (keyB [9, 57, r2, r3, r4, r5]) + FzF zq [9, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_57 = true := by decide +kernel
  simp only [chkB9_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 58, r2, r3, r4, r5]) - hH (keyL [9, 58, r2, r3, r4, r5]) +
      hV (keyT [9, 58, r2, r3, r4, r5]) - hV (keyB [9, 58, r2, r3, r4, r5]) + FzF zq [9, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_58 :
    ∀ r2, r2 < 64 → allowed (code3 9 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 58, r2, r3, r4, r5]) - hH (keyL [9, 58, r2, r3, r4, r5]) +
      hV (keyT [9, 58, r2, r3, r4, r5]) - hV (keyB [9, 58, r2, r3, r4, r5]) + FzF zq [9, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_58 = true := by decide +kernel
  simp only [chkB9_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 59, r2, r3, r4, r5]) - hH (keyL [9, 59, r2, r3, r4, r5]) +
      hV (keyT [9, 59, r2, r3, r4, r5]) - hV (keyB [9, 59, r2, r3, r4, r5]) + FzF zq [9, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_59 :
    ∀ r2, r2 < 64 → allowed (code3 9 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 59, r2, r3, r4, r5]) - hH (keyL [9, 59, r2, r3, r4, r5]) +
      hV (keyT [9, 59, r2, r3, r4, r5]) - hV (keyB [9, 59, r2, r3, r4, r5]) + FzF zq [9, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_59 = true := by decide +kernel
  simp only [chkB9_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 60, r2, r3, r4, r5]) - hH (keyL [9, 60, r2, r3, r4, r5]) +
      hV (keyT [9, 60, r2, r3, r4, r5]) - hV (keyB [9, 60, r2, r3, r4, r5]) + FzF zq [9, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_60 :
    ∀ r2, r2 < 64 → allowed (code3 9 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 60, r2, r3, r4, r5]) - hH (keyL [9, 60, r2, r3, r4, r5]) +
      hV (keyT [9, 60, r2, r3, r4, r5]) - hV (keyB [9, 60, r2, r3, r4, r5]) + FzF zq [9, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_60 = true := by decide +kernel
  simp only [chkB9_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 61, r2, r3, r4, r5]) - hH (keyL [9, 61, r2, r3, r4, r5]) +
      hV (keyT [9, 61, r2, r3, r4, r5]) - hV (keyB [9, 61, r2, r3, r4, r5]) + FzF zq [9, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_61 :
    ∀ r2, r2 < 64 → allowed (code3 9 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 61, r2, r3, r4, r5]) - hH (keyL [9, 61, r2, r3, r4, r5]) +
      hV (keyT [9, 61, r2, r3, r4, r5]) - hV (keyB [9, 61, r2, r3, r4, r5]) + FzF zq [9, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_61 = true := by decide +kernel
  simp only [chkB9_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 62, r2, r3, r4, r5]) - hH (keyL [9, 62, r2, r3, r4, r5]) +
      hV (keyT [9, 62, r2, r3, r4, r5]) - hV (keyB [9, 62, r2, r3, r4, r5]) + FzF zq [9, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_62 :
    ∀ r2, r2 < 64 → allowed (code3 9 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 62, r2, r3, r4, r5]) - hH (keyL [9, 62, r2, r3, r4, r5]) +
      hV (keyT [9, 62, r2, r3, r4, r5]) - hV (keyB [9, 62, r2, r3, r4, r5]) + FzF zq [9, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_62 = true := by decide +kernel
  simp only [chkB9_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB9_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 9 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [9, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 63, r2, r3, r4, r5]) - hH (keyL [9, 63, r2, r3, r4, r5]) +
      hV (keyT [9, 63, r2, r3, r4, r5]) - hV (keyB [9, 63, r2, r3, r4, r5]) + FzF zq [9, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk9_63 :
    ∀ r2, r2 < 64 → allowed (code3 9 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, 63, r2, r3, r4, r5]) - hH (keyL [9, 63, r2, r3, r4, r5]) +
      hV (keyT [9, 63, r2, r3, r4, r5]) - hV (keyB [9, 63, r2, r3, r4, r5]) + FzF zq [9, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB9_63 = true := by decide +kernel
  simp only [chkB9_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 9 satisfies the certificate inequality. -/
theorem chk9 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 9 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [9, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [9, r1, r2, r3, r4, r5]) - hH (keyL [9, r1, r2, r3, r4, r5]) +
      hV (keyT [9, r1, r2, r3, r4, r5]) - hV (keyB [9, r1, r2, r3, r4, r5]) + FzF zq [9, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk9_0
  · exact chk9_1
  · exact chk9_2
  · exact chk9_3
  · exact chk9_4
  · exact chk9_5
  · exact chk9_6
  · exact chk9_7
  · exact chk9_8
  · exact chk9_9
  · exact chk9_10
  · exact chk9_11
  · exact chk9_12
  · exact chk9_13
  · exact chk9_14
  · exact chk9_15
  · exact chk9_16
  · exact chk9_17
  · exact chk9_18
  · exact chk9_19
  · exact chk9_20
  · exact chk9_21
  · exact chk9_22
  · exact chk9_23
  · exact chk9_24
  · exact chk9_25
  · exact chk9_26
  · exact chk9_27
  · exact chk9_28
  · exact chk9_29
  · exact chk9_30
  · exact chk9_31
  · exact chk9_32
  · exact chk9_33
  · exact chk9_34
  · exact chk9_35
  · exact chk9_36
  · exact chk9_37
  · exact chk9_38
  · exact chk9_39
  · exact chk9_40
  · exact chk9_41
  · exact chk9_42
  · exact chk9_43
  · exact chk9_44
  · exact chk9_45
  · exact chk9_46
  · exact chk9_47
  · exact chk9_48
  · exact chk9_49
  · exact chk9_50
  · exact chk9_51
  · exact chk9_52
  · exact chk9_53
  · exact chk9_54
  · exact chk9_55
  · exact chk9_56
  · exact chk9_57
  · exact chk9_58
  · exact chk9_59
  · exact chk9_60
  · exact chk9_61
  · exact chk9_62
  · exact chk9_63

end ThinCoupled.Proto6
