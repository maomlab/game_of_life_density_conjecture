import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB21_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 0, r2, r3, r4, r5]) - hH (keyL [21, 0, r2, r3, r4, r5]) +
      hV (keyT [21, 0, r2, r3, r4, r5]) - hV (keyB [21, 0, r2, r3, r4, r5]) + FzF zq [21, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_0 :
    ∀ r2, r2 < 64 → allowed (code3 21 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 0, r2, r3, r4, r5]) - hH (keyL [21, 0, r2, r3, r4, r5]) +
      hV (keyT [21, 0, r2, r3, r4, r5]) - hV (keyB [21, 0, r2, r3, r4, r5]) + FzF zq [21, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_0 = true := by decide +kernel
  simp only [chkB21_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 1, r2, r3, r4, r5]) - hH (keyL [21, 1, r2, r3, r4, r5]) +
      hV (keyT [21, 1, r2, r3, r4, r5]) - hV (keyB [21, 1, r2, r3, r4, r5]) + FzF zq [21, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_1 :
    ∀ r2, r2 < 64 → allowed (code3 21 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 1, r2, r3, r4, r5]) - hH (keyL [21, 1, r2, r3, r4, r5]) +
      hV (keyT [21, 1, r2, r3, r4, r5]) - hV (keyB [21, 1, r2, r3, r4, r5]) + FzF zq [21, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_1 = true := by decide +kernel
  simp only [chkB21_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 2, r2, r3, r4, r5]) - hH (keyL [21, 2, r2, r3, r4, r5]) +
      hV (keyT [21, 2, r2, r3, r4, r5]) - hV (keyB [21, 2, r2, r3, r4, r5]) + FzF zq [21, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_2 :
    ∀ r2, r2 < 64 → allowed (code3 21 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 2, r2, r3, r4, r5]) - hH (keyL [21, 2, r2, r3, r4, r5]) +
      hV (keyT [21, 2, r2, r3, r4, r5]) - hV (keyB [21, 2, r2, r3, r4, r5]) + FzF zq [21, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_2 = true := by decide +kernel
  simp only [chkB21_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 3, r2, r3, r4, r5]) - hH (keyL [21, 3, r2, r3, r4, r5]) +
      hV (keyT [21, 3, r2, r3, r4, r5]) - hV (keyB [21, 3, r2, r3, r4, r5]) + FzF zq [21, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_3 :
    ∀ r2, r2 < 64 → allowed (code3 21 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 3, r2, r3, r4, r5]) - hH (keyL [21, 3, r2, r3, r4, r5]) +
      hV (keyT [21, 3, r2, r3, r4, r5]) - hV (keyB [21, 3, r2, r3, r4, r5]) + FzF zq [21, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_3 = true := by decide +kernel
  simp only [chkB21_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 4, r2, r3, r4, r5]) - hH (keyL [21, 4, r2, r3, r4, r5]) +
      hV (keyT [21, 4, r2, r3, r4, r5]) - hV (keyB [21, 4, r2, r3, r4, r5]) + FzF zq [21, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_4 :
    ∀ r2, r2 < 64 → allowed (code3 21 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 4, r2, r3, r4, r5]) - hH (keyL [21, 4, r2, r3, r4, r5]) +
      hV (keyT [21, 4, r2, r3, r4, r5]) - hV (keyB [21, 4, r2, r3, r4, r5]) + FzF zq [21, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_4 = true := by decide +kernel
  simp only [chkB21_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 5, r2, r3, r4, r5]) - hH (keyL [21, 5, r2, r3, r4, r5]) +
      hV (keyT [21, 5, r2, r3, r4, r5]) - hV (keyB [21, 5, r2, r3, r4, r5]) + FzF zq [21, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_5 :
    ∀ r2, r2 < 64 → allowed (code3 21 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 5, r2, r3, r4, r5]) - hH (keyL [21, 5, r2, r3, r4, r5]) +
      hV (keyT [21, 5, r2, r3, r4, r5]) - hV (keyB [21, 5, r2, r3, r4, r5]) + FzF zq [21, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_5 = true := by decide +kernel
  simp only [chkB21_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 6, r2, r3, r4, r5]) - hH (keyL [21, 6, r2, r3, r4, r5]) +
      hV (keyT [21, 6, r2, r3, r4, r5]) - hV (keyB [21, 6, r2, r3, r4, r5]) + FzF zq [21, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_6 :
    ∀ r2, r2 < 64 → allowed (code3 21 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 6, r2, r3, r4, r5]) - hH (keyL [21, 6, r2, r3, r4, r5]) +
      hV (keyT [21, 6, r2, r3, r4, r5]) - hV (keyB [21, 6, r2, r3, r4, r5]) + FzF zq [21, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_6 = true := by decide +kernel
  simp only [chkB21_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 7, r2, r3, r4, r5]) - hH (keyL [21, 7, r2, r3, r4, r5]) +
      hV (keyT [21, 7, r2, r3, r4, r5]) - hV (keyB [21, 7, r2, r3, r4, r5]) + FzF zq [21, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_7 :
    ∀ r2, r2 < 64 → allowed (code3 21 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 7, r2, r3, r4, r5]) - hH (keyL [21, 7, r2, r3, r4, r5]) +
      hV (keyT [21, 7, r2, r3, r4, r5]) - hV (keyB [21, 7, r2, r3, r4, r5]) + FzF zq [21, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_7 = true := by decide +kernel
  simp only [chkB21_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 8, r2, r3, r4, r5]) - hH (keyL [21, 8, r2, r3, r4, r5]) +
      hV (keyT [21, 8, r2, r3, r4, r5]) - hV (keyB [21, 8, r2, r3, r4, r5]) + FzF zq [21, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_8 :
    ∀ r2, r2 < 64 → allowed (code3 21 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 8, r2, r3, r4, r5]) - hH (keyL [21, 8, r2, r3, r4, r5]) +
      hV (keyT [21, 8, r2, r3, r4, r5]) - hV (keyB [21, 8, r2, r3, r4, r5]) + FzF zq [21, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_8 = true := by decide +kernel
  simp only [chkB21_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 9, r2, r3, r4, r5]) - hH (keyL [21, 9, r2, r3, r4, r5]) +
      hV (keyT [21, 9, r2, r3, r4, r5]) - hV (keyB [21, 9, r2, r3, r4, r5]) + FzF zq [21, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_9 :
    ∀ r2, r2 < 64 → allowed (code3 21 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 9, r2, r3, r4, r5]) - hH (keyL [21, 9, r2, r3, r4, r5]) +
      hV (keyT [21, 9, r2, r3, r4, r5]) - hV (keyB [21, 9, r2, r3, r4, r5]) + FzF zq [21, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_9 = true := by decide +kernel
  simp only [chkB21_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 10, r2, r3, r4, r5]) - hH (keyL [21, 10, r2, r3, r4, r5]) +
      hV (keyT [21, 10, r2, r3, r4, r5]) - hV (keyB [21, 10, r2, r3, r4, r5]) + FzF zq [21, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_10 :
    ∀ r2, r2 < 64 → allowed (code3 21 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 10, r2, r3, r4, r5]) - hH (keyL [21, 10, r2, r3, r4, r5]) +
      hV (keyT [21, 10, r2, r3, r4, r5]) - hV (keyB [21, 10, r2, r3, r4, r5]) + FzF zq [21, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_10 = true := by decide +kernel
  simp only [chkB21_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 11, r2, r3, r4, r5]) - hH (keyL [21, 11, r2, r3, r4, r5]) +
      hV (keyT [21, 11, r2, r3, r4, r5]) - hV (keyB [21, 11, r2, r3, r4, r5]) + FzF zq [21, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_11 :
    ∀ r2, r2 < 64 → allowed (code3 21 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 11, r2, r3, r4, r5]) - hH (keyL [21, 11, r2, r3, r4, r5]) +
      hV (keyT [21, 11, r2, r3, r4, r5]) - hV (keyB [21, 11, r2, r3, r4, r5]) + FzF zq [21, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_11 = true := by decide +kernel
  simp only [chkB21_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 12, r2, r3, r4, r5]) - hH (keyL [21, 12, r2, r3, r4, r5]) +
      hV (keyT [21, 12, r2, r3, r4, r5]) - hV (keyB [21, 12, r2, r3, r4, r5]) + FzF zq [21, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_12 :
    ∀ r2, r2 < 64 → allowed (code3 21 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 12, r2, r3, r4, r5]) - hH (keyL [21, 12, r2, r3, r4, r5]) +
      hV (keyT [21, 12, r2, r3, r4, r5]) - hV (keyB [21, 12, r2, r3, r4, r5]) + FzF zq [21, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_12 = true := by decide +kernel
  simp only [chkB21_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 13, r2, r3, r4, r5]) - hH (keyL [21, 13, r2, r3, r4, r5]) +
      hV (keyT [21, 13, r2, r3, r4, r5]) - hV (keyB [21, 13, r2, r3, r4, r5]) + FzF zq [21, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_13 :
    ∀ r2, r2 < 64 → allowed (code3 21 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 13, r2, r3, r4, r5]) - hH (keyL [21, 13, r2, r3, r4, r5]) +
      hV (keyT [21, 13, r2, r3, r4, r5]) - hV (keyB [21, 13, r2, r3, r4, r5]) + FzF zq [21, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_13 = true := by decide +kernel
  simp only [chkB21_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 14, r2, r3, r4, r5]) - hH (keyL [21, 14, r2, r3, r4, r5]) +
      hV (keyT [21, 14, r2, r3, r4, r5]) - hV (keyB [21, 14, r2, r3, r4, r5]) + FzF zq [21, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_14 :
    ∀ r2, r2 < 64 → allowed (code3 21 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 14, r2, r3, r4, r5]) - hH (keyL [21, 14, r2, r3, r4, r5]) +
      hV (keyT [21, 14, r2, r3, r4, r5]) - hV (keyB [21, 14, r2, r3, r4, r5]) + FzF zq [21, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_14 = true := by decide +kernel
  simp only [chkB21_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 15, r2, r3, r4, r5]) - hH (keyL [21, 15, r2, r3, r4, r5]) +
      hV (keyT [21, 15, r2, r3, r4, r5]) - hV (keyB [21, 15, r2, r3, r4, r5]) + FzF zq [21, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_15 :
    ∀ r2, r2 < 64 → allowed (code3 21 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 15, r2, r3, r4, r5]) - hH (keyL [21, 15, r2, r3, r4, r5]) +
      hV (keyT [21, 15, r2, r3, r4, r5]) - hV (keyB [21, 15, r2, r3, r4, r5]) + FzF zq [21, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_15 = true := by decide +kernel
  simp only [chkB21_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 16, r2, r3, r4, r5]) - hH (keyL [21, 16, r2, r3, r4, r5]) +
      hV (keyT [21, 16, r2, r3, r4, r5]) - hV (keyB [21, 16, r2, r3, r4, r5]) + FzF zq [21, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_16 :
    ∀ r2, r2 < 64 → allowed (code3 21 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 16, r2, r3, r4, r5]) - hH (keyL [21, 16, r2, r3, r4, r5]) +
      hV (keyT [21, 16, r2, r3, r4, r5]) - hV (keyB [21, 16, r2, r3, r4, r5]) + FzF zq [21, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_16 = true := by decide +kernel
  simp only [chkB21_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 17, r2, r3, r4, r5]) - hH (keyL [21, 17, r2, r3, r4, r5]) +
      hV (keyT [21, 17, r2, r3, r4, r5]) - hV (keyB [21, 17, r2, r3, r4, r5]) + FzF zq [21, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_17 :
    ∀ r2, r2 < 64 → allowed (code3 21 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 17, r2, r3, r4, r5]) - hH (keyL [21, 17, r2, r3, r4, r5]) +
      hV (keyT [21, 17, r2, r3, r4, r5]) - hV (keyB [21, 17, r2, r3, r4, r5]) + FzF zq [21, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_17 = true := by decide +kernel
  simp only [chkB21_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 18, r2, r3, r4, r5]) - hH (keyL [21, 18, r2, r3, r4, r5]) +
      hV (keyT [21, 18, r2, r3, r4, r5]) - hV (keyB [21, 18, r2, r3, r4, r5]) + FzF zq [21, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_18 :
    ∀ r2, r2 < 64 → allowed (code3 21 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 18, r2, r3, r4, r5]) - hH (keyL [21, 18, r2, r3, r4, r5]) +
      hV (keyT [21, 18, r2, r3, r4, r5]) - hV (keyB [21, 18, r2, r3, r4, r5]) + FzF zq [21, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_18 = true := by decide +kernel
  simp only [chkB21_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 19, r2, r3, r4, r5]) - hH (keyL [21, 19, r2, r3, r4, r5]) +
      hV (keyT [21, 19, r2, r3, r4, r5]) - hV (keyB [21, 19, r2, r3, r4, r5]) + FzF zq [21, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_19 :
    ∀ r2, r2 < 64 → allowed (code3 21 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 19, r2, r3, r4, r5]) - hH (keyL [21, 19, r2, r3, r4, r5]) +
      hV (keyT [21, 19, r2, r3, r4, r5]) - hV (keyB [21, 19, r2, r3, r4, r5]) + FzF zq [21, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_19 = true := by decide +kernel
  simp only [chkB21_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 20, r2, r3, r4, r5]) - hH (keyL [21, 20, r2, r3, r4, r5]) +
      hV (keyT [21, 20, r2, r3, r4, r5]) - hV (keyB [21, 20, r2, r3, r4, r5]) + FzF zq [21, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_20 :
    ∀ r2, r2 < 64 → allowed (code3 21 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 20, r2, r3, r4, r5]) - hH (keyL [21, 20, r2, r3, r4, r5]) +
      hV (keyT [21, 20, r2, r3, r4, r5]) - hV (keyB [21, 20, r2, r3, r4, r5]) + FzF zq [21, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_20 = true := by decide +kernel
  simp only [chkB21_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 21, r2, r3, r4, r5]) - hH (keyL [21, 21, r2, r3, r4, r5]) +
      hV (keyT [21, 21, r2, r3, r4, r5]) - hV (keyB [21, 21, r2, r3, r4, r5]) + FzF zq [21, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_21 :
    ∀ r2, r2 < 64 → allowed (code3 21 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 21, r2, r3, r4, r5]) - hH (keyL [21, 21, r2, r3, r4, r5]) +
      hV (keyT [21, 21, r2, r3, r4, r5]) - hV (keyB [21, 21, r2, r3, r4, r5]) + FzF zq [21, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_21 = true := by decide +kernel
  simp only [chkB21_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 22, r2, r3, r4, r5]) - hH (keyL [21, 22, r2, r3, r4, r5]) +
      hV (keyT [21, 22, r2, r3, r4, r5]) - hV (keyB [21, 22, r2, r3, r4, r5]) + FzF zq [21, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_22 :
    ∀ r2, r2 < 64 → allowed (code3 21 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 22, r2, r3, r4, r5]) - hH (keyL [21, 22, r2, r3, r4, r5]) +
      hV (keyT [21, 22, r2, r3, r4, r5]) - hV (keyB [21, 22, r2, r3, r4, r5]) + FzF zq [21, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_22 = true := by decide +kernel
  simp only [chkB21_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 23, r2, r3, r4, r5]) - hH (keyL [21, 23, r2, r3, r4, r5]) +
      hV (keyT [21, 23, r2, r3, r4, r5]) - hV (keyB [21, 23, r2, r3, r4, r5]) + FzF zq [21, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_23 :
    ∀ r2, r2 < 64 → allowed (code3 21 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 23, r2, r3, r4, r5]) - hH (keyL [21, 23, r2, r3, r4, r5]) +
      hV (keyT [21, 23, r2, r3, r4, r5]) - hV (keyB [21, 23, r2, r3, r4, r5]) + FzF zq [21, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_23 = true := by decide +kernel
  simp only [chkB21_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 24, r2, r3, r4, r5]) - hH (keyL [21, 24, r2, r3, r4, r5]) +
      hV (keyT [21, 24, r2, r3, r4, r5]) - hV (keyB [21, 24, r2, r3, r4, r5]) + FzF zq [21, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_24 :
    ∀ r2, r2 < 64 → allowed (code3 21 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 24, r2, r3, r4, r5]) - hH (keyL [21, 24, r2, r3, r4, r5]) +
      hV (keyT [21, 24, r2, r3, r4, r5]) - hV (keyB [21, 24, r2, r3, r4, r5]) + FzF zq [21, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_24 = true := by decide +kernel
  simp only [chkB21_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 25, r2, r3, r4, r5]) - hH (keyL [21, 25, r2, r3, r4, r5]) +
      hV (keyT [21, 25, r2, r3, r4, r5]) - hV (keyB [21, 25, r2, r3, r4, r5]) + FzF zq [21, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_25 :
    ∀ r2, r2 < 64 → allowed (code3 21 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 25, r2, r3, r4, r5]) - hH (keyL [21, 25, r2, r3, r4, r5]) +
      hV (keyT [21, 25, r2, r3, r4, r5]) - hV (keyB [21, 25, r2, r3, r4, r5]) + FzF zq [21, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_25 = true := by decide +kernel
  simp only [chkB21_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 26, r2, r3, r4, r5]) - hH (keyL [21, 26, r2, r3, r4, r5]) +
      hV (keyT [21, 26, r2, r3, r4, r5]) - hV (keyB [21, 26, r2, r3, r4, r5]) + FzF zq [21, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_26 :
    ∀ r2, r2 < 64 → allowed (code3 21 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 26, r2, r3, r4, r5]) - hH (keyL [21, 26, r2, r3, r4, r5]) +
      hV (keyT [21, 26, r2, r3, r4, r5]) - hV (keyB [21, 26, r2, r3, r4, r5]) + FzF zq [21, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_26 = true := by decide +kernel
  simp only [chkB21_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 27, r2, r3, r4, r5]) - hH (keyL [21, 27, r2, r3, r4, r5]) +
      hV (keyT [21, 27, r2, r3, r4, r5]) - hV (keyB [21, 27, r2, r3, r4, r5]) + FzF zq [21, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_27 :
    ∀ r2, r2 < 64 → allowed (code3 21 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 27, r2, r3, r4, r5]) - hH (keyL [21, 27, r2, r3, r4, r5]) +
      hV (keyT [21, 27, r2, r3, r4, r5]) - hV (keyB [21, 27, r2, r3, r4, r5]) + FzF zq [21, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_27 = true := by decide +kernel
  simp only [chkB21_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 28, r2, r3, r4, r5]) - hH (keyL [21, 28, r2, r3, r4, r5]) +
      hV (keyT [21, 28, r2, r3, r4, r5]) - hV (keyB [21, 28, r2, r3, r4, r5]) + FzF zq [21, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_28 :
    ∀ r2, r2 < 64 → allowed (code3 21 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 28, r2, r3, r4, r5]) - hH (keyL [21, 28, r2, r3, r4, r5]) +
      hV (keyT [21, 28, r2, r3, r4, r5]) - hV (keyB [21, 28, r2, r3, r4, r5]) + FzF zq [21, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_28 = true := by decide +kernel
  simp only [chkB21_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 29, r2, r3, r4, r5]) - hH (keyL [21, 29, r2, r3, r4, r5]) +
      hV (keyT [21, 29, r2, r3, r4, r5]) - hV (keyB [21, 29, r2, r3, r4, r5]) + FzF zq [21, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_29 :
    ∀ r2, r2 < 64 → allowed (code3 21 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 29, r2, r3, r4, r5]) - hH (keyL [21, 29, r2, r3, r4, r5]) +
      hV (keyT [21, 29, r2, r3, r4, r5]) - hV (keyB [21, 29, r2, r3, r4, r5]) + FzF zq [21, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_29 = true := by decide +kernel
  simp only [chkB21_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 30, r2, r3, r4, r5]) - hH (keyL [21, 30, r2, r3, r4, r5]) +
      hV (keyT [21, 30, r2, r3, r4, r5]) - hV (keyB [21, 30, r2, r3, r4, r5]) + FzF zq [21, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_30 :
    ∀ r2, r2 < 64 → allowed (code3 21 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 30, r2, r3, r4, r5]) - hH (keyL [21, 30, r2, r3, r4, r5]) +
      hV (keyT [21, 30, r2, r3, r4, r5]) - hV (keyB [21, 30, r2, r3, r4, r5]) + FzF zq [21, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_30 = true := by decide +kernel
  simp only [chkB21_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 31, r2, r3, r4, r5]) - hH (keyL [21, 31, r2, r3, r4, r5]) +
      hV (keyT [21, 31, r2, r3, r4, r5]) - hV (keyB [21, 31, r2, r3, r4, r5]) + FzF zq [21, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_31 :
    ∀ r2, r2 < 64 → allowed (code3 21 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 31, r2, r3, r4, r5]) - hH (keyL [21, 31, r2, r3, r4, r5]) +
      hV (keyT [21, 31, r2, r3, r4, r5]) - hV (keyB [21, 31, r2, r3, r4, r5]) + FzF zq [21, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_31 = true := by decide +kernel
  simp only [chkB21_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 32, r2, r3, r4, r5]) - hH (keyL [21, 32, r2, r3, r4, r5]) +
      hV (keyT [21, 32, r2, r3, r4, r5]) - hV (keyB [21, 32, r2, r3, r4, r5]) + FzF zq [21, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_32 :
    ∀ r2, r2 < 64 → allowed (code3 21 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 32, r2, r3, r4, r5]) - hH (keyL [21, 32, r2, r3, r4, r5]) +
      hV (keyT [21, 32, r2, r3, r4, r5]) - hV (keyB [21, 32, r2, r3, r4, r5]) + FzF zq [21, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_32 = true := by decide +kernel
  simp only [chkB21_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 33, r2, r3, r4, r5]) - hH (keyL [21, 33, r2, r3, r4, r5]) +
      hV (keyT [21, 33, r2, r3, r4, r5]) - hV (keyB [21, 33, r2, r3, r4, r5]) + FzF zq [21, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_33 :
    ∀ r2, r2 < 64 → allowed (code3 21 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 33, r2, r3, r4, r5]) - hH (keyL [21, 33, r2, r3, r4, r5]) +
      hV (keyT [21, 33, r2, r3, r4, r5]) - hV (keyB [21, 33, r2, r3, r4, r5]) + FzF zq [21, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_33 = true := by decide +kernel
  simp only [chkB21_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 34, r2, r3, r4, r5]) - hH (keyL [21, 34, r2, r3, r4, r5]) +
      hV (keyT [21, 34, r2, r3, r4, r5]) - hV (keyB [21, 34, r2, r3, r4, r5]) + FzF zq [21, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_34 :
    ∀ r2, r2 < 64 → allowed (code3 21 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 34, r2, r3, r4, r5]) - hH (keyL [21, 34, r2, r3, r4, r5]) +
      hV (keyT [21, 34, r2, r3, r4, r5]) - hV (keyB [21, 34, r2, r3, r4, r5]) + FzF zq [21, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_34 = true := by decide +kernel
  simp only [chkB21_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 35, r2, r3, r4, r5]) - hH (keyL [21, 35, r2, r3, r4, r5]) +
      hV (keyT [21, 35, r2, r3, r4, r5]) - hV (keyB [21, 35, r2, r3, r4, r5]) + FzF zq [21, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_35 :
    ∀ r2, r2 < 64 → allowed (code3 21 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 35, r2, r3, r4, r5]) - hH (keyL [21, 35, r2, r3, r4, r5]) +
      hV (keyT [21, 35, r2, r3, r4, r5]) - hV (keyB [21, 35, r2, r3, r4, r5]) + FzF zq [21, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_35 = true := by decide +kernel
  simp only [chkB21_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 36, r2, r3, r4, r5]) - hH (keyL [21, 36, r2, r3, r4, r5]) +
      hV (keyT [21, 36, r2, r3, r4, r5]) - hV (keyB [21, 36, r2, r3, r4, r5]) + FzF zq [21, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_36 :
    ∀ r2, r2 < 64 → allowed (code3 21 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 36, r2, r3, r4, r5]) - hH (keyL [21, 36, r2, r3, r4, r5]) +
      hV (keyT [21, 36, r2, r3, r4, r5]) - hV (keyB [21, 36, r2, r3, r4, r5]) + FzF zq [21, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_36 = true := by decide +kernel
  simp only [chkB21_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 37, r2, r3, r4, r5]) - hH (keyL [21, 37, r2, r3, r4, r5]) +
      hV (keyT [21, 37, r2, r3, r4, r5]) - hV (keyB [21, 37, r2, r3, r4, r5]) + FzF zq [21, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_37 :
    ∀ r2, r2 < 64 → allowed (code3 21 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 37, r2, r3, r4, r5]) - hH (keyL [21, 37, r2, r3, r4, r5]) +
      hV (keyT [21, 37, r2, r3, r4, r5]) - hV (keyB [21, 37, r2, r3, r4, r5]) + FzF zq [21, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_37 = true := by decide +kernel
  simp only [chkB21_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 38, r2, r3, r4, r5]) - hH (keyL [21, 38, r2, r3, r4, r5]) +
      hV (keyT [21, 38, r2, r3, r4, r5]) - hV (keyB [21, 38, r2, r3, r4, r5]) + FzF zq [21, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_38 :
    ∀ r2, r2 < 64 → allowed (code3 21 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 38, r2, r3, r4, r5]) - hH (keyL [21, 38, r2, r3, r4, r5]) +
      hV (keyT [21, 38, r2, r3, r4, r5]) - hV (keyB [21, 38, r2, r3, r4, r5]) + FzF zq [21, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_38 = true := by decide +kernel
  simp only [chkB21_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 39, r2, r3, r4, r5]) - hH (keyL [21, 39, r2, r3, r4, r5]) +
      hV (keyT [21, 39, r2, r3, r4, r5]) - hV (keyB [21, 39, r2, r3, r4, r5]) + FzF zq [21, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_39 :
    ∀ r2, r2 < 64 → allowed (code3 21 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 39, r2, r3, r4, r5]) - hH (keyL [21, 39, r2, r3, r4, r5]) +
      hV (keyT [21, 39, r2, r3, r4, r5]) - hV (keyB [21, 39, r2, r3, r4, r5]) + FzF zq [21, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_39 = true := by decide +kernel
  simp only [chkB21_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 40, r2, r3, r4, r5]) - hH (keyL [21, 40, r2, r3, r4, r5]) +
      hV (keyT [21, 40, r2, r3, r4, r5]) - hV (keyB [21, 40, r2, r3, r4, r5]) + FzF zq [21, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_40 :
    ∀ r2, r2 < 64 → allowed (code3 21 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 40, r2, r3, r4, r5]) - hH (keyL [21, 40, r2, r3, r4, r5]) +
      hV (keyT [21, 40, r2, r3, r4, r5]) - hV (keyB [21, 40, r2, r3, r4, r5]) + FzF zq [21, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_40 = true := by decide +kernel
  simp only [chkB21_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 41, r2, r3, r4, r5]) - hH (keyL [21, 41, r2, r3, r4, r5]) +
      hV (keyT [21, 41, r2, r3, r4, r5]) - hV (keyB [21, 41, r2, r3, r4, r5]) + FzF zq [21, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_41 :
    ∀ r2, r2 < 64 → allowed (code3 21 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 41, r2, r3, r4, r5]) - hH (keyL [21, 41, r2, r3, r4, r5]) +
      hV (keyT [21, 41, r2, r3, r4, r5]) - hV (keyB [21, 41, r2, r3, r4, r5]) + FzF zq [21, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_41 = true := by decide +kernel
  simp only [chkB21_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 42, r2, r3, r4, r5]) - hH (keyL [21, 42, r2, r3, r4, r5]) +
      hV (keyT [21, 42, r2, r3, r4, r5]) - hV (keyB [21, 42, r2, r3, r4, r5]) + FzF zq [21, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_42 :
    ∀ r2, r2 < 64 → allowed (code3 21 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 42, r2, r3, r4, r5]) - hH (keyL [21, 42, r2, r3, r4, r5]) +
      hV (keyT [21, 42, r2, r3, r4, r5]) - hV (keyB [21, 42, r2, r3, r4, r5]) + FzF zq [21, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_42 = true := by decide +kernel
  simp only [chkB21_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 43, r2, r3, r4, r5]) - hH (keyL [21, 43, r2, r3, r4, r5]) +
      hV (keyT [21, 43, r2, r3, r4, r5]) - hV (keyB [21, 43, r2, r3, r4, r5]) + FzF zq [21, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_43 :
    ∀ r2, r2 < 64 → allowed (code3 21 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 43, r2, r3, r4, r5]) - hH (keyL [21, 43, r2, r3, r4, r5]) +
      hV (keyT [21, 43, r2, r3, r4, r5]) - hV (keyB [21, 43, r2, r3, r4, r5]) + FzF zq [21, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_43 = true := by decide +kernel
  simp only [chkB21_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 44, r2, r3, r4, r5]) - hH (keyL [21, 44, r2, r3, r4, r5]) +
      hV (keyT [21, 44, r2, r3, r4, r5]) - hV (keyB [21, 44, r2, r3, r4, r5]) + FzF zq [21, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_44 :
    ∀ r2, r2 < 64 → allowed (code3 21 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 44, r2, r3, r4, r5]) - hH (keyL [21, 44, r2, r3, r4, r5]) +
      hV (keyT [21, 44, r2, r3, r4, r5]) - hV (keyB [21, 44, r2, r3, r4, r5]) + FzF zq [21, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_44 = true := by decide +kernel
  simp only [chkB21_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 45, r2, r3, r4, r5]) - hH (keyL [21, 45, r2, r3, r4, r5]) +
      hV (keyT [21, 45, r2, r3, r4, r5]) - hV (keyB [21, 45, r2, r3, r4, r5]) + FzF zq [21, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_45 :
    ∀ r2, r2 < 64 → allowed (code3 21 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 45, r2, r3, r4, r5]) - hH (keyL [21, 45, r2, r3, r4, r5]) +
      hV (keyT [21, 45, r2, r3, r4, r5]) - hV (keyB [21, 45, r2, r3, r4, r5]) + FzF zq [21, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_45 = true := by decide +kernel
  simp only [chkB21_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 46, r2, r3, r4, r5]) - hH (keyL [21, 46, r2, r3, r4, r5]) +
      hV (keyT [21, 46, r2, r3, r4, r5]) - hV (keyB [21, 46, r2, r3, r4, r5]) + FzF zq [21, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_46 :
    ∀ r2, r2 < 64 → allowed (code3 21 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 46, r2, r3, r4, r5]) - hH (keyL [21, 46, r2, r3, r4, r5]) +
      hV (keyT [21, 46, r2, r3, r4, r5]) - hV (keyB [21, 46, r2, r3, r4, r5]) + FzF zq [21, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_46 = true := by decide +kernel
  simp only [chkB21_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 47, r2, r3, r4, r5]) - hH (keyL [21, 47, r2, r3, r4, r5]) +
      hV (keyT [21, 47, r2, r3, r4, r5]) - hV (keyB [21, 47, r2, r3, r4, r5]) + FzF zq [21, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_47 :
    ∀ r2, r2 < 64 → allowed (code3 21 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 47, r2, r3, r4, r5]) - hH (keyL [21, 47, r2, r3, r4, r5]) +
      hV (keyT [21, 47, r2, r3, r4, r5]) - hV (keyB [21, 47, r2, r3, r4, r5]) + FzF zq [21, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_47 = true := by decide +kernel
  simp only [chkB21_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 48, r2, r3, r4, r5]) - hH (keyL [21, 48, r2, r3, r4, r5]) +
      hV (keyT [21, 48, r2, r3, r4, r5]) - hV (keyB [21, 48, r2, r3, r4, r5]) + FzF zq [21, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_48 :
    ∀ r2, r2 < 64 → allowed (code3 21 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 48, r2, r3, r4, r5]) - hH (keyL [21, 48, r2, r3, r4, r5]) +
      hV (keyT [21, 48, r2, r3, r4, r5]) - hV (keyB [21, 48, r2, r3, r4, r5]) + FzF zq [21, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_48 = true := by decide +kernel
  simp only [chkB21_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 49, r2, r3, r4, r5]) - hH (keyL [21, 49, r2, r3, r4, r5]) +
      hV (keyT [21, 49, r2, r3, r4, r5]) - hV (keyB [21, 49, r2, r3, r4, r5]) + FzF zq [21, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_49 :
    ∀ r2, r2 < 64 → allowed (code3 21 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 49, r2, r3, r4, r5]) - hH (keyL [21, 49, r2, r3, r4, r5]) +
      hV (keyT [21, 49, r2, r3, r4, r5]) - hV (keyB [21, 49, r2, r3, r4, r5]) + FzF zq [21, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_49 = true := by decide +kernel
  simp only [chkB21_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 50, r2, r3, r4, r5]) - hH (keyL [21, 50, r2, r3, r4, r5]) +
      hV (keyT [21, 50, r2, r3, r4, r5]) - hV (keyB [21, 50, r2, r3, r4, r5]) + FzF zq [21, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_50 :
    ∀ r2, r2 < 64 → allowed (code3 21 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 50, r2, r3, r4, r5]) - hH (keyL [21, 50, r2, r3, r4, r5]) +
      hV (keyT [21, 50, r2, r3, r4, r5]) - hV (keyB [21, 50, r2, r3, r4, r5]) + FzF zq [21, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_50 = true := by decide +kernel
  simp only [chkB21_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 51, r2, r3, r4, r5]) - hH (keyL [21, 51, r2, r3, r4, r5]) +
      hV (keyT [21, 51, r2, r3, r4, r5]) - hV (keyB [21, 51, r2, r3, r4, r5]) + FzF zq [21, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_51 :
    ∀ r2, r2 < 64 → allowed (code3 21 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 51, r2, r3, r4, r5]) - hH (keyL [21, 51, r2, r3, r4, r5]) +
      hV (keyT [21, 51, r2, r3, r4, r5]) - hV (keyB [21, 51, r2, r3, r4, r5]) + FzF zq [21, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_51 = true := by decide +kernel
  simp only [chkB21_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 52, r2, r3, r4, r5]) - hH (keyL [21, 52, r2, r3, r4, r5]) +
      hV (keyT [21, 52, r2, r3, r4, r5]) - hV (keyB [21, 52, r2, r3, r4, r5]) + FzF zq [21, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_52 :
    ∀ r2, r2 < 64 → allowed (code3 21 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 52, r2, r3, r4, r5]) - hH (keyL [21, 52, r2, r3, r4, r5]) +
      hV (keyT [21, 52, r2, r3, r4, r5]) - hV (keyB [21, 52, r2, r3, r4, r5]) + FzF zq [21, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_52 = true := by decide +kernel
  simp only [chkB21_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 53, r2, r3, r4, r5]) - hH (keyL [21, 53, r2, r3, r4, r5]) +
      hV (keyT [21, 53, r2, r3, r4, r5]) - hV (keyB [21, 53, r2, r3, r4, r5]) + FzF zq [21, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_53 :
    ∀ r2, r2 < 64 → allowed (code3 21 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 53, r2, r3, r4, r5]) - hH (keyL [21, 53, r2, r3, r4, r5]) +
      hV (keyT [21, 53, r2, r3, r4, r5]) - hV (keyB [21, 53, r2, r3, r4, r5]) + FzF zq [21, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_53 = true := by decide +kernel
  simp only [chkB21_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 54, r2, r3, r4, r5]) - hH (keyL [21, 54, r2, r3, r4, r5]) +
      hV (keyT [21, 54, r2, r3, r4, r5]) - hV (keyB [21, 54, r2, r3, r4, r5]) + FzF zq [21, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_54 :
    ∀ r2, r2 < 64 → allowed (code3 21 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 54, r2, r3, r4, r5]) - hH (keyL [21, 54, r2, r3, r4, r5]) +
      hV (keyT [21, 54, r2, r3, r4, r5]) - hV (keyB [21, 54, r2, r3, r4, r5]) + FzF zq [21, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_54 = true := by decide +kernel
  simp only [chkB21_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 55, r2, r3, r4, r5]) - hH (keyL [21, 55, r2, r3, r4, r5]) +
      hV (keyT [21, 55, r2, r3, r4, r5]) - hV (keyB [21, 55, r2, r3, r4, r5]) + FzF zq [21, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_55 :
    ∀ r2, r2 < 64 → allowed (code3 21 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 55, r2, r3, r4, r5]) - hH (keyL [21, 55, r2, r3, r4, r5]) +
      hV (keyT [21, 55, r2, r3, r4, r5]) - hV (keyB [21, 55, r2, r3, r4, r5]) + FzF zq [21, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_55 = true := by decide +kernel
  simp only [chkB21_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 56, r2, r3, r4, r5]) - hH (keyL [21, 56, r2, r3, r4, r5]) +
      hV (keyT [21, 56, r2, r3, r4, r5]) - hV (keyB [21, 56, r2, r3, r4, r5]) + FzF zq [21, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_56 :
    ∀ r2, r2 < 64 → allowed (code3 21 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 56, r2, r3, r4, r5]) - hH (keyL [21, 56, r2, r3, r4, r5]) +
      hV (keyT [21, 56, r2, r3, r4, r5]) - hV (keyB [21, 56, r2, r3, r4, r5]) + FzF zq [21, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_56 = true := by decide +kernel
  simp only [chkB21_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 57, r2, r3, r4, r5]) - hH (keyL [21, 57, r2, r3, r4, r5]) +
      hV (keyT [21, 57, r2, r3, r4, r5]) - hV (keyB [21, 57, r2, r3, r4, r5]) + FzF zq [21, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_57 :
    ∀ r2, r2 < 64 → allowed (code3 21 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 57, r2, r3, r4, r5]) - hH (keyL [21, 57, r2, r3, r4, r5]) +
      hV (keyT [21, 57, r2, r3, r4, r5]) - hV (keyB [21, 57, r2, r3, r4, r5]) + FzF zq [21, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_57 = true := by decide +kernel
  simp only [chkB21_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 58, r2, r3, r4, r5]) - hH (keyL [21, 58, r2, r3, r4, r5]) +
      hV (keyT [21, 58, r2, r3, r4, r5]) - hV (keyB [21, 58, r2, r3, r4, r5]) + FzF zq [21, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_58 :
    ∀ r2, r2 < 64 → allowed (code3 21 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 58, r2, r3, r4, r5]) - hH (keyL [21, 58, r2, r3, r4, r5]) +
      hV (keyT [21, 58, r2, r3, r4, r5]) - hV (keyB [21, 58, r2, r3, r4, r5]) + FzF zq [21, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_58 = true := by decide +kernel
  simp only [chkB21_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 59, r2, r3, r4, r5]) - hH (keyL [21, 59, r2, r3, r4, r5]) +
      hV (keyT [21, 59, r2, r3, r4, r5]) - hV (keyB [21, 59, r2, r3, r4, r5]) + FzF zq [21, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_59 :
    ∀ r2, r2 < 64 → allowed (code3 21 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 59, r2, r3, r4, r5]) - hH (keyL [21, 59, r2, r3, r4, r5]) +
      hV (keyT [21, 59, r2, r3, r4, r5]) - hV (keyB [21, 59, r2, r3, r4, r5]) + FzF zq [21, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_59 = true := by decide +kernel
  simp only [chkB21_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 60, r2, r3, r4, r5]) - hH (keyL [21, 60, r2, r3, r4, r5]) +
      hV (keyT [21, 60, r2, r3, r4, r5]) - hV (keyB [21, 60, r2, r3, r4, r5]) + FzF zq [21, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_60 :
    ∀ r2, r2 < 64 → allowed (code3 21 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 60, r2, r3, r4, r5]) - hH (keyL [21, 60, r2, r3, r4, r5]) +
      hV (keyT [21, 60, r2, r3, r4, r5]) - hV (keyB [21, 60, r2, r3, r4, r5]) + FzF zq [21, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_60 = true := by decide +kernel
  simp only [chkB21_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 61, r2, r3, r4, r5]) - hH (keyL [21, 61, r2, r3, r4, r5]) +
      hV (keyT [21, 61, r2, r3, r4, r5]) - hV (keyB [21, 61, r2, r3, r4, r5]) + FzF zq [21, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_61 :
    ∀ r2, r2 < 64 → allowed (code3 21 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 61, r2, r3, r4, r5]) - hH (keyL [21, 61, r2, r3, r4, r5]) +
      hV (keyT [21, 61, r2, r3, r4, r5]) - hV (keyB [21, 61, r2, r3, r4, r5]) + FzF zq [21, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_61 = true := by decide +kernel
  simp only [chkB21_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 62, r2, r3, r4, r5]) - hH (keyL [21, 62, r2, r3, r4, r5]) +
      hV (keyT [21, 62, r2, r3, r4, r5]) - hV (keyB [21, 62, r2, r3, r4, r5]) + FzF zq [21, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_62 :
    ∀ r2, r2 < 64 → allowed (code3 21 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 62, r2, r3, r4, r5]) - hH (keyL [21, 62, r2, r3, r4, r5]) +
      hV (keyT [21, 62, r2, r3, r4, r5]) - hV (keyB [21, 62, r2, r3, r4, r5]) + FzF zq [21, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_62 = true := by decide +kernel
  simp only [chkB21_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB21_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 21 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [21, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 63, r2, r3, r4, r5]) - hH (keyL [21, 63, r2, r3, r4, r5]) +
      hV (keyT [21, 63, r2, r3, r4, r5]) - hV (keyB [21, 63, r2, r3, r4, r5]) + FzF zq [21, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk21_63 :
    ∀ r2, r2 < 64 → allowed (code3 21 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, 63, r2, r3, r4, r5]) - hH (keyL [21, 63, r2, r3, r4, r5]) +
      hV (keyT [21, 63, r2, r3, r4, r5]) - hV (keyB [21, 63, r2, r3, r4, r5]) + FzF zq [21, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB21_63 = true := by decide +kernel
  simp only [chkB21_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 21 satisfies the certificate inequality. -/
theorem chk21 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 21 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [21, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [21, r1, r2, r3, r4, r5]) - hH (keyL [21, r1, r2, r3, r4, r5]) +
      hV (keyT [21, r1, r2, r3, r4, r5]) - hV (keyB [21, r1, r2, r3, r4, r5]) + FzF zq [21, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk21_0
  · exact chk21_1
  · exact chk21_2
  · exact chk21_3
  · exact chk21_4
  · exact chk21_5
  · exact chk21_6
  · exact chk21_7
  · exact chk21_8
  · exact chk21_9
  · exact chk21_10
  · exact chk21_11
  · exact chk21_12
  · exact chk21_13
  · exact chk21_14
  · exact chk21_15
  · exact chk21_16
  · exact chk21_17
  · exact chk21_18
  · exact chk21_19
  · exact chk21_20
  · exact chk21_21
  · exact chk21_22
  · exact chk21_23
  · exact chk21_24
  · exact chk21_25
  · exact chk21_26
  · exact chk21_27
  · exact chk21_28
  · exact chk21_29
  · exact chk21_30
  · exact chk21_31
  · exact chk21_32
  · exact chk21_33
  · exact chk21_34
  · exact chk21_35
  · exact chk21_36
  · exact chk21_37
  · exact chk21_38
  · exact chk21_39
  · exact chk21_40
  · exact chk21_41
  · exact chk21_42
  · exact chk21_43
  · exact chk21_44
  · exact chk21_45
  · exact chk21_46
  · exact chk21_47
  · exact chk21_48
  · exact chk21_49
  · exact chk21_50
  · exact chk21_51
  · exact chk21_52
  · exact chk21_53
  · exact chk21_54
  · exact chk21_55
  · exact chk21_56
  · exact chk21_57
  · exact chk21_58
  · exact chk21_59
  · exact chk21_60
  · exact chk21_61
  · exact chk21_62
  · exact chk21_63

end ThinCoupled.Proto6
