import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB30_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 0, r2, r3, r4, r5]) - hH (keyL [30, 0, r2, r3, r4, r5]) +
      hV (keyT [30, 0, r2, r3, r4, r5]) - hV (keyB [30, 0, r2, r3, r4, r5]) + FzF zq [30, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_0 :
    ∀ r2, r2 < 64 → allowed (code3 30 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 0, r2, r3, r4, r5]) - hH (keyL [30, 0, r2, r3, r4, r5]) +
      hV (keyT [30, 0, r2, r3, r4, r5]) - hV (keyB [30, 0, r2, r3, r4, r5]) + FzF zq [30, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_0 = true := by decide +kernel
  simp only [chkB30_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 1, r2, r3, r4, r5]) - hH (keyL [30, 1, r2, r3, r4, r5]) +
      hV (keyT [30, 1, r2, r3, r4, r5]) - hV (keyB [30, 1, r2, r3, r4, r5]) + FzF zq [30, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_1 :
    ∀ r2, r2 < 64 → allowed (code3 30 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 1, r2, r3, r4, r5]) - hH (keyL [30, 1, r2, r3, r4, r5]) +
      hV (keyT [30, 1, r2, r3, r4, r5]) - hV (keyB [30, 1, r2, r3, r4, r5]) + FzF zq [30, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_1 = true := by decide +kernel
  simp only [chkB30_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 2, r2, r3, r4, r5]) - hH (keyL [30, 2, r2, r3, r4, r5]) +
      hV (keyT [30, 2, r2, r3, r4, r5]) - hV (keyB [30, 2, r2, r3, r4, r5]) + FzF zq [30, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_2 :
    ∀ r2, r2 < 64 → allowed (code3 30 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 2, r2, r3, r4, r5]) - hH (keyL [30, 2, r2, r3, r4, r5]) +
      hV (keyT [30, 2, r2, r3, r4, r5]) - hV (keyB [30, 2, r2, r3, r4, r5]) + FzF zq [30, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_2 = true := by decide +kernel
  simp only [chkB30_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 3, r2, r3, r4, r5]) - hH (keyL [30, 3, r2, r3, r4, r5]) +
      hV (keyT [30, 3, r2, r3, r4, r5]) - hV (keyB [30, 3, r2, r3, r4, r5]) + FzF zq [30, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_3 :
    ∀ r2, r2 < 64 → allowed (code3 30 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 3, r2, r3, r4, r5]) - hH (keyL [30, 3, r2, r3, r4, r5]) +
      hV (keyT [30, 3, r2, r3, r4, r5]) - hV (keyB [30, 3, r2, r3, r4, r5]) + FzF zq [30, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_3 = true := by decide +kernel
  simp only [chkB30_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 4, r2, r3, r4, r5]) - hH (keyL [30, 4, r2, r3, r4, r5]) +
      hV (keyT [30, 4, r2, r3, r4, r5]) - hV (keyB [30, 4, r2, r3, r4, r5]) + FzF zq [30, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_4 :
    ∀ r2, r2 < 64 → allowed (code3 30 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 4, r2, r3, r4, r5]) - hH (keyL [30, 4, r2, r3, r4, r5]) +
      hV (keyT [30, 4, r2, r3, r4, r5]) - hV (keyB [30, 4, r2, r3, r4, r5]) + FzF zq [30, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_4 = true := by decide +kernel
  simp only [chkB30_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 5, r2, r3, r4, r5]) - hH (keyL [30, 5, r2, r3, r4, r5]) +
      hV (keyT [30, 5, r2, r3, r4, r5]) - hV (keyB [30, 5, r2, r3, r4, r5]) + FzF zq [30, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_5 :
    ∀ r2, r2 < 64 → allowed (code3 30 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 5, r2, r3, r4, r5]) - hH (keyL [30, 5, r2, r3, r4, r5]) +
      hV (keyT [30, 5, r2, r3, r4, r5]) - hV (keyB [30, 5, r2, r3, r4, r5]) + FzF zq [30, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_5 = true := by decide +kernel
  simp only [chkB30_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 6, r2, r3, r4, r5]) - hH (keyL [30, 6, r2, r3, r4, r5]) +
      hV (keyT [30, 6, r2, r3, r4, r5]) - hV (keyB [30, 6, r2, r3, r4, r5]) + FzF zq [30, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_6 :
    ∀ r2, r2 < 64 → allowed (code3 30 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 6, r2, r3, r4, r5]) - hH (keyL [30, 6, r2, r3, r4, r5]) +
      hV (keyT [30, 6, r2, r3, r4, r5]) - hV (keyB [30, 6, r2, r3, r4, r5]) + FzF zq [30, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_6 = true := by decide +kernel
  simp only [chkB30_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 7, r2, r3, r4, r5]) - hH (keyL [30, 7, r2, r3, r4, r5]) +
      hV (keyT [30, 7, r2, r3, r4, r5]) - hV (keyB [30, 7, r2, r3, r4, r5]) + FzF zq [30, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_7 :
    ∀ r2, r2 < 64 → allowed (code3 30 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 7, r2, r3, r4, r5]) - hH (keyL [30, 7, r2, r3, r4, r5]) +
      hV (keyT [30, 7, r2, r3, r4, r5]) - hV (keyB [30, 7, r2, r3, r4, r5]) + FzF zq [30, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_7 = true := by decide +kernel
  simp only [chkB30_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 8, r2, r3, r4, r5]) - hH (keyL [30, 8, r2, r3, r4, r5]) +
      hV (keyT [30, 8, r2, r3, r4, r5]) - hV (keyB [30, 8, r2, r3, r4, r5]) + FzF zq [30, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_8 :
    ∀ r2, r2 < 64 → allowed (code3 30 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 8, r2, r3, r4, r5]) - hH (keyL [30, 8, r2, r3, r4, r5]) +
      hV (keyT [30, 8, r2, r3, r4, r5]) - hV (keyB [30, 8, r2, r3, r4, r5]) + FzF zq [30, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_8 = true := by decide +kernel
  simp only [chkB30_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 9, r2, r3, r4, r5]) - hH (keyL [30, 9, r2, r3, r4, r5]) +
      hV (keyT [30, 9, r2, r3, r4, r5]) - hV (keyB [30, 9, r2, r3, r4, r5]) + FzF zq [30, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_9 :
    ∀ r2, r2 < 64 → allowed (code3 30 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 9, r2, r3, r4, r5]) - hH (keyL [30, 9, r2, r3, r4, r5]) +
      hV (keyT [30, 9, r2, r3, r4, r5]) - hV (keyB [30, 9, r2, r3, r4, r5]) + FzF zq [30, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_9 = true := by decide +kernel
  simp only [chkB30_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 10, r2, r3, r4, r5]) - hH (keyL [30, 10, r2, r3, r4, r5]) +
      hV (keyT [30, 10, r2, r3, r4, r5]) - hV (keyB [30, 10, r2, r3, r4, r5]) + FzF zq [30, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_10 :
    ∀ r2, r2 < 64 → allowed (code3 30 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 10, r2, r3, r4, r5]) - hH (keyL [30, 10, r2, r3, r4, r5]) +
      hV (keyT [30, 10, r2, r3, r4, r5]) - hV (keyB [30, 10, r2, r3, r4, r5]) + FzF zq [30, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_10 = true := by decide +kernel
  simp only [chkB30_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 11, r2, r3, r4, r5]) - hH (keyL [30, 11, r2, r3, r4, r5]) +
      hV (keyT [30, 11, r2, r3, r4, r5]) - hV (keyB [30, 11, r2, r3, r4, r5]) + FzF zq [30, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_11 :
    ∀ r2, r2 < 64 → allowed (code3 30 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 11, r2, r3, r4, r5]) - hH (keyL [30, 11, r2, r3, r4, r5]) +
      hV (keyT [30, 11, r2, r3, r4, r5]) - hV (keyB [30, 11, r2, r3, r4, r5]) + FzF zq [30, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_11 = true := by decide +kernel
  simp only [chkB30_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 12, r2, r3, r4, r5]) - hH (keyL [30, 12, r2, r3, r4, r5]) +
      hV (keyT [30, 12, r2, r3, r4, r5]) - hV (keyB [30, 12, r2, r3, r4, r5]) + FzF zq [30, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_12 :
    ∀ r2, r2 < 64 → allowed (code3 30 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 12, r2, r3, r4, r5]) - hH (keyL [30, 12, r2, r3, r4, r5]) +
      hV (keyT [30, 12, r2, r3, r4, r5]) - hV (keyB [30, 12, r2, r3, r4, r5]) + FzF zq [30, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_12 = true := by decide +kernel
  simp only [chkB30_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 13, r2, r3, r4, r5]) - hH (keyL [30, 13, r2, r3, r4, r5]) +
      hV (keyT [30, 13, r2, r3, r4, r5]) - hV (keyB [30, 13, r2, r3, r4, r5]) + FzF zq [30, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_13 :
    ∀ r2, r2 < 64 → allowed (code3 30 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 13, r2, r3, r4, r5]) - hH (keyL [30, 13, r2, r3, r4, r5]) +
      hV (keyT [30, 13, r2, r3, r4, r5]) - hV (keyB [30, 13, r2, r3, r4, r5]) + FzF zq [30, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_13 = true := by decide +kernel
  simp only [chkB30_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 14, r2, r3, r4, r5]) - hH (keyL [30, 14, r2, r3, r4, r5]) +
      hV (keyT [30, 14, r2, r3, r4, r5]) - hV (keyB [30, 14, r2, r3, r4, r5]) + FzF zq [30, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_14 :
    ∀ r2, r2 < 64 → allowed (code3 30 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 14, r2, r3, r4, r5]) - hH (keyL [30, 14, r2, r3, r4, r5]) +
      hV (keyT [30, 14, r2, r3, r4, r5]) - hV (keyB [30, 14, r2, r3, r4, r5]) + FzF zq [30, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_14 = true := by decide +kernel
  simp only [chkB30_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 15, r2, r3, r4, r5]) - hH (keyL [30, 15, r2, r3, r4, r5]) +
      hV (keyT [30, 15, r2, r3, r4, r5]) - hV (keyB [30, 15, r2, r3, r4, r5]) + FzF zq [30, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_15 :
    ∀ r2, r2 < 64 → allowed (code3 30 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 15, r2, r3, r4, r5]) - hH (keyL [30, 15, r2, r3, r4, r5]) +
      hV (keyT [30, 15, r2, r3, r4, r5]) - hV (keyB [30, 15, r2, r3, r4, r5]) + FzF zq [30, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_15 = true := by decide +kernel
  simp only [chkB30_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 16, r2, r3, r4, r5]) - hH (keyL [30, 16, r2, r3, r4, r5]) +
      hV (keyT [30, 16, r2, r3, r4, r5]) - hV (keyB [30, 16, r2, r3, r4, r5]) + FzF zq [30, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_16 :
    ∀ r2, r2 < 64 → allowed (code3 30 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 16, r2, r3, r4, r5]) - hH (keyL [30, 16, r2, r3, r4, r5]) +
      hV (keyT [30, 16, r2, r3, r4, r5]) - hV (keyB [30, 16, r2, r3, r4, r5]) + FzF zq [30, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_16 = true := by decide +kernel
  simp only [chkB30_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 17, r2, r3, r4, r5]) - hH (keyL [30, 17, r2, r3, r4, r5]) +
      hV (keyT [30, 17, r2, r3, r4, r5]) - hV (keyB [30, 17, r2, r3, r4, r5]) + FzF zq [30, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_17 :
    ∀ r2, r2 < 64 → allowed (code3 30 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 17, r2, r3, r4, r5]) - hH (keyL [30, 17, r2, r3, r4, r5]) +
      hV (keyT [30, 17, r2, r3, r4, r5]) - hV (keyB [30, 17, r2, r3, r4, r5]) + FzF zq [30, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_17 = true := by decide +kernel
  simp only [chkB30_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 18, r2, r3, r4, r5]) - hH (keyL [30, 18, r2, r3, r4, r5]) +
      hV (keyT [30, 18, r2, r3, r4, r5]) - hV (keyB [30, 18, r2, r3, r4, r5]) + FzF zq [30, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_18 :
    ∀ r2, r2 < 64 → allowed (code3 30 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 18, r2, r3, r4, r5]) - hH (keyL [30, 18, r2, r3, r4, r5]) +
      hV (keyT [30, 18, r2, r3, r4, r5]) - hV (keyB [30, 18, r2, r3, r4, r5]) + FzF zq [30, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_18 = true := by decide +kernel
  simp only [chkB30_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 19, r2, r3, r4, r5]) - hH (keyL [30, 19, r2, r3, r4, r5]) +
      hV (keyT [30, 19, r2, r3, r4, r5]) - hV (keyB [30, 19, r2, r3, r4, r5]) + FzF zq [30, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_19 :
    ∀ r2, r2 < 64 → allowed (code3 30 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 19, r2, r3, r4, r5]) - hH (keyL [30, 19, r2, r3, r4, r5]) +
      hV (keyT [30, 19, r2, r3, r4, r5]) - hV (keyB [30, 19, r2, r3, r4, r5]) + FzF zq [30, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_19 = true := by decide +kernel
  simp only [chkB30_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 20, r2, r3, r4, r5]) - hH (keyL [30, 20, r2, r3, r4, r5]) +
      hV (keyT [30, 20, r2, r3, r4, r5]) - hV (keyB [30, 20, r2, r3, r4, r5]) + FzF zq [30, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_20 :
    ∀ r2, r2 < 64 → allowed (code3 30 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 20, r2, r3, r4, r5]) - hH (keyL [30, 20, r2, r3, r4, r5]) +
      hV (keyT [30, 20, r2, r3, r4, r5]) - hV (keyB [30, 20, r2, r3, r4, r5]) + FzF zq [30, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_20 = true := by decide +kernel
  simp only [chkB30_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 21, r2, r3, r4, r5]) - hH (keyL [30, 21, r2, r3, r4, r5]) +
      hV (keyT [30, 21, r2, r3, r4, r5]) - hV (keyB [30, 21, r2, r3, r4, r5]) + FzF zq [30, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_21 :
    ∀ r2, r2 < 64 → allowed (code3 30 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 21, r2, r3, r4, r5]) - hH (keyL [30, 21, r2, r3, r4, r5]) +
      hV (keyT [30, 21, r2, r3, r4, r5]) - hV (keyB [30, 21, r2, r3, r4, r5]) + FzF zq [30, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_21 = true := by decide +kernel
  simp only [chkB30_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 22, r2, r3, r4, r5]) - hH (keyL [30, 22, r2, r3, r4, r5]) +
      hV (keyT [30, 22, r2, r3, r4, r5]) - hV (keyB [30, 22, r2, r3, r4, r5]) + FzF zq [30, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_22 :
    ∀ r2, r2 < 64 → allowed (code3 30 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 22, r2, r3, r4, r5]) - hH (keyL [30, 22, r2, r3, r4, r5]) +
      hV (keyT [30, 22, r2, r3, r4, r5]) - hV (keyB [30, 22, r2, r3, r4, r5]) + FzF zq [30, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_22 = true := by decide +kernel
  simp only [chkB30_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 23, r2, r3, r4, r5]) - hH (keyL [30, 23, r2, r3, r4, r5]) +
      hV (keyT [30, 23, r2, r3, r4, r5]) - hV (keyB [30, 23, r2, r3, r4, r5]) + FzF zq [30, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_23 :
    ∀ r2, r2 < 64 → allowed (code3 30 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 23, r2, r3, r4, r5]) - hH (keyL [30, 23, r2, r3, r4, r5]) +
      hV (keyT [30, 23, r2, r3, r4, r5]) - hV (keyB [30, 23, r2, r3, r4, r5]) + FzF zq [30, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_23 = true := by decide +kernel
  simp only [chkB30_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 24, r2, r3, r4, r5]) - hH (keyL [30, 24, r2, r3, r4, r5]) +
      hV (keyT [30, 24, r2, r3, r4, r5]) - hV (keyB [30, 24, r2, r3, r4, r5]) + FzF zq [30, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_24 :
    ∀ r2, r2 < 64 → allowed (code3 30 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 24, r2, r3, r4, r5]) - hH (keyL [30, 24, r2, r3, r4, r5]) +
      hV (keyT [30, 24, r2, r3, r4, r5]) - hV (keyB [30, 24, r2, r3, r4, r5]) + FzF zq [30, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_24 = true := by decide +kernel
  simp only [chkB30_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 25, r2, r3, r4, r5]) - hH (keyL [30, 25, r2, r3, r4, r5]) +
      hV (keyT [30, 25, r2, r3, r4, r5]) - hV (keyB [30, 25, r2, r3, r4, r5]) + FzF zq [30, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_25 :
    ∀ r2, r2 < 64 → allowed (code3 30 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 25, r2, r3, r4, r5]) - hH (keyL [30, 25, r2, r3, r4, r5]) +
      hV (keyT [30, 25, r2, r3, r4, r5]) - hV (keyB [30, 25, r2, r3, r4, r5]) + FzF zq [30, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_25 = true := by decide +kernel
  simp only [chkB30_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 26, r2, r3, r4, r5]) - hH (keyL [30, 26, r2, r3, r4, r5]) +
      hV (keyT [30, 26, r2, r3, r4, r5]) - hV (keyB [30, 26, r2, r3, r4, r5]) + FzF zq [30, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_26 :
    ∀ r2, r2 < 64 → allowed (code3 30 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 26, r2, r3, r4, r5]) - hH (keyL [30, 26, r2, r3, r4, r5]) +
      hV (keyT [30, 26, r2, r3, r4, r5]) - hV (keyB [30, 26, r2, r3, r4, r5]) + FzF zq [30, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_26 = true := by decide +kernel
  simp only [chkB30_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 27, r2, r3, r4, r5]) - hH (keyL [30, 27, r2, r3, r4, r5]) +
      hV (keyT [30, 27, r2, r3, r4, r5]) - hV (keyB [30, 27, r2, r3, r4, r5]) + FzF zq [30, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_27 :
    ∀ r2, r2 < 64 → allowed (code3 30 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 27, r2, r3, r4, r5]) - hH (keyL [30, 27, r2, r3, r4, r5]) +
      hV (keyT [30, 27, r2, r3, r4, r5]) - hV (keyB [30, 27, r2, r3, r4, r5]) + FzF zq [30, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_27 = true := by decide +kernel
  simp only [chkB30_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 28, r2, r3, r4, r5]) - hH (keyL [30, 28, r2, r3, r4, r5]) +
      hV (keyT [30, 28, r2, r3, r4, r5]) - hV (keyB [30, 28, r2, r3, r4, r5]) + FzF zq [30, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_28 :
    ∀ r2, r2 < 64 → allowed (code3 30 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 28, r2, r3, r4, r5]) - hH (keyL [30, 28, r2, r3, r4, r5]) +
      hV (keyT [30, 28, r2, r3, r4, r5]) - hV (keyB [30, 28, r2, r3, r4, r5]) + FzF zq [30, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_28 = true := by decide +kernel
  simp only [chkB30_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 29, r2, r3, r4, r5]) - hH (keyL [30, 29, r2, r3, r4, r5]) +
      hV (keyT [30, 29, r2, r3, r4, r5]) - hV (keyB [30, 29, r2, r3, r4, r5]) + FzF zq [30, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_29 :
    ∀ r2, r2 < 64 → allowed (code3 30 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 29, r2, r3, r4, r5]) - hH (keyL [30, 29, r2, r3, r4, r5]) +
      hV (keyT [30, 29, r2, r3, r4, r5]) - hV (keyB [30, 29, r2, r3, r4, r5]) + FzF zq [30, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_29 = true := by decide +kernel
  simp only [chkB30_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 30, r2, r3, r4, r5]) - hH (keyL [30, 30, r2, r3, r4, r5]) +
      hV (keyT [30, 30, r2, r3, r4, r5]) - hV (keyB [30, 30, r2, r3, r4, r5]) + FzF zq [30, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_30 :
    ∀ r2, r2 < 64 → allowed (code3 30 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 30, r2, r3, r4, r5]) - hH (keyL [30, 30, r2, r3, r4, r5]) +
      hV (keyT [30, 30, r2, r3, r4, r5]) - hV (keyB [30, 30, r2, r3, r4, r5]) + FzF zq [30, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_30 = true := by decide +kernel
  simp only [chkB30_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 31, r2, r3, r4, r5]) - hH (keyL [30, 31, r2, r3, r4, r5]) +
      hV (keyT [30, 31, r2, r3, r4, r5]) - hV (keyB [30, 31, r2, r3, r4, r5]) + FzF zq [30, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_31 :
    ∀ r2, r2 < 64 → allowed (code3 30 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 31, r2, r3, r4, r5]) - hH (keyL [30, 31, r2, r3, r4, r5]) +
      hV (keyT [30, 31, r2, r3, r4, r5]) - hV (keyB [30, 31, r2, r3, r4, r5]) + FzF zq [30, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_31 = true := by decide +kernel
  simp only [chkB30_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 32, r2, r3, r4, r5]) - hH (keyL [30, 32, r2, r3, r4, r5]) +
      hV (keyT [30, 32, r2, r3, r4, r5]) - hV (keyB [30, 32, r2, r3, r4, r5]) + FzF zq [30, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_32 :
    ∀ r2, r2 < 64 → allowed (code3 30 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 32, r2, r3, r4, r5]) - hH (keyL [30, 32, r2, r3, r4, r5]) +
      hV (keyT [30, 32, r2, r3, r4, r5]) - hV (keyB [30, 32, r2, r3, r4, r5]) + FzF zq [30, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_32 = true := by decide +kernel
  simp only [chkB30_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 33, r2, r3, r4, r5]) - hH (keyL [30, 33, r2, r3, r4, r5]) +
      hV (keyT [30, 33, r2, r3, r4, r5]) - hV (keyB [30, 33, r2, r3, r4, r5]) + FzF zq [30, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_33 :
    ∀ r2, r2 < 64 → allowed (code3 30 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 33, r2, r3, r4, r5]) - hH (keyL [30, 33, r2, r3, r4, r5]) +
      hV (keyT [30, 33, r2, r3, r4, r5]) - hV (keyB [30, 33, r2, r3, r4, r5]) + FzF zq [30, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_33 = true := by decide +kernel
  simp only [chkB30_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 34, r2, r3, r4, r5]) - hH (keyL [30, 34, r2, r3, r4, r5]) +
      hV (keyT [30, 34, r2, r3, r4, r5]) - hV (keyB [30, 34, r2, r3, r4, r5]) + FzF zq [30, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_34 :
    ∀ r2, r2 < 64 → allowed (code3 30 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 34, r2, r3, r4, r5]) - hH (keyL [30, 34, r2, r3, r4, r5]) +
      hV (keyT [30, 34, r2, r3, r4, r5]) - hV (keyB [30, 34, r2, r3, r4, r5]) + FzF zq [30, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_34 = true := by decide +kernel
  simp only [chkB30_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 35, r2, r3, r4, r5]) - hH (keyL [30, 35, r2, r3, r4, r5]) +
      hV (keyT [30, 35, r2, r3, r4, r5]) - hV (keyB [30, 35, r2, r3, r4, r5]) + FzF zq [30, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_35 :
    ∀ r2, r2 < 64 → allowed (code3 30 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 35, r2, r3, r4, r5]) - hH (keyL [30, 35, r2, r3, r4, r5]) +
      hV (keyT [30, 35, r2, r3, r4, r5]) - hV (keyB [30, 35, r2, r3, r4, r5]) + FzF zq [30, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_35 = true := by decide +kernel
  simp only [chkB30_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 36, r2, r3, r4, r5]) - hH (keyL [30, 36, r2, r3, r4, r5]) +
      hV (keyT [30, 36, r2, r3, r4, r5]) - hV (keyB [30, 36, r2, r3, r4, r5]) + FzF zq [30, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_36 :
    ∀ r2, r2 < 64 → allowed (code3 30 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 36, r2, r3, r4, r5]) - hH (keyL [30, 36, r2, r3, r4, r5]) +
      hV (keyT [30, 36, r2, r3, r4, r5]) - hV (keyB [30, 36, r2, r3, r4, r5]) + FzF zq [30, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_36 = true := by decide +kernel
  simp only [chkB30_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 37, r2, r3, r4, r5]) - hH (keyL [30, 37, r2, r3, r4, r5]) +
      hV (keyT [30, 37, r2, r3, r4, r5]) - hV (keyB [30, 37, r2, r3, r4, r5]) + FzF zq [30, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_37 :
    ∀ r2, r2 < 64 → allowed (code3 30 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 37, r2, r3, r4, r5]) - hH (keyL [30, 37, r2, r3, r4, r5]) +
      hV (keyT [30, 37, r2, r3, r4, r5]) - hV (keyB [30, 37, r2, r3, r4, r5]) + FzF zq [30, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_37 = true := by decide +kernel
  simp only [chkB30_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 38, r2, r3, r4, r5]) - hH (keyL [30, 38, r2, r3, r4, r5]) +
      hV (keyT [30, 38, r2, r3, r4, r5]) - hV (keyB [30, 38, r2, r3, r4, r5]) + FzF zq [30, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_38 :
    ∀ r2, r2 < 64 → allowed (code3 30 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 38, r2, r3, r4, r5]) - hH (keyL [30, 38, r2, r3, r4, r5]) +
      hV (keyT [30, 38, r2, r3, r4, r5]) - hV (keyB [30, 38, r2, r3, r4, r5]) + FzF zq [30, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_38 = true := by decide +kernel
  simp only [chkB30_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 39, r2, r3, r4, r5]) - hH (keyL [30, 39, r2, r3, r4, r5]) +
      hV (keyT [30, 39, r2, r3, r4, r5]) - hV (keyB [30, 39, r2, r3, r4, r5]) + FzF zq [30, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_39 :
    ∀ r2, r2 < 64 → allowed (code3 30 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 39, r2, r3, r4, r5]) - hH (keyL [30, 39, r2, r3, r4, r5]) +
      hV (keyT [30, 39, r2, r3, r4, r5]) - hV (keyB [30, 39, r2, r3, r4, r5]) + FzF zq [30, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_39 = true := by decide +kernel
  simp only [chkB30_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 40, r2, r3, r4, r5]) - hH (keyL [30, 40, r2, r3, r4, r5]) +
      hV (keyT [30, 40, r2, r3, r4, r5]) - hV (keyB [30, 40, r2, r3, r4, r5]) + FzF zq [30, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_40 :
    ∀ r2, r2 < 64 → allowed (code3 30 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 40, r2, r3, r4, r5]) - hH (keyL [30, 40, r2, r3, r4, r5]) +
      hV (keyT [30, 40, r2, r3, r4, r5]) - hV (keyB [30, 40, r2, r3, r4, r5]) + FzF zq [30, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_40 = true := by decide +kernel
  simp only [chkB30_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 41, r2, r3, r4, r5]) - hH (keyL [30, 41, r2, r3, r4, r5]) +
      hV (keyT [30, 41, r2, r3, r4, r5]) - hV (keyB [30, 41, r2, r3, r4, r5]) + FzF zq [30, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_41 :
    ∀ r2, r2 < 64 → allowed (code3 30 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 41, r2, r3, r4, r5]) - hH (keyL [30, 41, r2, r3, r4, r5]) +
      hV (keyT [30, 41, r2, r3, r4, r5]) - hV (keyB [30, 41, r2, r3, r4, r5]) + FzF zq [30, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_41 = true := by decide +kernel
  simp only [chkB30_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 42, r2, r3, r4, r5]) - hH (keyL [30, 42, r2, r3, r4, r5]) +
      hV (keyT [30, 42, r2, r3, r4, r5]) - hV (keyB [30, 42, r2, r3, r4, r5]) + FzF zq [30, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_42 :
    ∀ r2, r2 < 64 → allowed (code3 30 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 42, r2, r3, r4, r5]) - hH (keyL [30, 42, r2, r3, r4, r5]) +
      hV (keyT [30, 42, r2, r3, r4, r5]) - hV (keyB [30, 42, r2, r3, r4, r5]) + FzF zq [30, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_42 = true := by decide +kernel
  simp only [chkB30_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 43, r2, r3, r4, r5]) - hH (keyL [30, 43, r2, r3, r4, r5]) +
      hV (keyT [30, 43, r2, r3, r4, r5]) - hV (keyB [30, 43, r2, r3, r4, r5]) + FzF zq [30, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_43 :
    ∀ r2, r2 < 64 → allowed (code3 30 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 43, r2, r3, r4, r5]) - hH (keyL [30, 43, r2, r3, r4, r5]) +
      hV (keyT [30, 43, r2, r3, r4, r5]) - hV (keyB [30, 43, r2, r3, r4, r5]) + FzF zq [30, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_43 = true := by decide +kernel
  simp only [chkB30_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 44, r2, r3, r4, r5]) - hH (keyL [30, 44, r2, r3, r4, r5]) +
      hV (keyT [30, 44, r2, r3, r4, r5]) - hV (keyB [30, 44, r2, r3, r4, r5]) + FzF zq [30, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_44 :
    ∀ r2, r2 < 64 → allowed (code3 30 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 44, r2, r3, r4, r5]) - hH (keyL [30, 44, r2, r3, r4, r5]) +
      hV (keyT [30, 44, r2, r3, r4, r5]) - hV (keyB [30, 44, r2, r3, r4, r5]) + FzF zq [30, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_44 = true := by decide +kernel
  simp only [chkB30_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 45, r2, r3, r4, r5]) - hH (keyL [30, 45, r2, r3, r4, r5]) +
      hV (keyT [30, 45, r2, r3, r4, r5]) - hV (keyB [30, 45, r2, r3, r4, r5]) + FzF zq [30, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_45 :
    ∀ r2, r2 < 64 → allowed (code3 30 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 45, r2, r3, r4, r5]) - hH (keyL [30, 45, r2, r3, r4, r5]) +
      hV (keyT [30, 45, r2, r3, r4, r5]) - hV (keyB [30, 45, r2, r3, r4, r5]) + FzF zq [30, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_45 = true := by decide +kernel
  simp only [chkB30_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 46, r2, r3, r4, r5]) - hH (keyL [30, 46, r2, r3, r4, r5]) +
      hV (keyT [30, 46, r2, r3, r4, r5]) - hV (keyB [30, 46, r2, r3, r4, r5]) + FzF zq [30, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_46 :
    ∀ r2, r2 < 64 → allowed (code3 30 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 46, r2, r3, r4, r5]) - hH (keyL [30, 46, r2, r3, r4, r5]) +
      hV (keyT [30, 46, r2, r3, r4, r5]) - hV (keyB [30, 46, r2, r3, r4, r5]) + FzF zq [30, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_46 = true := by decide +kernel
  simp only [chkB30_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 47, r2, r3, r4, r5]) - hH (keyL [30, 47, r2, r3, r4, r5]) +
      hV (keyT [30, 47, r2, r3, r4, r5]) - hV (keyB [30, 47, r2, r3, r4, r5]) + FzF zq [30, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_47 :
    ∀ r2, r2 < 64 → allowed (code3 30 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 47, r2, r3, r4, r5]) - hH (keyL [30, 47, r2, r3, r4, r5]) +
      hV (keyT [30, 47, r2, r3, r4, r5]) - hV (keyB [30, 47, r2, r3, r4, r5]) + FzF zq [30, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_47 = true := by decide +kernel
  simp only [chkB30_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 48, r2, r3, r4, r5]) - hH (keyL [30, 48, r2, r3, r4, r5]) +
      hV (keyT [30, 48, r2, r3, r4, r5]) - hV (keyB [30, 48, r2, r3, r4, r5]) + FzF zq [30, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_48 :
    ∀ r2, r2 < 64 → allowed (code3 30 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 48, r2, r3, r4, r5]) - hH (keyL [30, 48, r2, r3, r4, r5]) +
      hV (keyT [30, 48, r2, r3, r4, r5]) - hV (keyB [30, 48, r2, r3, r4, r5]) + FzF zq [30, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_48 = true := by decide +kernel
  simp only [chkB30_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 49, r2, r3, r4, r5]) - hH (keyL [30, 49, r2, r3, r4, r5]) +
      hV (keyT [30, 49, r2, r3, r4, r5]) - hV (keyB [30, 49, r2, r3, r4, r5]) + FzF zq [30, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_49 :
    ∀ r2, r2 < 64 → allowed (code3 30 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 49, r2, r3, r4, r5]) - hH (keyL [30, 49, r2, r3, r4, r5]) +
      hV (keyT [30, 49, r2, r3, r4, r5]) - hV (keyB [30, 49, r2, r3, r4, r5]) + FzF zq [30, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_49 = true := by decide +kernel
  simp only [chkB30_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 50, r2, r3, r4, r5]) - hH (keyL [30, 50, r2, r3, r4, r5]) +
      hV (keyT [30, 50, r2, r3, r4, r5]) - hV (keyB [30, 50, r2, r3, r4, r5]) + FzF zq [30, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_50 :
    ∀ r2, r2 < 64 → allowed (code3 30 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 50, r2, r3, r4, r5]) - hH (keyL [30, 50, r2, r3, r4, r5]) +
      hV (keyT [30, 50, r2, r3, r4, r5]) - hV (keyB [30, 50, r2, r3, r4, r5]) + FzF zq [30, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_50 = true := by decide +kernel
  simp only [chkB30_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 51, r2, r3, r4, r5]) - hH (keyL [30, 51, r2, r3, r4, r5]) +
      hV (keyT [30, 51, r2, r3, r4, r5]) - hV (keyB [30, 51, r2, r3, r4, r5]) + FzF zq [30, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_51 :
    ∀ r2, r2 < 64 → allowed (code3 30 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 51, r2, r3, r4, r5]) - hH (keyL [30, 51, r2, r3, r4, r5]) +
      hV (keyT [30, 51, r2, r3, r4, r5]) - hV (keyB [30, 51, r2, r3, r4, r5]) + FzF zq [30, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_51 = true := by decide +kernel
  simp only [chkB30_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 52, r2, r3, r4, r5]) - hH (keyL [30, 52, r2, r3, r4, r5]) +
      hV (keyT [30, 52, r2, r3, r4, r5]) - hV (keyB [30, 52, r2, r3, r4, r5]) + FzF zq [30, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_52 :
    ∀ r2, r2 < 64 → allowed (code3 30 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 52, r2, r3, r4, r5]) - hH (keyL [30, 52, r2, r3, r4, r5]) +
      hV (keyT [30, 52, r2, r3, r4, r5]) - hV (keyB [30, 52, r2, r3, r4, r5]) + FzF zq [30, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_52 = true := by decide +kernel
  simp only [chkB30_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 53, r2, r3, r4, r5]) - hH (keyL [30, 53, r2, r3, r4, r5]) +
      hV (keyT [30, 53, r2, r3, r4, r5]) - hV (keyB [30, 53, r2, r3, r4, r5]) + FzF zq [30, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_53 :
    ∀ r2, r2 < 64 → allowed (code3 30 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 53, r2, r3, r4, r5]) - hH (keyL [30, 53, r2, r3, r4, r5]) +
      hV (keyT [30, 53, r2, r3, r4, r5]) - hV (keyB [30, 53, r2, r3, r4, r5]) + FzF zq [30, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_53 = true := by decide +kernel
  simp only [chkB30_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 54, r2, r3, r4, r5]) - hH (keyL [30, 54, r2, r3, r4, r5]) +
      hV (keyT [30, 54, r2, r3, r4, r5]) - hV (keyB [30, 54, r2, r3, r4, r5]) + FzF zq [30, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_54 :
    ∀ r2, r2 < 64 → allowed (code3 30 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 54, r2, r3, r4, r5]) - hH (keyL [30, 54, r2, r3, r4, r5]) +
      hV (keyT [30, 54, r2, r3, r4, r5]) - hV (keyB [30, 54, r2, r3, r4, r5]) + FzF zq [30, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_54 = true := by decide +kernel
  simp only [chkB30_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 55, r2, r3, r4, r5]) - hH (keyL [30, 55, r2, r3, r4, r5]) +
      hV (keyT [30, 55, r2, r3, r4, r5]) - hV (keyB [30, 55, r2, r3, r4, r5]) + FzF zq [30, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_55 :
    ∀ r2, r2 < 64 → allowed (code3 30 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 55, r2, r3, r4, r5]) - hH (keyL [30, 55, r2, r3, r4, r5]) +
      hV (keyT [30, 55, r2, r3, r4, r5]) - hV (keyB [30, 55, r2, r3, r4, r5]) + FzF zq [30, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_55 = true := by decide +kernel
  simp only [chkB30_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 56, r2, r3, r4, r5]) - hH (keyL [30, 56, r2, r3, r4, r5]) +
      hV (keyT [30, 56, r2, r3, r4, r5]) - hV (keyB [30, 56, r2, r3, r4, r5]) + FzF zq [30, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_56 :
    ∀ r2, r2 < 64 → allowed (code3 30 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 56, r2, r3, r4, r5]) - hH (keyL [30, 56, r2, r3, r4, r5]) +
      hV (keyT [30, 56, r2, r3, r4, r5]) - hV (keyB [30, 56, r2, r3, r4, r5]) + FzF zq [30, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_56 = true := by decide +kernel
  simp only [chkB30_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 57, r2, r3, r4, r5]) - hH (keyL [30, 57, r2, r3, r4, r5]) +
      hV (keyT [30, 57, r2, r3, r4, r5]) - hV (keyB [30, 57, r2, r3, r4, r5]) + FzF zq [30, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_57 :
    ∀ r2, r2 < 64 → allowed (code3 30 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 57, r2, r3, r4, r5]) - hH (keyL [30, 57, r2, r3, r4, r5]) +
      hV (keyT [30, 57, r2, r3, r4, r5]) - hV (keyB [30, 57, r2, r3, r4, r5]) + FzF zq [30, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_57 = true := by decide +kernel
  simp only [chkB30_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 58, r2, r3, r4, r5]) - hH (keyL [30, 58, r2, r3, r4, r5]) +
      hV (keyT [30, 58, r2, r3, r4, r5]) - hV (keyB [30, 58, r2, r3, r4, r5]) + FzF zq [30, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_58 :
    ∀ r2, r2 < 64 → allowed (code3 30 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 58, r2, r3, r4, r5]) - hH (keyL [30, 58, r2, r3, r4, r5]) +
      hV (keyT [30, 58, r2, r3, r4, r5]) - hV (keyB [30, 58, r2, r3, r4, r5]) + FzF zq [30, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_58 = true := by decide +kernel
  simp only [chkB30_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 59, r2, r3, r4, r5]) - hH (keyL [30, 59, r2, r3, r4, r5]) +
      hV (keyT [30, 59, r2, r3, r4, r5]) - hV (keyB [30, 59, r2, r3, r4, r5]) + FzF zq [30, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_59 :
    ∀ r2, r2 < 64 → allowed (code3 30 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 59, r2, r3, r4, r5]) - hH (keyL [30, 59, r2, r3, r4, r5]) +
      hV (keyT [30, 59, r2, r3, r4, r5]) - hV (keyB [30, 59, r2, r3, r4, r5]) + FzF zq [30, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_59 = true := by decide +kernel
  simp only [chkB30_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 60, r2, r3, r4, r5]) - hH (keyL [30, 60, r2, r3, r4, r5]) +
      hV (keyT [30, 60, r2, r3, r4, r5]) - hV (keyB [30, 60, r2, r3, r4, r5]) + FzF zq [30, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_60 :
    ∀ r2, r2 < 64 → allowed (code3 30 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 60, r2, r3, r4, r5]) - hH (keyL [30, 60, r2, r3, r4, r5]) +
      hV (keyT [30, 60, r2, r3, r4, r5]) - hV (keyB [30, 60, r2, r3, r4, r5]) + FzF zq [30, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_60 = true := by decide +kernel
  simp only [chkB30_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 61, r2, r3, r4, r5]) - hH (keyL [30, 61, r2, r3, r4, r5]) +
      hV (keyT [30, 61, r2, r3, r4, r5]) - hV (keyB [30, 61, r2, r3, r4, r5]) + FzF zq [30, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_61 :
    ∀ r2, r2 < 64 → allowed (code3 30 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 61, r2, r3, r4, r5]) - hH (keyL [30, 61, r2, r3, r4, r5]) +
      hV (keyT [30, 61, r2, r3, r4, r5]) - hV (keyB [30, 61, r2, r3, r4, r5]) + FzF zq [30, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_61 = true := by decide +kernel
  simp only [chkB30_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 62, r2, r3, r4, r5]) - hH (keyL [30, 62, r2, r3, r4, r5]) +
      hV (keyT [30, 62, r2, r3, r4, r5]) - hV (keyB [30, 62, r2, r3, r4, r5]) + FzF zq [30, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_62 :
    ∀ r2, r2 < 64 → allowed (code3 30 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 62, r2, r3, r4, r5]) - hH (keyL [30, 62, r2, r3, r4, r5]) +
      hV (keyT [30, 62, r2, r3, r4, r5]) - hV (keyB [30, 62, r2, r3, r4, r5]) + FzF zq [30, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_62 = true := by decide +kernel
  simp only [chkB30_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB30_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 30 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [30, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 63, r2, r3, r4, r5]) - hH (keyL [30, 63, r2, r3, r4, r5]) +
      hV (keyT [30, 63, r2, r3, r4, r5]) - hV (keyB [30, 63, r2, r3, r4, r5]) + FzF zq [30, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk30_63 :
    ∀ r2, r2 < 64 → allowed (code3 30 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, 63, r2, r3, r4, r5]) - hH (keyL [30, 63, r2, r3, r4, r5]) +
      hV (keyT [30, 63, r2, r3, r4, r5]) - hV (keyB [30, 63, r2, r3, r4, r5]) + FzF zq [30, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB30_63 = true := by decide +kernel
  simp only [chkB30_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 30 satisfies the certificate inequality. -/
theorem chk30 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 30 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [30, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [30, r1, r2, r3, r4, r5]) - hH (keyL [30, r1, r2, r3, r4, r5]) +
      hV (keyT [30, r1, r2, r3, r4, r5]) - hV (keyB [30, r1, r2, r3, r4, r5]) + FzF zq [30, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk30_0
  · exact chk30_1
  · exact chk30_2
  · exact chk30_3
  · exact chk30_4
  · exact chk30_5
  · exact chk30_6
  · exact chk30_7
  · exact chk30_8
  · exact chk30_9
  · exact chk30_10
  · exact chk30_11
  · exact chk30_12
  · exact chk30_13
  · exact chk30_14
  · exact chk30_15
  · exact chk30_16
  · exact chk30_17
  · exact chk30_18
  · exact chk30_19
  · exact chk30_20
  · exact chk30_21
  · exact chk30_22
  · exact chk30_23
  · exact chk30_24
  · exact chk30_25
  · exact chk30_26
  · exact chk30_27
  · exact chk30_28
  · exact chk30_29
  · exact chk30_30
  · exact chk30_31
  · exact chk30_32
  · exact chk30_33
  · exact chk30_34
  · exact chk30_35
  · exact chk30_36
  · exact chk30_37
  · exact chk30_38
  · exact chk30_39
  · exact chk30_40
  · exact chk30_41
  · exact chk30_42
  · exact chk30_43
  · exact chk30_44
  · exact chk30_45
  · exact chk30_46
  · exact chk30_47
  · exact chk30_48
  · exact chk30_49
  · exact chk30_50
  · exact chk30_51
  · exact chk30_52
  · exact chk30_53
  · exact chk30_54
  · exact chk30_55
  · exact chk30_56
  · exact chk30_57
  · exact chk30_58
  · exact chk30_59
  · exact chk30_60
  · exact chk30_61
  · exact chk30_62
  · exact chk30_63

end ThinCoupled.Proto6
