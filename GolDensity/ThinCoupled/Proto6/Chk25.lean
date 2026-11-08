import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB25_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 0, r2, r3, r4, r5]) - hH (keyL [25, 0, r2, r3, r4, r5]) +
      hV (keyT [25, 0, r2, r3, r4, r5]) - hV (keyB [25, 0, r2, r3, r4, r5]) + FzF zq [25, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_0 :
    ∀ r2, r2 < 64 → allowed (code3 25 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 0, r2, r3, r4, r5]) - hH (keyL [25, 0, r2, r3, r4, r5]) +
      hV (keyT [25, 0, r2, r3, r4, r5]) - hV (keyB [25, 0, r2, r3, r4, r5]) + FzF zq [25, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_0 = true := by decide +kernel
  simp only [chkB25_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 1, r2, r3, r4, r5]) - hH (keyL [25, 1, r2, r3, r4, r5]) +
      hV (keyT [25, 1, r2, r3, r4, r5]) - hV (keyB [25, 1, r2, r3, r4, r5]) + FzF zq [25, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_1 :
    ∀ r2, r2 < 64 → allowed (code3 25 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 1, r2, r3, r4, r5]) - hH (keyL [25, 1, r2, r3, r4, r5]) +
      hV (keyT [25, 1, r2, r3, r4, r5]) - hV (keyB [25, 1, r2, r3, r4, r5]) + FzF zq [25, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_1 = true := by decide +kernel
  simp only [chkB25_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 2, r2, r3, r4, r5]) - hH (keyL [25, 2, r2, r3, r4, r5]) +
      hV (keyT [25, 2, r2, r3, r4, r5]) - hV (keyB [25, 2, r2, r3, r4, r5]) + FzF zq [25, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_2 :
    ∀ r2, r2 < 64 → allowed (code3 25 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 2, r2, r3, r4, r5]) - hH (keyL [25, 2, r2, r3, r4, r5]) +
      hV (keyT [25, 2, r2, r3, r4, r5]) - hV (keyB [25, 2, r2, r3, r4, r5]) + FzF zq [25, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_2 = true := by decide +kernel
  simp only [chkB25_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 3, r2, r3, r4, r5]) - hH (keyL [25, 3, r2, r3, r4, r5]) +
      hV (keyT [25, 3, r2, r3, r4, r5]) - hV (keyB [25, 3, r2, r3, r4, r5]) + FzF zq [25, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_3 :
    ∀ r2, r2 < 64 → allowed (code3 25 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 3, r2, r3, r4, r5]) - hH (keyL [25, 3, r2, r3, r4, r5]) +
      hV (keyT [25, 3, r2, r3, r4, r5]) - hV (keyB [25, 3, r2, r3, r4, r5]) + FzF zq [25, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_3 = true := by decide +kernel
  simp only [chkB25_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 4, r2, r3, r4, r5]) - hH (keyL [25, 4, r2, r3, r4, r5]) +
      hV (keyT [25, 4, r2, r3, r4, r5]) - hV (keyB [25, 4, r2, r3, r4, r5]) + FzF zq [25, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_4 :
    ∀ r2, r2 < 64 → allowed (code3 25 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 4, r2, r3, r4, r5]) - hH (keyL [25, 4, r2, r3, r4, r5]) +
      hV (keyT [25, 4, r2, r3, r4, r5]) - hV (keyB [25, 4, r2, r3, r4, r5]) + FzF zq [25, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_4 = true := by decide +kernel
  simp only [chkB25_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 5, r2, r3, r4, r5]) - hH (keyL [25, 5, r2, r3, r4, r5]) +
      hV (keyT [25, 5, r2, r3, r4, r5]) - hV (keyB [25, 5, r2, r3, r4, r5]) + FzF zq [25, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_5 :
    ∀ r2, r2 < 64 → allowed (code3 25 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 5, r2, r3, r4, r5]) - hH (keyL [25, 5, r2, r3, r4, r5]) +
      hV (keyT [25, 5, r2, r3, r4, r5]) - hV (keyB [25, 5, r2, r3, r4, r5]) + FzF zq [25, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_5 = true := by decide +kernel
  simp only [chkB25_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 6, r2, r3, r4, r5]) - hH (keyL [25, 6, r2, r3, r4, r5]) +
      hV (keyT [25, 6, r2, r3, r4, r5]) - hV (keyB [25, 6, r2, r3, r4, r5]) + FzF zq [25, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_6 :
    ∀ r2, r2 < 64 → allowed (code3 25 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 6, r2, r3, r4, r5]) - hH (keyL [25, 6, r2, r3, r4, r5]) +
      hV (keyT [25, 6, r2, r3, r4, r5]) - hV (keyB [25, 6, r2, r3, r4, r5]) + FzF zq [25, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_6 = true := by decide +kernel
  simp only [chkB25_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 7, r2, r3, r4, r5]) - hH (keyL [25, 7, r2, r3, r4, r5]) +
      hV (keyT [25, 7, r2, r3, r4, r5]) - hV (keyB [25, 7, r2, r3, r4, r5]) + FzF zq [25, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_7 :
    ∀ r2, r2 < 64 → allowed (code3 25 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 7, r2, r3, r4, r5]) - hH (keyL [25, 7, r2, r3, r4, r5]) +
      hV (keyT [25, 7, r2, r3, r4, r5]) - hV (keyB [25, 7, r2, r3, r4, r5]) + FzF zq [25, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_7 = true := by decide +kernel
  simp only [chkB25_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 8, r2, r3, r4, r5]) - hH (keyL [25, 8, r2, r3, r4, r5]) +
      hV (keyT [25, 8, r2, r3, r4, r5]) - hV (keyB [25, 8, r2, r3, r4, r5]) + FzF zq [25, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_8 :
    ∀ r2, r2 < 64 → allowed (code3 25 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 8, r2, r3, r4, r5]) - hH (keyL [25, 8, r2, r3, r4, r5]) +
      hV (keyT [25, 8, r2, r3, r4, r5]) - hV (keyB [25, 8, r2, r3, r4, r5]) + FzF zq [25, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_8 = true := by decide +kernel
  simp only [chkB25_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 9, r2, r3, r4, r5]) - hH (keyL [25, 9, r2, r3, r4, r5]) +
      hV (keyT [25, 9, r2, r3, r4, r5]) - hV (keyB [25, 9, r2, r3, r4, r5]) + FzF zq [25, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_9 :
    ∀ r2, r2 < 64 → allowed (code3 25 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 9, r2, r3, r4, r5]) - hH (keyL [25, 9, r2, r3, r4, r5]) +
      hV (keyT [25, 9, r2, r3, r4, r5]) - hV (keyB [25, 9, r2, r3, r4, r5]) + FzF zq [25, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_9 = true := by decide +kernel
  simp only [chkB25_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 10, r2, r3, r4, r5]) - hH (keyL [25, 10, r2, r3, r4, r5]) +
      hV (keyT [25, 10, r2, r3, r4, r5]) - hV (keyB [25, 10, r2, r3, r4, r5]) + FzF zq [25, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_10 :
    ∀ r2, r2 < 64 → allowed (code3 25 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 10, r2, r3, r4, r5]) - hH (keyL [25, 10, r2, r3, r4, r5]) +
      hV (keyT [25, 10, r2, r3, r4, r5]) - hV (keyB [25, 10, r2, r3, r4, r5]) + FzF zq [25, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_10 = true := by decide +kernel
  simp only [chkB25_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 11, r2, r3, r4, r5]) - hH (keyL [25, 11, r2, r3, r4, r5]) +
      hV (keyT [25, 11, r2, r3, r4, r5]) - hV (keyB [25, 11, r2, r3, r4, r5]) + FzF zq [25, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_11 :
    ∀ r2, r2 < 64 → allowed (code3 25 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 11, r2, r3, r4, r5]) - hH (keyL [25, 11, r2, r3, r4, r5]) +
      hV (keyT [25, 11, r2, r3, r4, r5]) - hV (keyB [25, 11, r2, r3, r4, r5]) + FzF zq [25, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_11 = true := by decide +kernel
  simp only [chkB25_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 12, r2, r3, r4, r5]) - hH (keyL [25, 12, r2, r3, r4, r5]) +
      hV (keyT [25, 12, r2, r3, r4, r5]) - hV (keyB [25, 12, r2, r3, r4, r5]) + FzF zq [25, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_12 :
    ∀ r2, r2 < 64 → allowed (code3 25 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 12, r2, r3, r4, r5]) - hH (keyL [25, 12, r2, r3, r4, r5]) +
      hV (keyT [25, 12, r2, r3, r4, r5]) - hV (keyB [25, 12, r2, r3, r4, r5]) + FzF zq [25, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_12 = true := by decide +kernel
  simp only [chkB25_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 13, r2, r3, r4, r5]) - hH (keyL [25, 13, r2, r3, r4, r5]) +
      hV (keyT [25, 13, r2, r3, r4, r5]) - hV (keyB [25, 13, r2, r3, r4, r5]) + FzF zq [25, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_13 :
    ∀ r2, r2 < 64 → allowed (code3 25 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 13, r2, r3, r4, r5]) - hH (keyL [25, 13, r2, r3, r4, r5]) +
      hV (keyT [25, 13, r2, r3, r4, r5]) - hV (keyB [25, 13, r2, r3, r4, r5]) + FzF zq [25, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_13 = true := by decide +kernel
  simp only [chkB25_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 14, r2, r3, r4, r5]) - hH (keyL [25, 14, r2, r3, r4, r5]) +
      hV (keyT [25, 14, r2, r3, r4, r5]) - hV (keyB [25, 14, r2, r3, r4, r5]) + FzF zq [25, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_14 :
    ∀ r2, r2 < 64 → allowed (code3 25 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 14, r2, r3, r4, r5]) - hH (keyL [25, 14, r2, r3, r4, r5]) +
      hV (keyT [25, 14, r2, r3, r4, r5]) - hV (keyB [25, 14, r2, r3, r4, r5]) + FzF zq [25, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_14 = true := by decide +kernel
  simp only [chkB25_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 15, r2, r3, r4, r5]) - hH (keyL [25, 15, r2, r3, r4, r5]) +
      hV (keyT [25, 15, r2, r3, r4, r5]) - hV (keyB [25, 15, r2, r3, r4, r5]) + FzF zq [25, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_15 :
    ∀ r2, r2 < 64 → allowed (code3 25 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 15, r2, r3, r4, r5]) - hH (keyL [25, 15, r2, r3, r4, r5]) +
      hV (keyT [25, 15, r2, r3, r4, r5]) - hV (keyB [25, 15, r2, r3, r4, r5]) + FzF zq [25, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_15 = true := by decide +kernel
  simp only [chkB25_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 16, r2, r3, r4, r5]) - hH (keyL [25, 16, r2, r3, r4, r5]) +
      hV (keyT [25, 16, r2, r3, r4, r5]) - hV (keyB [25, 16, r2, r3, r4, r5]) + FzF zq [25, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_16 :
    ∀ r2, r2 < 64 → allowed (code3 25 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 16, r2, r3, r4, r5]) - hH (keyL [25, 16, r2, r3, r4, r5]) +
      hV (keyT [25, 16, r2, r3, r4, r5]) - hV (keyB [25, 16, r2, r3, r4, r5]) + FzF zq [25, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_16 = true := by decide +kernel
  simp only [chkB25_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 17, r2, r3, r4, r5]) - hH (keyL [25, 17, r2, r3, r4, r5]) +
      hV (keyT [25, 17, r2, r3, r4, r5]) - hV (keyB [25, 17, r2, r3, r4, r5]) + FzF zq [25, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_17 :
    ∀ r2, r2 < 64 → allowed (code3 25 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 17, r2, r3, r4, r5]) - hH (keyL [25, 17, r2, r3, r4, r5]) +
      hV (keyT [25, 17, r2, r3, r4, r5]) - hV (keyB [25, 17, r2, r3, r4, r5]) + FzF zq [25, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_17 = true := by decide +kernel
  simp only [chkB25_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 18, r2, r3, r4, r5]) - hH (keyL [25, 18, r2, r3, r4, r5]) +
      hV (keyT [25, 18, r2, r3, r4, r5]) - hV (keyB [25, 18, r2, r3, r4, r5]) + FzF zq [25, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_18 :
    ∀ r2, r2 < 64 → allowed (code3 25 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 18, r2, r3, r4, r5]) - hH (keyL [25, 18, r2, r3, r4, r5]) +
      hV (keyT [25, 18, r2, r3, r4, r5]) - hV (keyB [25, 18, r2, r3, r4, r5]) + FzF zq [25, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_18 = true := by decide +kernel
  simp only [chkB25_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 19, r2, r3, r4, r5]) - hH (keyL [25, 19, r2, r3, r4, r5]) +
      hV (keyT [25, 19, r2, r3, r4, r5]) - hV (keyB [25, 19, r2, r3, r4, r5]) + FzF zq [25, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_19 :
    ∀ r2, r2 < 64 → allowed (code3 25 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 19, r2, r3, r4, r5]) - hH (keyL [25, 19, r2, r3, r4, r5]) +
      hV (keyT [25, 19, r2, r3, r4, r5]) - hV (keyB [25, 19, r2, r3, r4, r5]) + FzF zq [25, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_19 = true := by decide +kernel
  simp only [chkB25_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 20, r2, r3, r4, r5]) - hH (keyL [25, 20, r2, r3, r4, r5]) +
      hV (keyT [25, 20, r2, r3, r4, r5]) - hV (keyB [25, 20, r2, r3, r4, r5]) + FzF zq [25, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_20 :
    ∀ r2, r2 < 64 → allowed (code3 25 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 20, r2, r3, r4, r5]) - hH (keyL [25, 20, r2, r3, r4, r5]) +
      hV (keyT [25, 20, r2, r3, r4, r5]) - hV (keyB [25, 20, r2, r3, r4, r5]) + FzF zq [25, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_20 = true := by decide +kernel
  simp only [chkB25_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 21, r2, r3, r4, r5]) - hH (keyL [25, 21, r2, r3, r4, r5]) +
      hV (keyT [25, 21, r2, r3, r4, r5]) - hV (keyB [25, 21, r2, r3, r4, r5]) + FzF zq [25, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_21 :
    ∀ r2, r2 < 64 → allowed (code3 25 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 21, r2, r3, r4, r5]) - hH (keyL [25, 21, r2, r3, r4, r5]) +
      hV (keyT [25, 21, r2, r3, r4, r5]) - hV (keyB [25, 21, r2, r3, r4, r5]) + FzF zq [25, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_21 = true := by decide +kernel
  simp only [chkB25_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 22, r2, r3, r4, r5]) - hH (keyL [25, 22, r2, r3, r4, r5]) +
      hV (keyT [25, 22, r2, r3, r4, r5]) - hV (keyB [25, 22, r2, r3, r4, r5]) + FzF zq [25, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_22 :
    ∀ r2, r2 < 64 → allowed (code3 25 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 22, r2, r3, r4, r5]) - hH (keyL [25, 22, r2, r3, r4, r5]) +
      hV (keyT [25, 22, r2, r3, r4, r5]) - hV (keyB [25, 22, r2, r3, r4, r5]) + FzF zq [25, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_22 = true := by decide +kernel
  simp only [chkB25_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 23, r2, r3, r4, r5]) - hH (keyL [25, 23, r2, r3, r4, r5]) +
      hV (keyT [25, 23, r2, r3, r4, r5]) - hV (keyB [25, 23, r2, r3, r4, r5]) + FzF zq [25, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_23 :
    ∀ r2, r2 < 64 → allowed (code3 25 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 23, r2, r3, r4, r5]) - hH (keyL [25, 23, r2, r3, r4, r5]) +
      hV (keyT [25, 23, r2, r3, r4, r5]) - hV (keyB [25, 23, r2, r3, r4, r5]) + FzF zq [25, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_23 = true := by decide +kernel
  simp only [chkB25_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 24, r2, r3, r4, r5]) - hH (keyL [25, 24, r2, r3, r4, r5]) +
      hV (keyT [25, 24, r2, r3, r4, r5]) - hV (keyB [25, 24, r2, r3, r4, r5]) + FzF zq [25, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_24 :
    ∀ r2, r2 < 64 → allowed (code3 25 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 24, r2, r3, r4, r5]) - hH (keyL [25, 24, r2, r3, r4, r5]) +
      hV (keyT [25, 24, r2, r3, r4, r5]) - hV (keyB [25, 24, r2, r3, r4, r5]) + FzF zq [25, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_24 = true := by decide +kernel
  simp only [chkB25_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 25, r2, r3, r4, r5]) - hH (keyL [25, 25, r2, r3, r4, r5]) +
      hV (keyT [25, 25, r2, r3, r4, r5]) - hV (keyB [25, 25, r2, r3, r4, r5]) + FzF zq [25, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_25 :
    ∀ r2, r2 < 64 → allowed (code3 25 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 25, r2, r3, r4, r5]) - hH (keyL [25, 25, r2, r3, r4, r5]) +
      hV (keyT [25, 25, r2, r3, r4, r5]) - hV (keyB [25, 25, r2, r3, r4, r5]) + FzF zq [25, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_25 = true := by decide +kernel
  simp only [chkB25_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 26, r2, r3, r4, r5]) - hH (keyL [25, 26, r2, r3, r4, r5]) +
      hV (keyT [25, 26, r2, r3, r4, r5]) - hV (keyB [25, 26, r2, r3, r4, r5]) + FzF zq [25, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_26 :
    ∀ r2, r2 < 64 → allowed (code3 25 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 26, r2, r3, r4, r5]) - hH (keyL [25, 26, r2, r3, r4, r5]) +
      hV (keyT [25, 26, r2, r3, r4, r5]) - hV (keyB [25, 26, r2, r3, r4, r5]) + FzF zq [25, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_26 = true := by decide +kernel
  simp only [chkB25_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 27, r2, r3, r4, r5]) - hH (keyL [25, 27, r2, r3, r4, r5]) +
      hV (keyT [25, 27, r2, r3, r4, r5]) - hV (keyB [25, 27, r2, r3, r4, r5]) + FzF zq [25, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_27 :
    ∀ r2, r2 < 64 → allowed (code3 25 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 27, r2, r3, r4, r5]) - hH (keyL [25, 27, r2, r3, r4, r5]) +
      hV (keyT [25, 27, r2, r3, r4, r5]) - hV (keyB [25, 27, r2, r3, r4, r5]) + FzF zq [25, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_27 = true := by decide +kernel
  simp only [chkB25_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 28, r2, r3, r4, r5]) - hH (keyL [25, 28, r2, r3, r4, r5]) +
      hV (keyT [25, 28, r2, r3, r4, r5]) - hV (keyB [25, 28, r2, r3, r4, r5]) + FzF zq [25, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_28 :
    ∀ r2, r2 < 64 → allowed (code3 25 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 28, r2, r3, r4, r5]) - hH (keyL [25, 28, r2, r3, r4, r5]) +
      hV (keyT [25, 28, r2, r3, r4, r5]) - hV (keyB [25, 28, r2, r3, r4, r5]) + FzF zq [25, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_28 = true := by decide +kernel
  simp only [chkB25_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 29, r2, r3, r4, r5]) - hH (keyL [25, 29, r2, r3, r4, r5]) +
      hV (keyT [25, 29, r2, r3, r4, r5]) - hV (keyB [25, 29, r2, r3, r4, r5]) + FzF zq [25, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_29 :
    ∀ r2, r2 < 64 → allowed (code3 25 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 29, r2, r3, r4, r5]) - hH (keyL [25, 29, r2, r3, r4, r5]) +
      hV (keyT [25, 29, r2, r3, r4, r5]) - hV (keyB [25, 29, r2, r3, r4, r5]) + FzF zq [25, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_29 = true := by decide +kernel
  simp only [chkB25_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 30, r2, r3, r4, r5]) - hH (keyL [25, 30, r2, r3, r4, r5]) +
      hV (keyT [25, 30, r2, r3, r4, r5]) - hV (keyB [25, 30, r2, r3, r4, r5]) + FzF zq [25, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_30 :
    ∀ r2, r2 < 64 → allowed (code3 25 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 30, r2, r3, r4, r5]) - hH (keyL [25, 30, r2, r3, r4, r5]) +
      hV (keyT [25, 30, r2, r3, r4, r5]) - hV (keyB [25, 30, r2, r3, r4, r5]) + FzF zq [25, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_30 = true := by decide +kernel
  simp only [chkB25_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 31, r2, r3, r4, r5]) - hH (keyL [25, 31, r2, r3, r4, r5]) +
      hV (keyT [25, 31, r2, r3, r4, r5]) - hV (keyB [25, 31, r2, r3, r4, r5]) + FzF zq [25, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_31 :
    ∀ r2, r2 < 64 → allowed (code3 25 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 31, r2, r3, r4, r5]) - hH (keyL [25, 31, r2, r3, r4, r5]) +
      hV (keyT [25, 31, r2, r3, r4, r5]) - hV (keyB [25, 31, r2, r3, r4, r5]) + FzF zq [25, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_31 = true := by decide +kernel
  simp only [chkB25_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 32, r2, r3, r4, r5]) - hH (keyL [25, 32, r2, r3, r4, r5]) +
      hV (keyT [25, 32, r2, r3, r4, r5]) - hV (keyB [25, 32, r2, r3, r4, r5]) + FzF zq [25, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_32 :
    ∀ r2, r2 < 64 → allowed (code3 25 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 32, r2, r3, r4, r5]) - hH (keyL [25, 32, r2, r3, r4, r5]) +
      hV (keyT [25, 32, r2, r3, r4, r5]) - hV (keyB [25, 32, r2, r3, r4, r5]) + FzF zq [25, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_32 = true := by decide +kernel
  simp only [chkB25_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 33, r2, r3, r4, r5]) - hH (keyL [25, 33, r2, r3, r4, r5]) +
      hV (keyT [25, 33, r2, r3, r4, r5]) - hV (keyB [25, 33, r2, r3, r4, r5]) + FzF zq [25, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_33 :
    ∀ r2, r2 < 64 → allowed (code3 25 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 33, r2, r3, r4, r5]) - hH (keyL [25, 33, r2, r3, r4, r5]) +
      hV (keyT [25, 33, r2, r3, r4, r5]) - hV (keyB [25, 33, r2, r3, r4, r5]) + FzF zq [25, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_33 = true := by decide +kernel
  simp only [chkB25_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 34, r2, r3, r4, r5]) - hH (keyL [25, 34, r2, r3, r4, r5]) +
      hV (keyT [25, 34, r2, r3, r4, r5]) - hV (keyB [25, 34, r2, r3, r4, r5]) + FzF zq [25, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_34 :
    ∀ r2, r2 < 64 → allowed (code3 25 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 34, r2, r3, r4, r5]) - hH (keyL [25, 34, r2, r3, r4, r5]) +
      hV (keyT [25, 34, r2, r3, r4, r5]) - hV (keyB [25, 34, r2, r3, r4, r5]) + FzF zq [25, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_34 = true := by decide +kernel
  simp only [chkB25_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 35, r2, r3, r4, r5]) - hH (keyL [25, 35, r2, r3, r4, r5]) +
      hV (keyT [25, 35, r2, r3, r4, r5]) - hV (keyB [25, 35, r2, r3, r4, r5]) + FzF zq [25, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_35 :
    ∀ r2, r2 < 64 → allowed (code3 25 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 35, r2, r3, r4, r5]) - hH (keyL [25, 35, r2, r3, r4, r5]) +
      hV (keyT [25, 35, r2, r3, r4, r5]) - hV (keyB [25, 35, r2, r3, r4, r5]) + FzF zq [25, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_35 = true := by decide +kernel
  simp only [chkB25_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 36, r2, r3, r4, r5]) - hH (keyL [25, 36, r2, r3, r4, r5]) +
      hV (keyT [25, 36, r2, r3, r4, r5]) - hV (keyB [25, 36, r2, r3, r4, r5]) + FzF zq [25, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_36 :
    ∀ r2, r2 < 64 → allowed (code3 25 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 36, r2, r3, r4, r5]) - hH (keyL [25, 36, r2, r3, r4, r5]) +
      hV (keyT [25, 36, r2, r3, r4, r5]) - hV (keyB [25, 36, r2, r3, r4, r5]) + FzF zq [25, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_36 = true := by decide +kernel
  simp only [chkB25_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 37, r2, r3, r4, r5]) - hH (keyL [25, 37, r2, r3, r4, r5]) +
      hV (keyT [25, 37, r2, r3, r4, r5]) - hV (keyB [25, 37, r2, r3, r4, r5]) + FzF zq [25, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_37 :
    ∀ r2, r2 < 64 → allowed (code3 25 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 37, r2, r3, r4, r5]) - hH (keyL [25, 37, r2, r3, r4, r5]) +
      hV (keyT [25, 37, r2, r3, r4, r5]) - hV (keyB [25, 37, r2, r3, r4, r5]) + FzF zq [25, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_37 = true := by decide +kernel
  simp only [chkB25_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 38, r2, r3, r4, r5]) - hH (keyL [25, 38, r2, r3, r4, r5]) +
      hV (keyT [25, 38, r2, r3, r4, r5]) - hV (keyB [25, 38, r2, r3, r4, r5]) + FzF zq [25, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_38 :
    ∀ r2, r2 < 64 → allowed (code3 25 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 38, r2, r3, r4, r5]) - hH (keyL [25, 38, r2, r3, r4, r5]) +
      hV (keyT [25, 38, r2, r3, r4, r5]) - hV (keyB [25, 38, r2, r3, r4, r5]) + FzF zq [25, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_38 = true := by decide +kernel
  simp only [chkB25_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 39, r2, r3, r4, r5]) - hH (keyL [25, 39, r2, r3, r4, r5]) +
      hV (keyT [25, 39, r2, r3, r4, r5]) - hV (keyB [25, 39, r2, r3, r4, r5]) + FzF zq [25, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_39 :
    ∀ r2, r2 < 64 → allowed (code3 25 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 39, r2, r3, r4, r5]) - hH (keyL [25, 39, r2, r3, r4, r5]) +
      hV (keyT [25, 39, r2, r3, r4, r5]) - hV (keyB [25, 39, r2, r3, r4, r5]) + FzF zq [25, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_39 = true := by decide +kernel
  simp only [chkB25_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 40, r2, r3, r4, r5]) - hH (keyL [25, 40, r2, r3, r4, r5]) +
      hV (keyT [25, 40, r2, r3, r4, r5]) - hV (keyB [25, 40, r2, r3, r4, r5]) + FzF zq [25, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_40 :
    ∀ r2, r2 < 64 → allowed (code3 25 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 40, r2, r3, r4, r5]) - hH (keyL [25, 40, r2, r3, r4, r5]) +
      hV (keyT [25, 40, r2, r3, r4, r5]) - hV (keyB [25, 40, r2, r3, r4, r5]) + FzF zq [25, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_40 = true := by decide +kernel
  simp only [chkB25_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 41, r2, r3, r4, r5]) - hH (keyL [25, 41, r2, r3, r4, r5]) +
      hV (keyT [25, 41, r2, r3, r4, r5]) - hV (keyB [25, 41, r2, r3, r4, r5]) + FzF zq [25, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_41 :
    ∀ r2, r2 < 64 → allowed (code3 25 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 41, r2, r3, r4, r5]) - hH (keyL [25, 41, r2, r3, r4, r5]) +
      hV (keyT [25, 41, r2, r3, r4, r5]) - hV (keyB [25, 41, r2, r3, r4, r5]) + FzF zq [25, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_41 = true := by decide +kernel
  simp only [chkB25_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 42, r2, r3, r4, r5]) - hH (keyL [25, 42, r2, r3, r4, r5]) +
      hV (keyT [25, 42, r2, r3, r4, r5]) - hV (keyB [25, 42, r2, r3, r4, r5]) + FzF zq [25, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_42 :
    ∀ r2, r2 < 64 → allowed (code3 25 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 42, r2, r3, r4, r5]) - hH (keyL [25, 42, r2, r3, r4, r5]) +
      hV (keyT [25, 42, r2, r3, r4, r5]) - hV (keyB [25, 42, r2, r3, r4, r5]) + FzF zq [25, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_42 = true := by decide +kernel
  simp only [chkB25_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 43, r2, r3, r4, r5]) - hH (keyL [25, 43, r2, r3, r4, r5]) +
      hV (keyT [25, 43, r2, r3, r4, r5]) - hV (keyB [25, 43, r2, r3, r4, r5]) + FzF zq [25, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_43 :
    ∀ r2, r2 < 64 → allowed (code3 25 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 43, r2, r3, r4, r5]) - hH (keyL [25, 43, r2, r3, r4, r5]) +
      hV (keyT [25, 43, r2, r3, r4, r5]) - hV (keyB [25, 43, r2, r3, r4, r5]) + FzF zq [25, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_43 = true := by decide +kernel
  simp only [chkB25_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 44, r2, r3, r4, r5]) - hH (keyL [25, 44, r2, r3, r4, r5]) +
      hV (keyT [25, 44, r2, r3, r4, r5]) - hV (keyB [25, 44, r2, r3, r4, r5]) + FzF zq [25, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_44 :
    ∀ r2, r2 < 64 → allowed (code3 25 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 44, r2, r3, r4, r5]) - hH (keyL [25, 44, r2, r3, r4, r5]) +
      hV (keyT [25, 44, r2, r3, r4, r5]) - hV (keyB [25, 44, r2, r3, r4, r5]) + FzF zq [25, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_44 = true := by decide +kernel
  simp only [chkB25_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 45, r2, r3, r4, r5]) - hH (keyL [25, 45, r2, r3, r4, r5]) +
      hV (keyT [25, 45, r2, r3, r4, r5]) - hV (keyB [25, 45, r2, r3, r4, r5]) + FzF zq [25, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_45 :
    ∀ r2, r2 < 64 → allowed (code3 25 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 45, r2, r3, r4, r5]) - hH (keyL [25, 45, r2, r3, r4, r5]) +
      hV (keyT [25, 45, r2, r3, r4, r5]) - hV (keyB [25, 45, r2, r3, r4, r5]) + FzF zq [25, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_45 = true := by decide +kernel
  simp only [chkB25_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 46, r2, r3, r4, r5]) - hH (keyL [25, 46, r2, r3, r4, r5]) +
      hV (keyT [25, 46, r2, r3, r4, r5]) - hV (keyB [25, 46, r2, r3, r4, r5]) + FzF zq [25, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_46 :
    ∀ r2, r2 < 64 → allowed (code3 25 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 46, r2, r3, r4, r5]) - hH (keyL [25, 46, r2, r3, r4, r5]) +
      hV (keyT [25, 46, r2, r3, r4, r5]) - hV (keyB [25, 46, r2, r3, r4, r5]) + FzF zq [25, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_46 = true := by decide +kernel
  simp only [chkB25_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 47, r2, r3, r4, r5]) - hH (keyL [25, 47, r2, r3, r4, r5]) +
      hV (keyT [25, 47, r2, r3, r4, r5]) - hV (keyB [25, 47, r2, r3, r4, r5]) + FzF zq [25, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_47 :
    ∀ r2, r2 < 64 → allowed (code3 25 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 47, r2, r3, r4, r5]) - hH (keyL [25, 47, r2, r3, r4, r5]) +
      hV (keyT [25, 47, r2, r3, r4, r5]) - hV (keyB [25, 47, r2, r3, r4, r5]) + FzF zq [25, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_47 = true := by decide +kernel
  simp only [chkB25_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 48, r2, r3, r4, r5]) - hH (keyL [25, 48, r2, r3, r4, r5]) +
      hV (keyT [25, 48, r2, r3, r4, r5]) - hV (keyB [25, 48, r2, r3, r4, r5]) + FzF zq [25, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_48 :
    ∀ r2, r2 < 64 → allowed (code3 25 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 48, r2, r3, r4, r5]) - hH (keyL [25, 48, r2, r3, r4, r5]) +
      hV (keyT [25, 48, r2, r3, r4, r5]) - hV (keyB [25, 48, r2, r3, r4, r5]) + FzF zq [25, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_48 = true := by decide +kernel
  simp only [chkB25_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 49, r2, r3, r4, r5]) - hH (keyL [25, 49, r2, r3, r4, r5]) +
      hV (keyT [25, 49, r2, r3, r4, r5]) - hV (keyB [25, 49, r2, r3, r4, r5]) + FzF zq [25, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_49 :
    ∀ r2, r2 < 64 → allowed (code3 25 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 49, r2, r3, r4, r5]) - hH (keyL [25, 49, r2, r3, r4, r5]) +
      hV (keyT [25, 49, r2, r3, r4, r5]) - hV (keyB [25, 49, r2, r3, r4, r5]) + FzF zq [25, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_49 = true := by decide +kernel
  simp only [chkB25_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 50, r2, r3, r4, r5]) - hH (keyL [25, 50, r2, r3, r4, r5]) +
      hV (keyT [25, 50, r2, r3, r4, r5]) - hV (keyB [25, 50, r2, r3, r4, r5]) + FzF zq [25, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_50 :
    ∀ r2, r2 < 64 → allowed (code3 25 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 50, r2, r3, r4, r5]) - hH (keyL [25, 50, r2, r3, r4, r5]) +
      hV (keyT [25, 50, r2, r3, r4, r5]) - hV (keyB [25, 50, r2, r3, r4, r5]) + FzF zq [25, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_50 = true := by decide +kernel
  simp only [chkB25_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 51, r2, r3, r4, r5]) - hH (keyL [25, 51, r2, r3, r4, r5]) +
      hV (keyT [25, 51, r2, r3, r4, r5]) - hV (keyB [25, 51, r2, r3, r4, r5]) + FzF zq [25, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_51 :
    ∀ r2, r2 < 64 → allowed (code3 25 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 51, r2, r3, r4, r5]) - hH (keyL [25, 51, r2, r3, r4, r5]) +
      hV (keyT [25, 51, r2, r3, r4, r5]) - hV (keyB [25, 51, r2, r3, r4, r5]) + FzF zq [25, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_51 = true := by decide +kernel
  simp only [chkB25_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 52, r2, r3, r4, r5]) - hH (keyL [25, 52, r2, r3, r4, r5]) +
      hV (keyT [25, 52, r2, r3, r4, r5]) - hV (keyB [25, 52, r2, r3, r4, r5]) + FzF zq [25, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_52 :
    ∀ r2, r2 < 64 → allowed (code3 25 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 52, r2, r3, r4, r5]) - hH (keyL [25, 52, r2, r3, r4, r5]) +
      hV (keyT [25, 52, r2, r3, r4, r5]) - hV (keyB [25, 52, r2, r3, r4, r5]) + FzF zq [25, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_52 = true := by decide +kernel
  simp only [chkB25_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 53, r2, r3, r4, r5]) - hH (keyL [25, 53, r2, r3, r4, r5]) +
      hV (keyT [25, 53, r2, r3, r4, r5]) - hV (keyB [25, 53, r2, r3, r4, r5]) + FzF zq [25, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_53 :
    ∀ r2, r2 < 64 → allowed (code3 25 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 53, r2, r3, r4, r5]) - hH (keyL [25, 53, r2, r3, r4, r5]) +
      hV (keyT [25, 53, r2, r3, r4, r5]) - hV (keyB [25, 53, r2, r3, r4, r5]) + FzF zq [25, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_53 = true := by decide +kernel
  simp only [chkB25_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 54, r2, r3, r4, r5]) - hH (keyL [25, 54, r2, r3, r4, r5]) +
      hV (keyT [25, 54, r2, r3, r4, r5]) - hV (keyB [25, 54, r2, r3, r4, r5]) + FzF zq [25, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_54 :
    ∀ r2, r2 < 64 → allowed (code3 25 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 54, r2, r3, r4, r5]) - hH (keyL [25, 54, r2, r3, r4, r5]) +
      hV (keyT [25, 54, r2, r3, r4, r5]) - hV (keyB [25, 54, r2, r3, r4, r5]) + FzF zq [25, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_54 = true := by decide +kernel
  simp only [chkB25_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 55, r2, r3, r4, r5]) - hH (keyL [25, 55, r2, r3, r4, r5]) +
      hV (keyT [25, 55, r2, r3, r4, r5]) - hV (keyB [25, 55, r2, r3, r4, r5]) + FzF zq [25, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_55 :
    ∀ r2, r2 < 64 → allowed (code3 25 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 55, r2, r3, r4, r5]) - hH (keyL [25, 55, r2, r3, r4, r5]) +
      hV (keyT [25, 55, r2, r3, r4, r5]) - hV (keyB [25, 55, r2, r3, r4, r5]) + FzF zq [25, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_55 = true := by decide +kernel
  simp only [chkB25_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 56, r2, r3, r4, r5]) - hH (keyL [25, 56, r2, r3, r4, r5]) +
      hV (keyT [25, 56, r2, r3, r4, r5]) - hV (keyB [25, 56, r2, r3, r4, r5]) + FzF zq [25, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_56 :
    ∀ r2, r2 < 64 → allowed (code3 25 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 56, r2, r3, r4, r5]) - hH (keyL [25, 56, r2, r3, r4, r5]) +
      hV (keyT [25, 56, r2, r3, r4, r5]) - hV (keyB [25, 56, r2, r3, r4, r5]) + FzF zq [25, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_56 = true := by decide +kernel
  simp only [chkB25_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 57, r2, r3, r4, r5]) - hH (keyL [25, 57, r2, r3, r4, r5]) +
      hV (keyT [25, 57, r2, r3, r4, r5]) - hV (keyB [25, 57, r2, r3, r4, r5]) + FzF zq [25, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_57 :
    ∀ r2, r2 < 64 → allowed (code3 25 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 57, r2, r3, r4, r5]) - hH (keyL [25, 57, r2, r3, r4, r5]) +
      hV (keyT [25, 57, r2, r3, r4, r5]) - hV (keyB [25, 57, r2, r3, r4, r5]) + FzF zq [25, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_57 = true := by decide +kernel
  simp only [chkB25_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 58, r2, r3, r4, r5]) - hH (keyL [25, 58, r2, r3, r4, r5]) +
      hV (keyT [25, 58, r2, r3, r4, r5]) - hV (keyB [25, 58, r2, r3, r4, r5]) + FzF zq [25, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_58 :
    ∀ r2, r2 < 64 → allowed (code3 25 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 58, r2, r3, r4, r5]) - hH (keyL [25, 58, r2, r3, r4, r5]) +
      hV (keyT [25, 58, r2, r3, r4, r5]) - hV (keyB [25, 58, r2, r3, r4, r5]) + FzF zq [25, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_58 = true := by decide +kernel
  simp only [chkB25_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 59, r2, r3, r4, r5]) - hH (keyL [25, 59, r2, r3, r4, r5]) +
      hV (keyT [25, 59, r2, r3, r4, r5]) - hV (keyB [25, 59, r2, r3, r4, r5]) + FzF zq [25, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_59 :
    ∀ r2, r2 < 64 → allowed (code3 25 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 59, r2, r3, r4, r5]) - hH (keyL [25, 59, r2, r3, r4, r5]) +
      hV (keyT [25, 59, r2, r3, r4, r5]) - hV (keyB [25, 59, r2, r3, r4, r5]) + FzF zq [25, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_59 = true := by decide +kernel
  simp only [chkB25_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 60, r2, r3, r4, r5]) - hH (keyL [25, 60, r2, r3, r4, r5]) +
      hV (keyT [25, 60, r2, r3, r4, r5]) - hV (keyB [25, 60, r2, r3, r4, r5]) + FzF zq [25, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_60 :
    ∀ r2, r2 < 64 → allowed (code3 25 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 60, r2, r3, r4, r5]) - hH (keyL [25, 60, r2, r3, r4, r5]) +
      hV (keyT [25, 60, r2, r3, r4, r5]) - hV (keyB [25, 60, r2, r3, r4, r5]) + FzF zq [25, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_60 = true := by decide +kernel
  simp only [chkB25_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 61, r2, r3, r4, r5]) - hH (keyL [25, 61, r2, r3, r4, r5]) +
      hV (keyT [25, 61, r2, r3, r4, r5]) - hV (keyB [25, 61, r2, r3, r4, r5]) + FzF zq [25, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_61 :
    ∀ r2, r2 < 64 → allowed (code3 25 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 61, r2, r3, r4, r5]) - hH (keyL [25, 61, r2, r3, r4, r5]) +
      hV (keyT [25, 61, r2, r3, r4, r5]) - hV (keyB [25, 61, r2, r3, r4, r5]) + FzF zq [25, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_61 = true := by decide +kernel
  simp only [chkB25_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 62, r2, r3, r4, r5]) - hH (keyL [25, 62, r2, r3, r4, r5]) +
      hV (keyT [25, 62, r2, r3, r4, r5]) - hV (keyB [25, 62, r2, r3, r4, r5]) + FzF zq [25, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_62 :
    ∀ r2, r2 < 64 → allowed (code3 25 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 62, r2, r3, r4, r5]) - hH (keyL [25, 62, r2, r3, r4, r5]) +
      hV (keyT [25, 62, r2, r3, r4, r5]) - hV (keyB [25, 62, r2, r3, r4, r5]) + FzF zq [25, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_62 = true := by decide +kernel
  simp only [chkB25_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB25_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 25 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [25, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 63, r2, r3, r4, r5]) - hH (keyL [25, 63, r2, r3, r4, r5]) +
      hV (keyT [25, 63, r2, r3, r4, r5]) - hV (keyB [25, 63, r2, r3, r4, r5]) + FzF zq [25, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk25_63 :
    ∀ r2, r2 < 64 → allowed (code3 25 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, 63, r2, r3, r4, r5]) - hH (keyL [25, 63, r2, r3, r4, r5]) +
      hV (keyT [25, 63, r2, r3, r4, r5]) - hV (keyB [25, 63, r2, r3, r4, r5]) + FzF zq [25, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB25_63 = true := by decide +kernel
  simp only [chkB25_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 25 satisfies the certificate inequality. -/
theorem chk25 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 25 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [25, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [25, r1, r2, r3, r4, r5]) - hH (keyL [25, r1, r2, r3, r4, r5]) +
      hV (keyT [25, r1, r2, r3, r4, r5]) - hV (keyB [25, r1, r2, r3, r4, r5]) + FzF zq [25, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk25_0
  · exact chk25_1
  · exact chk25_2
  · exact chk25_3
  · exact chk25_4
  · exact chk25_5
  · exact chk25_6
  · exact chk25_7
  · exact chk25_8
  · exact chk25_9
  · exact chk25_10
  · exact chk25_11
  · exact chk25_12
  · exact chk25_13
  · exact chk25_14
  · exact chk25_15
  · exact chk25_16
  · exact chk25_17
  · exact chk25_18
  · exact chk25_19
  · exact chk25_20
  · exact chk25_21
  · exact chk25_22
  · exact chk25_23
  · exact chk25_24
  · exact chk25_25
  · exact chk25_26
  · exact chk25_27
  · exact chk25_28
  · exact chk25_29
  · exact chk25_30
  · exact chk25_31
  · exact chk25_32
  · exact chk25_33
  · exact chk25_34
  · exact chk25_35
  · exact chk25_36
  · exact chk25_37
  · exact chk25_38
  · exact chk25_39
  · exact chk25_40
  · exact chk25_41
  · exact chk25_42
  · exact chk25_43
  · exact chk25_44
  · exact chk25_45
  · exact chk25_46
  · exact chk25_47
  · exact chk25_48
  · exact chk25_49
  · exact chk25_50
  · exact chk25_51
  · exact chk25_52
  · exact chk25_53
  · exact chk25_54
  · exact chk25_55
  · exact chk25_56
  · exact chk25_57
  · exact chk25_58
  · exact chk25_59
  · exact chk25_60
  · exact chk25_61
  · exact chk25_62
  · exact chk25_63

end ThinCoupled.Proto6
