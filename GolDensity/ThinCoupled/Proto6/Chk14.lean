import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB14_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 0, r2, r3, r4, r5]) - hH (keyL [14, 0, r2, r3, r4, r5]) +
      hV (keyT [14, 0, r2, r3, r4, r5]) - hV (keyB [14, 0, r2, r3, r4, r5]) + FzF zq [14, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_0 :
    ∀ r2, r2 < 64 → allowed (code3 14 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 0, r2, r3, r4, r5]) - hH (keyL [14, 0, r2, r3, r4, r5]) +
      hV (keyT [14, 0, r2, r3, r4, r5]) - hV (keyB [14, 0, r2, r3, r4, r5]) + FzF zq [14, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_0 = true := by decide +kernel
  simp only [chkB14_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 1, r2, r3, r4, r5]) - hH (keyL [14, 1, r2, r3, r4, r5]) +
      hV (keyT [14, 1, r2, r3, r4, r5]) - hV (keyB [14, 1, r2, r3, r4, r5]) + FzF zq [14, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_1 :
    ∀ r2, r2 < 64 → allowed (code3 14 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 1, r2, r3, r4, r5]) - hH (keyL [14, 1, r2, r3, r4, r5]) +
      hV (keyT [14, 1, r2, r3, r4, r5]) - hV (keyB [14, 1, r2, r3, r4, r5]) + FzF zq [14, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_1 = true := by decide +kernel
  simp only [chkB14_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 2, r2, r3, r4, r5]) - hH (keyL [14, 2, r2, r3, r4, r5]) +
      hV (keyT [14, 2, r2, r3, r4, r5]) - hV (keyB [14, 2, r2, r3, r4, r5]) + FzF zq [14, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_2 :
    ∀ r2, r2 < 64 → allowed (code3 14 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 2, r2, r3, r4, r5]) - hH (keyL [14, 2, r2, r3, r4, r5]) +
      hV (keyT [14, 2, r2, r3, r4, r5]) - hV (keyB [14, 2, r2, r3, r4, r5]) + FzF zq [14, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_2 = true := by decide +kernel
  simp only [chkB14_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 3, r2, r3, r4, r5]) - hH (keyL [14, 3, r2, r3, r4, r5]) +
      hV (keyT [14, 3, r2, r3, r4, r5]) - hV (keyB [14, 3, r2, r3, r4, r5]) + FzF zq [14, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_3 :
    ∀ r2, r2 < 64 → allowed (code3 14 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 3, r2, r3, r4, r5]) - hH (keyL [14, 3, r2, r3, r4, r5]) +
      hV (keyT [14, 3, r2, r3, r4, r5]) - hV (keyB [14, 3, r2, r3, r4, r5]) + FzF zq [14, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_3 = true := by decide +kernel
  simp only [chkB14_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 4, r2, r3, r4, r5]) - hH (keyL [14, 4, r2, r3, r4, r5]) +
      hV (keyT [14, 4, r2, r3, r4, r5]) - hV (keyB [14, 4, r2, r3, r4, r5]) + FzF zq [14, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_4 :
    ∀ r2, r2 < 64 → allowed (code3 14 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 4, r2, r3, r4, r5]) - hH (keyL [14, 4, r2, r3, r4, r5]) +
      hV (keyT [14, 4, r2, r3, r4, r5]) - hV (keyB [14, 4, r2, r3, r4, r5]) + FzF zq [14, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_4 = true := by decide +kernel
  simp only [chkB14_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 5, r2, r3, r4, r5]) - hH (keyL [14, 5, r2, r3, r4, r5]) +
      hV (keyT [14, 5, r2, r3, r4, r5]) - hV (keyB [14, 5, r2, r3, r4, r5]) + FzF zq [14, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_5 :
    ∀ r2, r2 < 64 → allowed (code3 14 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 5, r2, r3, r4, r5]) - hH (keyL [14, 5, r2, r3, r4, r5]) +
      hV (keyT [14, 5, r2, r3, r4, r5]) - hV (keyB [14, 5, r2, r3, r4, r5]) + FzF zq [14, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_5 = true := by decide +kernel
  simp only [chkB14_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 6, r2, r3, r4, r5]) - hH (keyL [14, 6, r2, r3, r4, r5]) +
      hV (keyT [14, 6, r2, r3, r4, r5]) - hV (keyB [14, 6, r2, r3, r4, r5]) + FzF zq [14, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_6 :
    ∀ r2, r2 < 64 → allowed (code3 14 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 6, r2, r3, r4, r5]) - hH (keyL [14, 6, r2, r3, r4, r5]) +
      hV (keyT [14, 6, r2, r3, r4, r5]) - hV (keyB [14, 6, r2, r3, r4, r5]) + FzF zq [14, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_6 = true := by decide +kernel
  simp only [chkB14_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 7, r2, r3, r4, r5]) - hH (keyL [14, 7, r2, r3, r4, r5]) +
      hV (keyT [14, 7, r2, r3, r4, r5]) - hV (keyB [14, 7, r2, r3, r4, r5]) + FzF zq [14, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_7 :
    ∀ r2, r2 < 64 → allowed (code3 14 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 7, r2, r3, r4, r5]) - hH (keyL [14, 7, r2, r3, r4, r5]) +
      hV (keyT [14, 7, r2, r3, r4, r5]) - hV (keyB [14, 7, r2, r3, r4, r5]) + FzF zq [14, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_7 = true := by decide +kernel
  simp only [chkB14_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 8, r2, r3, r4, r5]) - hH (keyL [14, 8, r2, r3, r4, r5]) +
      hV (keyT [14, 8, r2, r3, r4, r5]) - hV (keyB [14, 8, r2, r3, r4, r5]) + FzF zq [14, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_8 :
    ∀ r2, r2 < 64 → allowed (code3 14 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 8, r2, r3, r4, r5]) - hH (keyL [14, 8, r2, r3, r4, r5]) +
      hV (keyT [14, 8, r2, r3, r4, r5]) - hV (keyB [14, 8, r2, r3, r4, r5]) + FzF zq [14, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_8 = true := by decide +kernel
  simp only [chkB14_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 9, r2, r3, r4, r5]) - hH (keyL [14, 9, r2, r3, r4, r5]) +
      hV (keyT [14, 9, r2, r3, r4, r5]) - hV (keyB [14, 9, r2, r3, r4, r5]) + FzF zq [14, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_9 :
    ∀ r2, r2 < 64 → allowed (code3 14 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 9, r2, r3, r4, r5]) - hH (keyL [14, 9, r2, r3, r4, r5]) +
      hV (keyT [14, 9, r2, r3, r4, r5]) - hV (keyB [14, 9, r2, r3, r4, r5]) + FzF zq [14, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_9 = true := by decide +kernel
  simp only [chkB14_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 10, r2, r3, r4, r5]) - hH (keyL [14, 10, r2, r3, r4, r5]) +
      hV (keyT [14, 10, r2, r3, r4, r5]) - hV (keyB [14, 10, r2, r3, r4, r5]) + FzF zq [14, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_10 :
    ∀ r2, r2 < 64 → allowed (code3 14 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 10, r2, r3, r4, r5]) - hH (keyL [14, 10, r2, r3, r4, r5]) +
      hV (keyT [14, 10, r2, r3, r4, r5]) - hV (keyB [14, 10, r2, r3, r4, r5]) + FzF zq [14, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_10 = true := by decide +kernel
  simp only [chkB14_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 11, r2, r3, r4, r5]) - hH (keyL [14, 11, r2, r3, r4, r5]) +
      hV (keyT [14, 11, r2, r3, r4, r5]) - hV (keyB [14, 11, r2, r3, r4, r5]) + FzF zq [14, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_11 :
    ∀ r2, r2 < 64 → allowed (code3 14 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 11, r2, r3, r4, r5]) - hH (keyL [14, 11, r2, r3, r4, r5]) +
      hV (keyT [14, 11, r2, r3, r4, r5]) - hV (keyB [14, 11, r2, r3, r4, r5]) + FzF zq [14, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_11 = true := by decide +kernel
  simp only [chkB14_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 12, r2, r3, r4, r5]) - hH (keyL [14, 12, r2, r3, r4, r5]) +
      hV (keyT [14, 12, r2, r3, r4, r5]) - hV (keyB [14, 12, r2, r3, r4, r5]) + FzF zq [14, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_12 :
    ∀ r2, r2 < 64 → allowed (code3 14 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 12, r2, r3, r4, r5]) - hH (keyL [14, 12, r2, r3, r4, r5]) +
      hV (keyT [14, 12, r2, r3, r4, r5]) - hV (keyB [14, 12, r2, r3, r4, r5]) + FzF zq [14, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_12 = true := by decide +kernel
  simp only [chkB14_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 13, r2, r3, r4, r5]) - hH (keyL [14, 13, r2, r3, r4, r5]) +
      hV (keyT [14, 13, r2, r3, r4, r5]) - hV (keyB [14, 13, r2, r3, r4, r5]) + FzF zq [14, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_13 :
    ∀ r2, r2 < 64 → allowed (code3 14 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 13, r2, r3, r4, r5]) - hH (keyL [14, 13, r2, r3, r4, r5]) +
      hV (keyT [14, 13, r2, r3, r4, r5]) - hV (keyB [14, 13, r2, r3, r4, r5]) + FzF zq [14, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_13 = true := by decide +kernel
  simp only [chkB14_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 14, r2, r3, r4, r5]) - hH (keyL [14, 14, r2, r3, r4, r5]) +
      hV (keyT [14, 14, r2, r3, r4, r5]) - hV (keyB [14, 14, r2, r3, r4, r5]) + FzF zq [14, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_14 :
    ∀ r2, r2 < 64 → allowed (code3 14 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 14, r2, r3, r4, r5]) - hH (keyL [14, 14, r2, r3, r4, r5]) +
      hV (keyT [14, 14, r2, r3, r4, r5]) - hV (keyB [14, 14, r2, r3, r4, r5]) + FzF zq [14, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_14 = true := by decide +kernel
  simp only [chkB14_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 15, r2, r3, r4, r5]) - hH (keyL [14, 15, r2, r3, r4, r5]) +
      hV (keyT [14, 15, r2, r3, r4, r5]) - hV (keyB [14, 15, r2, r3, r4, r5]) + FzF zq [14, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_15 :
    ∀ r2, r2 < 64 → allowed (code3 14 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 15, r2, r3, r4, r5]) - hH (keyL [14, 15, r2, r3, r4, r5]) +
      hV (keyT [14, 15, r2, r3, r4, r5]) - hV (keyB [14, 15, r2, r3, r4, r5]) + FzF zq [14, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_15 = true := by decide +kernel
  simp only [chkB14_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 16, r2, r3, r4, r5]) - hH (keyL [14, 16, r2, r3, r4, r5]) +
      hV (keyT [14, 16, r2, r3, r4, r5]) - hV (keyB [14, 16, r2, r3, r4, r5]) + FzF zq [14, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_16 :
    ∀ r2, r2 < 64 → allowed (code3 14 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 16, r2, r3, r4, r5]) - hH (keyL [14, 16, r2, r3, r4, r5]) +
      hV (keyT [14, 16, r2, r3, r4, r5]) - hV (keyB [14, 16, r2, r3, r4, r5]) + FzF zq [14, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_16 = true := by decide +kernel
  simp only [chkB14_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 17, r2, r3, r4, r5]) - hH (keyL [14, 17, r2, r3, r4, r5]) +
      hV (keyT [14, 17, r2, r3, r4, r5]) - hV (keyB [14, 17, r2, r3, r4, r5]) + FzF zq [14, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_17 :
    ∀ r2, r2 < 64 → allowed (code3 14 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 17, r2, r3, r4, r5]) - hH (keyL [14, 17, r2, r3, r4, r5]) +
      hV (keyT [14, 17, r2, r3, r4, r5]) - hV (keyB [14, 17, r2, r3, r4, r5]) + FzF zq [14, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_17 = true := by decide +kernel
  simp only [chkB14_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 18, r2, r3, r4, r5]) - hH (keyL [14, 18, r2, r3, r4, r5]) +
      hV (keyT [14, 18, r2, r3, r4, r5]) - hV (keyB [14, 18, r2, r3, r4, r5]) + FzF zq [14, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_18 :
    ∀ r2, r2 < 64 → allowed (code3 14 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 18, r2, r3, r4, r5]) - hH (keyL [14, 18, r2, r3, r4, r5]) +
      hV (keyT [14, 18, r2, r3, r4, r5]) - hV (keyB [14, 18, r2, r3, r4, r5]) + FzF zq [14, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_18 = true := by decide +kernel
  simp only [chkB14_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 19, r2, r3, r4, r5]) - hH (keyL [14, 19, r2, r3, r4, r5]) +
      hV (keyT [14, 19, r2, r3, r4, r5]) - hV (keyB [14, 19, r2, r3, r4, r5]) + FzF zq [14, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_19 :
    ∀ r2, r2 < 64 → allowed (code3 14 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 19, r2, r3, r4, r5]) - hH (keyL [14, 19, r2, r3, r4, r5]) +
      hV (keyT [14, 19, r2, r3, r4, r5]) - hV (keyB [14, 19, r2, r3, r4, r5]) + FzF zq [14, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_19 = true := by decide +kernel
  simp only [chkB14_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 20, r2, r3, r4, r5]) - hH (keyL [14, 20, r2, r3, r4, r5]) +
      hV (keyT [14, 20, r2, r3, r4, r5]) - hV (keyB [14, 20, r2, r3, r4, r5]) + FzF zq [14, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_20 :
    ∀ r2, r2 < 64 → allowed (code3 14 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 20, r2, r3, r4, r5]) - hH (keyL [14, 20, r2, r3, r4, r5]) +
      hV (keyT [14, 20, r2, r3, r4, r5]) - hV (keyB [14, 20, r2, r3, r4, r5]) + FzF zq [14, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_20 = true := by decide +kernel
  simp only [chkB14_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 21, r2, r3, r4, r5]) - hH (keyL [14, 21, r2, r3, r4, r5]) +
      hV (keyT [14, 21, r2, r3, r4, r5]) - hV (keyB [14, 21, r2, r3, r4, r5]) + FzF zq [14, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_21 :
    ∀ r2, r2 < 64 → allowed (code3 14 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 21, r2, r3, r4, r5]) - hH (keyL [14, 21, r2, r3, r4, r5]) +
      hV (keyT [14, 21, r2, r3, r4, r5]) - hV (keyB [14, 21, r2, r3, r4, r5]) + FzF zq [14, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_21 = true := by decide +kernel
  simp only [chkB14_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 22, r2, r3, r4, r5]) - hH (keyL [14, 22, r2, r3, r4, r5]) +
      hV (keyT [14, 22, r2, r3, r4, r5]) - hV (keyB [14, 22, r2, r3, r4, r5]) + FzF zq [14, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_22 :
    ∀ r2, r2 < 64 → allowed (code3 14 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 22, r2, r3, r4, r5]) - hH (keyL [14, 22, r2, r3, r4, r5]) +
      hV (keyT [14, 22, r2, r3, r4, r5]) - hV (keyB [14, 22, r2, r3, r4, r5]) + FzF zq [14, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_22 = true := by decide +kernel
  simp only [chkB14_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 23, r2, r3, r4, r5]) - hH (keyL [14, 23, r2, r3, r4, r5]) +
      hV (keyT [14, 23, r2, r3, r4, r5]) - hV (keyB [14, 23, r2, r3, r4, r5]) + FzF zq [14, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_23 :
    ∀ r2, r2 < 64 → allowed (code3 14 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 23, r2, r3, r4, r5]) - hH (keyL [14, 23, r2, r3, r4, r5]) +
      hV (keyT [14, 23, r2, r3, r4, r5]) - hV (keyB [14, 23, r2, r3, r4, r5]) + FzF zq [14, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_23 = true := by decide +kernel
  simp only [chkB14_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 24, r2, r3, r4, r5]) - hH (keyL [14, 24, r2, r3, r4, r5]) +
      hV (keyT [14, 24, r2, r3, r4, r5]) - hV (keyB [14, 24, r2, r3, r4, r5]) + FzF zq [14, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_24 :
    ∀ r2, r2 < 64 → allowed (code3 14 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 24, r2, r3, r4, r5]) - hH (keyL [14, 24, r2, r3, r4, r5]) +
      hV (keyT [14, 24, r2, r3, r4, r5]) - hV (keyB [14, 24, r2, r3, r4, r5]) + FzF zq [14, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_24 = true := by decide +kernel
  simp only [chkB14_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 25, r2, r3, r4, r5]) - hH (keyL [14, 25, r2, r3, r4, r5]) +
      hV (keyT [14, 25, r2, r3, r4, r5]) - hV (keyB [14, 25, r2, r3, r4, r5]) + FzF zq [14, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_25 :
    ∀ r2, r2 < 64 → allowed (code3 14 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 25, r2, r3, r4, r5]) - hH (keyL [14, 25, r2, r3, r4, r5]) +
      hV (keyT [14, 25, r2, r3, r4, r5]) - hV (keyB [14, 25, r2, r3, r4, r5]) + FzF zq [14, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_25 = true := by decide +kernel
  simp only [chkB14_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 26, r2, r3, r4, r5]) - hH (keyL [14, 26, r2, r3, r4, r5]) +
      hV (keyT [14, 26, r2, r3, r4, r5]) - hV (keyB [14, 26, r2, r3, r4, r5]) + FzF zq [14, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_26 :
    ∀ r2, r2 < 64 → allowed (code3 14 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 26, r2, r3, r4, r5]) - hH (keyL [14, 26, r2, r3, r4, r5]) +
      hV (keyT [14, 26, r2, r3, r4, r5]) - hV (keyB [14, 26, r2, r3, r4, r5]) + FzF zq [14, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_26 = true := by decide +kernel
  simp only [chkB14_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 27, r2, r3, r4, r5]) - hH (keyL [14, 27, r2, r3, r4, r5]) +
      hV (keyT [14, 27, r2, r3, r4, r5]) - hV (keyB [14, 27, r2, r3, r4, r5]) + FzF zq [14, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_27 :
    ∀ r2, r2 < 64 → allowed (code3 14 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 27, r2, r3, r4, r5]) - hH (keyL [14, 27, r2, r3, r4, r5]) +
      hV (keyT [14, 27, r2, r3, r4, r5]) - hV (keyB [14, 27, r2, r3, r4, r5]) + FzF zq [14, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_27 = true := by decide +kernel
  simp only [chkB14_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 28, r2, r3, r4, r5]) - hH (keyL [14, 28, r2, r3, r4, r5]) +
      hV (keyT [14, 28, r2, r3, r4, r5]) - hV (keyB [14, 28, r2, r3, r4, r5]) + FzF zq [14, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_28 :
    ∀ r2, r2 < 64 → allowed (code3 14 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 28, r2, r3, r4, r5]) - hH (keyL [14, 28, r2, r3, r4, r5]) +
      hV (keyT [14, 28, r2, r3, r4, r5]) - hV (keyB [14, 28, r2, r3, r4, r5]) + FzF zq [14, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_28 = true := by decide +kernel
  simp only [chkB14_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 29, r2, r3, r4, r5]) - hH (keyL [14, 29, r2, r3, r4, r5]) +
      hV (keyT [14, 29, r2, r3, r4, r5]) - hV (keyB [14, 29, r2, r3, r4, r5]) + FzF zq [14, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_29 :
    ∀ r2, r2 < 64 → allowed (code3 14 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 29, r2, r3, r4, r5]) - hH (keyL [14, 29, r2, r3, r4, r5]) +
      hV (keyT [14, 29, r2, r3, r4, r5]) - hV (keyB [14, 29, r2, r3, r4, r5]) + FzF zq [14, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_29 = true := by decide +kernel
  simp only [chkB14_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 30, r2, r3, r4, r5]) - hH (keyL [14, 30, r2, r3, r4, r5]) +
      hV (keyT [14, 30, r2, r3, r4, r5]) - hV (keyB [14, 30, r2, r3, r4, r5]) + FzF zq [14, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_30 :
    ∀ r2, r2 < 64 → allowed (code3 14 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 30, r2, r3, r4, r5]) - hH (keyL [14, 30, r2, r3, r4, r5]) +
      hV (keyT [14, 30, r2, r3, r4, r5]) - hV (keyB [14, 30, r2, r3, r4, r5]) + FzF zq [14, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_30 = true := by decide +kernel
  simp only [chkB14_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 31, r2, r3, r4, r5]) - hH (keyL [14, 31, r2, r3, r4, r5]) +
      hV (keyT [14, 31, r2, r3, r4, r5]) - hV (keyB [14, 31, r2, r3, r4, r5]) + FzF zq [14, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_31 :
    ∀ r2, r2 < 64 → allowed (code3 14 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 31, r2, r3, r4, r5]) - hH (keyL [14, 31, r2, r3, r4, r5]) +
      hV (keyT [14, 31, r2, r3, r4, r5]) - hV (keyB [14, 31, r2, r3, r4, r5]) + FzF zq [14, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_31 = true := by decide +kernel
  simp only [chkB14_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 32, r2, r3, r4, r5]) - hH (keyL [14, 32, r2, r3, r4, r5]) +
      hV (keyT [14, 32, r2, r3, r4, r5]) - hV (keyB [14, 32, r2, r3, r4, r5]) + FzF zq [14, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_32 :
    ∀ r2, r2 < 64 → allowed (code3 14 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 32, r2, r3, r4, r5]) - hH (keyL [14, 32, r2, r3, r4, r5]) +
      hV (keyT [14, 32, r2, r3, r4, r5]) - hV (keyB [14, 32, r2, r3, r4, r5]) + FzF zq [14, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_32 = true := by decide +kernel
  simp only [chkB14_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 33, r2, r3, r4, r5]) - hH (keyL [14, 33, r2, r3, r4, r5]) +
      hV (keyT [14, 33, r2, r3, r4, r5]) - hV (keyB [14, 33, r2, r3, r4, r5]) + FzF zq [14, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_33 :
    ∀ r2, r2 < 64 → allowed (code3 14 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 33, r2, r3, r4, r5]) - hH (keyL [14, 33, r2, r3, r4, r5]) +
      hV (keyT [14, 33, r2, r3, r4, r5]) - hV (keyB [14, 33, r2, r3, r4, r5]) + FzF zq [14, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_33 = true := by decide +kernel
  simp only [chkB14_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 34, r2, r3, r4, r5]) - hH (keyL [14, 34, r2, r3, r4, r5]) +
      hV (keyT [14, 34, r2, r3, r4, r5]) - hV (keyB [14, 34, r2, r3, r4, r5]) + FzF zq [14, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_34 :
    ∀ r2, r2 < 64 → allowed (code3 14 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 34, r2, r3, r4, r5]) - hH (keyL [14, 34, r2, r3, r4, r5]) +
      hV (keyT [14, 34, r2, r3, r4, r5]) - hV (keyB [14, 34, r2, r3, r4, r5]) + FzF zq [14, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_34 = true := by decide +kernel
  simp only [chkB14_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 35, r2, r3, r4, r5]) - hH (keyL [14, 35, r2, r3, r4, r5]) +
      hV (keyT [14, 35, r2, r3, r4, r5]) - hV (keyB [14, 35, r2, r3, r4, r5]) + FzF zq [14, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_35 :
    ∀ r2, r2 < 64 → allowed (code3 14 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 35, r2, r3, r4, r5]) - hH (keyL [14, 35, r2, r3, r4, r5]) +
      hV (keyT [14, 35, r2, r3, r4, r5]) - hV (keyB [14, 35, r2, r3, r4, r5]) + FzF zq [14, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_35 = true := by decide +kernel
  simp only [chkB14_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 36, r2, r3, r4, r5]) - hH (keyL [14, 36, r2, r3, r4, r5]) +
      hV (keyT [14, 36, r2, r3, r4, r5]) - hV (keyB [14, 36, r2, r3, r4, r5]) + FzF zq [14, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_36 :
    ∀ r2, r2 < 64 → allowed (code3 14 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 36, r2, r3, r4, r5]) - hH (keyL [14, 36, r2, r3, r4, r5]) +
      hV (keyT [14, 36, r2, r3, r4, r5]) - hV (keyB [14, 36, r2, r3, r4, r5]) + FzF zq [14, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_36 = true := by decide +kernel
  simp only [chkB14_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 37, r2, r3, r4, r5]) - hH (keyL [14, 37, r2, r3, r4, r5]) +
      hV (keyT [14, 37, r2, r3, r4, r5]) - hV (keyB [14, 37, r2, r3, r4, r5]) + FzF zq [14, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_37 :
    ∀ r2, r2 < 64 → allowed (code3 14 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 37, r2, r3, r4, r5]) - hH (keyL [14, 37, r2, r3, r4, r5]) +
      hV (keyT [14, 37, r2, r3, r4, r5]) - hV (keyB [14, 37, r2, r3, r4, r5]) + FzF zq [14, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_37 = true := by decide +kernel
  simp only [chkB14_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 38, r2, r3, r4, r5]) - hH (keyL [14, 38, r2, r3, r4, r5]) +
      hV (keyT [14, 38, r2, r3, r4, r5]) - hV (keyB [14, 38, r2, r3, r4, r5]) + FzF zq [14, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_38 :
    ∀ r2, r2 < 64 → allowed (code3 14 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 38, r2, r3, r4, r5]) - hH (keyL [14, 38, r2, r3, r4, r5]) +
      hV (keyT [14, 38, r2, r3, r4, r5]) - hV (keyB [14, 38, r2, r3, r4, r5]) + FzF zq [14, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_38 = true := by decide +kernel
  simp only [chkB14_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 39, r2, r3, r4, r5]) - hH (keyL [14, 39, r2, r3, r4, r5]) +
      hV (keyT [14, 39, r2, r3, r4, r5]) - hV (keyB [14, 39, r2, r3, r4, r5]) + FzF zq [14, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_39 :
    ∀ r2, r2 < 64 → allowed (code3 14 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 39, r2, r3, r4, r5]) - hH (keyL [14, 39, r2, r3, r4, r5]) +
      hV (keyT [14, 39, r2, r3, r4, r5]) - hV (keyB [14, 39, r2, r3, r4, r5]) + FzF zq [14, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_39 = true := by decide +kernel
  simp only [chkB14_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 40, r2, r3, r4, r5]) - hH (keyL [14, 40, r2, r3, r4, r5]) +
      hV (keyT [14, 40, r2, r3, r4, r5]) - hV (keyB [14, 40, r2, r3, r4, r5]) + FzF zq [14, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_40 :
    ∀ r2, r2 < 64 → allowed (code3 14 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 40, r2, r3, r4, r5]) - hH (keyL [14, 40, r2, r3, r4, r5]) +
      hV (keyT [14, 40, r2, r3, r4, r5]) - hV (keyB [14, 40, r2, r3, r4, r5]) + FzF zq [14, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_40 = true := by decide +kernel
  simp only [chkB14_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 41, r2, r3, r4, r5]) - hH (keyL [14, 41, r2, r3, r4, r5]) +
      hV (keyT [14, 41, r2, r3, r4, r5]) - hV (keyB [14, 41, r2, r3, r4, r5]) + FzF zq [14, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_41 :
    ∀ r2, r2 < 64 → allowed (code3 14 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 41, r2, r3, r4, r5]) - hH (keyL [14, 41, r2, r3, r4, r5]) +
      hV (keyT [14, 41, r2, r3, r4, r5]) - hV (keyB [14, 41, r2, r3, r4, r5]) + FzF zq [14, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_41 = true := by decide +kernel
  simp only [chkB14_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 42, r2, r3, r4, r5]) - hH (keyL [14, 42, r2, r3, r4, r5]) +
      hV (keyT [14, 42, r2, r3, r4, r5]) - hV (keyB [14, 42, r2, r3, r4, r5]) + FzF zq [14, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_42 :
    ∀ r2, r2 < 64 → allowed (code3 14 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 42, r2, r3, r4, r5]) - hH (keyL [14, 42, r2, r3, r4, r5]) +
      hV (keyT [14, 42, r2, r3, r4, r5]) - hV (keyB [14, 42, r2, r3, r4, r5]) + FzF zq [14, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_42 = true := by decide +kernel
  simp only [chkB14_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 43, r2, r3, r4, r5]) - hH (keyL [14, 43, r2, r3, r4, r5]) +
      hV (keyT [14, 43, r2, r3, r4, r5]) - hV (keyB [14, 43, r2, r3, r4, r5]) + FzF zq [14, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_43 :
    ∀ r2, r2 < 64 → allowed (code3 14 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 43, r2, r3, r4, r5]) - hH (keyL [14, 43, r2, r3, r4, r5]) +
      hV (keyT [14, 43, r2, r3, r4, r5]) - hV (keyB [14, 43, r2, r3, r4, r5]) + FzF zq [14, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_43 = true := by decide +kernel
  simp only [chkB14_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 44, r2, r3, r4, r5]) - hH (keyL [14, 44, r2, r3, r4, r5]) +
      hV (keyT [14, 44, r2, r3, r4, r5]) - hV (keyB [14, 44, r2, r3, r4, r5]) + FzF zq [14, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_44 :
    ∀ r2, r2 < 64 → allowed (code3 14 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 44, r2, r3, r4, r5]) - hH (keyL [14, 44, r2, r3, r4, r5]) +
      hV (keyT [14, 44, r2, r3, r4, r5]) - hV (keyB [14, 44, r2, r3, r4, r5]) + FzF zq [14, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_44 = true := by decide +kernel
  simp only [chkB14_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 45, r2, r3, r4, r5]) - hH (keyL [14, 45, r2, r3, r4, r5]) +
      hV (keyT [14, 45, r2, r3, r4, r5]) - hV (keyB [14, 45, r2, r3, r4, r5]) + FzF zq [14, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_45 :
    ∀ r2, r2 < 64 → allowed (code3 14 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 45, r2, r3, r4, r5]) - hH (keyL [14, 45, r2, r3, r4, r5]) +
      hV (keyT [14, 45, r2, r3, r4, r5]) - hV (keyB [14, 45, r2, r3, r4, r5]) + FzF zq [14, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_45 = true := by decide +kernel
  simp only [chkB14_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 46, r2, r3, r4, r5]) - hH (keyL [14, 46, r2, r3, r4, r5]) +
      hV (keyT [14, 46, r2, r3, r4, r5]) - hV (keyB [14, 46, r2, r3, r4, r5]) + FzF zq [14, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_46 :
    ∀ r2, r2 < 64 → allowed (code3 14 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 46, r2, r3, r4, r5]) - hH (keyL [14, 46, r2, r3, r4, r5]) +
      hV (keyT [14, 46, r2, r3, r4, r5]) - hV (keyB [14, 46, r2, r3, r4, r5]) + FzF zq [14, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_46 = true := by decide +kernel
  simp only [chkB14_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 47, r2, r3, r4, r5]) - hH (keyL [14, 47, r2, r3, r4, r5]) +
      hV (keyT [14, 47, r2, r3, r4, r5]) - hV (keyB [14, 47, r2, r3, r4, r5]) + FzF zq [14, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_47 :
    ∀ r2, r2 < 64 → allowed (code3 14 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 47, r2, r3, r4, r5]) - hH (keyL [14, 47, r2, r3, r4, r5]) +
      hV (keyT [14, 47, r2, r3, r4, r5]) - hV (keyB [14, 47, r2, r3, r4, r5]) + FzF zq [14, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_47 = true := by decide +kernel
  simp only [chkB14_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 48, r2, r3, r4, r5]) - hH (keyL [14, 48, r2, r3, r4, r5]) +
      hV (keyT [14, 48, r2, r3, r4, r5]) - hV (keyB [14, 48, r2, r3, r4, r5]) + FzF zq [14, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_48 :
    ∀ r2, r2 < 64 → allowed (code3 14 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 48, r2, r3, r4, r5]) - hH (keyL [14, 48, r2, r3, r4, r5]) +
      hV (keyT [14, 48, r2, r3, r4, r5]) - hV (keyB [14, 48, r2, r3, r4, r5]) + FzF zq [14, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_48 = true := by decide +kernel
  simp only [chkB14_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 49, r2, r3, r4, r5]) - hH (keyL [14, 49, r2, r3, r4, r5]) +
      hV (keyT [14, 49, r2, r3, r4, r5]) - hV (keyB [14, 49, r2, r3, r4, r5]) + FzF zq [14, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_49 :
    ∀ r2, r2 < 64 → allowed (code3 14 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 49, r2, r3, r4, r5]) - hH (keyL [14, 49, r2, r3, r4, r5]) +
      hV (keyT [14, 49, r2, r3, r4, r5]) - hV (keyB [14, 49, r2, r3, r4, r5]) + FzF zq [14, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_49 = true := by decide +kernel
  simp only [chkB14_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 50, r2, r3, r4, r5]) - hH (keyL [14, 50, r2, r3, r4, r5]) +
      hV (keyT [14, 50, r2, r3, r4, r5]) - hV (keyB [14, 50, r2, r3, r4, r5]) + FzF zq [14, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_50 :
    ∀ r2, r2 < 64 → allowed (code3 14 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 50, r2, r3, r4, r5]) - hH (keyL [14, 50, r2, r3, r4, r5]) +
      hV (keyT [14, 50, r2, r3, r4, r5]) - hV (keyB [14, 50, r2, r3, r4, r5]) + FzF zq [14, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_50 = true := by decide +kernel
  simp only [chkB14_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 51, r2, r3, r4, r5]) - hH (keyL [14, 51, r2, r3, r4, r5]) +
      hV (keyT [14, 51, r2, r3, r4, r5]) - hV (keyB [14, 51, r2, r3, r4, r5]) + FzF zq [14, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_51 :
    ∀ r2, r2 < 64 → allowed (code3 14 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 51, r2, r3, r4, r5]) - hH (keyL [14, 51, r2, r3, r4, r5]) +
      hV (keyT [14, 51, r2, r3, r4, r5]) - hV (keyB [14, 51, r2, r3, r4, r5]) + FzF zq [14, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_51 = true := by decide +kernel
  simp only [chkB14_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 52, r2, r3, r4, r5]) - hH (keyL [14, 52, r2, r3, r4, r5]) +
      hV (keyT [14, 52, r2, r3, r4, r5]) - hV (keyB [14, 52, r2, r3, r4, r5]) + FzF zq [14, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_52 :
    ∀ r2, r2 < 64 → allowed (code3 14 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 52, r2, r3, r4, r5]) - hH (keyL [14, 52, r2, r3, r4, r5]) +
      hV (keyT [14, 52, r2, r3, r4, r5]) - hV (keyB [14, 52, r2, r3, r4, r5]) + FzF zq [14, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_52 = true := by decide +kernel
  simp only [chkB14_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 53, r2, r3, r4, r5]) - hH (keyL [14, 53, r2, r3, r4, r5]) +
      hV (keyT [14, 53, r2, r3, r4, r5]) - hV (keyB [14, 53, r2, r3, r4, r5]) + FzF zq [14, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_53 :
    ∀ r2, r2 < 64 → allowed (code3 14 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 53, r2, r3, r4, r5]) - hH (keyL [14, 53, r2, r3, r4, r5]) +
      hV (keyT [14, 53, r2, r3, r4, r5]) - hV (keyB [14, 53, r2, r3, r4, r5]) + FzF zq [14, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_53 = true := by decide +kernel
  simp only [chkB14_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 54, r2, r3, r4, r5]) - hH (keyL [14, 54, r2, r3, r4, r5]) +
      hV (keyT [14, 54, r2, r3, r4, r5]) - hV (keyB [14, 54, r2, r3, r4, r5]) + FzF zq [14, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_54 :
    ∀ r2, r2 < 64 → allowed (code3 14 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 54, r2, r3, r4, r5]) - hH (keyL [14, 54, r2, r3, r4, r5]) +
      hV (keyT [14, 54, r2, r3, r4, r5]) - hV (keyB [14, 54, r2, r3, r4, r5]) + FzF zq [14, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_54 = true := by decide +kernel
  simp only [chkB14_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 55, r2, r3, r4, r5]) - hH (keyL [14, 55, r2, r3, r4, r5]) +
      hV (keyT [14, 55, r2, r3, r4, r5]) - hV (keyB [14, 55, r2, r3, r4, r5]) + FzF zq [14, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_55 :
    ∀ r2, r2 < 64 → allowed (code3 14 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 55, r2, r3, r4, r5]) - hH (keyL [14, 55, r2, r3, r4, r5]) +
      hV (keyT [14, 55, r2, r3, r4, r5]) - hV (keyB [14, 55, r2, r3, r4, r5]) + FzF zq [14, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_55 = true := by decide +kernel
  simp only [chkB14_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 56, r2, r3, r4, r5]) - hH (keyL [14, 56, r2, r3, r4, r5]) +
      hV (keyT [14, 56, r2, r3, r4, r5]) - hV (keyB [14, 56, r2, r3, r4, r5]) + FzF zq [14, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_56 :
    ∀ r2, r2 < 64 → allowed (code3 14 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 56, r2, r3, r4, r5]) - hH (keyL [14, 56, r2, r3, r4, r5]) +
      hV (keyT [14, 56, r2, r3, r4, r5]) - hV (keyB [14, 56, r2, r3, r4, r5]) + FzF zq [14, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_56 = true := by decide +kernel
  simp only [chkB14_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 57, r2, r3, r4, r5]) - hH (keyL [14, 57, r2, r3, r4, r5]) +
      hV (keyT [14, 57, r2, r3, r4, r5]) - hV (keyB [14, 57, r2, r3, r4, r5]) + FzF zq [14, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_57 :
    ∀ r2, r2 < 64 → allowed (code3 14 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 57, r2, r3, r4, r5]) - hH (keyL [14, 57, r2, r3, r4, r5]) +
      hV (keyT [14, 57, r2, r3, r4, r5]) - hV (keyB [14, 57, r2, r3, r4, r5]) + FzF zq [14, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_57 = true := by decide +kernel
  simp only [chkB14_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 58, r2, r3, r4, r5]) - hH (keyL [14, 58, r2, r3, r4, r5]) +
      hV (keyT [14, 58, r2, r3, r4, r5]) - hV (keyB [14, 58, r2, r3, r4, r5]) + FzF zq [14, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_58 :
    ∀ r2, r2 < 64 → allowed (code3 14 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 58, r2, r3, r4, r5]) - hH (keyL [14, 58, r2, r3, r4, r5]) +
      hV (keyT [14, 58, r2, r3, r4, r5]) - hV (keyB [14, 58, r2, r3, r4, r5]) + FzF zq [14, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_58 = true := by decide +kernel
  simp only [chkB14_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 59, r2, r3, r4, r5]) - hH (keyL [14, 59, r2, r3, r4, r5]) +
      hV (keyT [14, 59, r2, r3, r4, r5]) - hV (keyB [14, 59, r2, r3, r4, r5]) + FzF zq [14, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_59 :
    ∀ r2, r2 < 64 → allowed (code3 14 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 59, r2, r3, r4, r5]) - hH (keyL [14, 59, r2, r3, r4, r5]) +
      hV (keyT [14, 59, r2, r3, r4, r5]) - hV (keyB [14, 59, r2, r3, r4, r5]) + FzF zq [14, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_59 = true := by decide +kernel
  simp only [chkB14_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 60, r2, r3, r4, r5]) - hH (keyL [14, 60, r2, r3, r4, r5]) +
      hV (keyT [14, 60, r2, r3, r4, r5]) - hV (keyB [14, 60, r2, r3, r4, r5]) + FzF zq [14, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_60 :
    ∀ r2, r2 < 64 → allowed (code3 14 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 60, r2, r3, r4, r5]) - hH (keyL [14, 60, r2, r3, r4, r5]) +
      hV (keyT [14, 60, r2, r3, r4, r5]) - hV (keyB [14, 60, r2, r3, r4, r5]) + FzF zq [14, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_60 = true := by decide +kernel
  simp only [chkB14_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 61, r2, r3, r4, r5]) - hH (keyL [14, 61, r2, r3, r4, r5]) +
      hV (keyT [14, 61, r2, r3, r4, r5]) - hV (keyB [14, 61, r2, r3, r4, r5]) + FzF zq [14, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_61 :
    ∀ r2, r2 < 64 → allowed (code3 14 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 61, r2, r3, r4, r5]) - hH (keyL [14, 61, r2, r3, r4, r5]) +
      hV (keyT [14, 61, r2, r3, r4, r5]) - hV (keyB [14, 61, r2, r3, r4, r5]) + FzF zq [14, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_61 = true := by decide +kernel
  simp only [chkB14_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 62, r2, r3, r4, r5]) - hH (keyL [14, 62, r2, r3, r4, r5]) +
      hV (keyT [14, 62, r2, r3, r4, r5]) - hV (keyB [14, 62, r2, r3, r4, r5]) + FzF zq [14, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_62 :
    ∀ r2, r2 < 64 → allowed (code3 14 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 62, r2, r3, r4, r5]) - hH (keyL [14, 62, r2, r3, r4, r5]) +
      hV (keyT [14, 62, r2, r3, r4, r5]) - hV (keyB [14, 62, r2, r3, r4, r5]) + FzF zq [14, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_62 = true := by decide +kernel
  simp only [chkB14_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB14_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 14 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [14, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 63, r2, r3, r4, r5]) - hH (keyL [14, 63, r2, r3, r4, r5]) +
      hV (keyT [14, 63, r2, r3, r4, r5]) - hV (keyB [14, 63, r2, r3, r4, r5]) + FzF zq [14, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk14_63 :
    ∀ r2, r2 < 64 → allowed (code3 14 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, 63, r2, r3, r4, r5]) - hH (keyL [14, 63, r2, r3, r4, r5]) +
      hV (keyT [14, 63, r2, r3, r4, r5]) - hV (keyB [14, 63, r2, r3, r4, r5]) + FzF zq [14, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB14_63 = true := by decide +kernel
  simp only [chkB14_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 14 satisfies the certificate inequality. -/
theorem chk14 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 14 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [14, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [14, r1, r2, r3, r4, r5]) - hH (keyL [14, r1, r2, r3, r4, r5]) +
      hV (keyT [14, r1, r2, r3, r4, r5]) - hV (keyB [14, r1, r2, r3, r4, r5]) + FzF zq [14, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk14_0
  · exact chk14_1
  · exact chk14_2
  · exact chk14_3
  · exact chk14_4
  · exact chk14_5
  · exact chk14_6
  · exact chk14_7
  · exact chk14_8
  · exact chk14_9
  · exact chk14_10
  · exact chk14_11
  · exact chk14_12
  · exact chk14_13
  · exact chk14_14
  · exact chk14_15
  · exact chk14_16
  · exact chk14_17
  · exact chk14_18
  · exact chk14_19
  · exact chk14_20
  · exact chk14_21
  · exact chk14_22
  · exact chk14_23
  · exact chk14_24
  · exact chk14_25
  · exact chk14_26
  · exact chk14_27
  · exact chk14_28
  · exact chk14_29
  · exact chk14_30
  · exact chk14_31
  · exact chk14_32
  · exact chk14_33
  · exact chk14_34
  · exact chk14_35
  · exact chk14_36
  · exact chk14_37
  · exact chk14_38
  · exact chk14_39
  · exact chk14_40
  · exact chk14_41
  · exact chk14_42
  · exact chk14_43
  · exact chk14_44
  · exact chk14_45
  · exact chk14_46
  · exact chk14_47
  · exact chk14_48
  · exact chk14_49
  · exact chk14_50
  · exact chk14_51
  · exact chk14_52
  · exact chk14_53
  · exact chk14_54
  · exact chk14_55
  · exact chk14_56
  · exact chk14_57
  · exact chk14_58
  · exact chk14_59
  · exact chk14_60
  · exact chk14_61
  · exact chk14_62
  · exact chk14_63

end ThinCoupled.Proto6
