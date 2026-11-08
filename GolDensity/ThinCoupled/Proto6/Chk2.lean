import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB2_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 0, r2, r3, r4, r5]) - hH (keyL [2, 0, r2, r3, r4, r5]) +
      hV (keyT [2, 0, r2, r3, r4, r5]) - hV (keyB [2, 0, r2, r3, r4, r5]) + FzF zq [2, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_0 :
    ∀ r2, r2 < 64 → allowed (code3 2 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 0, r2, r3, r4, r5]) - hH (keyL [2, 0, r2, r3, r4, r5]) +
      hV (keyT [2, 0, r2, r3, r4, r5]) - hV (keyB [2, 0, r2, r3, r4, r5]) + FzF zq [2, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_0 = true := by decide +kernel
  simp only [chkB2_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 1, r2, r3, r4, r5]) - hH (keyL [2, 1, r2, r3, r4, r5]) +
      hV (keyT [2, 1, r2, r3, r4, r5]) - hV (keyB [2, 1, r2, r3, r4, r5]) + FzF zq [2, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_1 :
    ∀ r2, r2 < 64 → allowed (code3 2 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 1, r2, r3, r4, r5]) - hH (keyL [2, 1, r2, r3, r4, r5]) +
      hV (keyT [2, 1, r2, r3, r4, r5]) - hV (keyB [2, 1, r2, r3, r4, r5]) + FzF zq [2, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_1 = true := by decide +kernel
  simp only [chkB2_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 2, r2, r3, r4, r5]) - hH (keyL [2, 2, r2, r3, r4, r5]) +
      hV (keyT [2, 2, r2, r3, r4, r5]) - hV (keyB [2, 2, r2, r3, r4, r5]) + FzF zq [2, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_2 :
    ∀ r2, r2 < 64 → allowed (code3 2 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 2, r2, r3, r4, r5]) - hH (keyL [2, 2, r2, r3, r4, r5]) +
      hV (keyT [2, 2, r2, r3, r4, r5]) - hV (keyB [2, 2, r2, r3, r4, r5]) + FzF zq [2, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_2 = true := by decide +kernel
  simp only [chkB2_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 3, r2, r3, r4, r5]) - hH (keyL [2, 3, r2, r3, r4, r5]) +
      hV (keyT [2, 3, r2, r3, r4, r5]) - hV (keyB [2, 3, r2, r3, r4, r5]) + FzF zq [2, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_3 :
    ∀ r2, r2 < 64 → allowed (code3 2 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 3, r2, r3, r4, r5]) - hH (keyL [2, 3, r2, r3, r4, r5]) +
      hV (keyT [2, 3, r2, r3, r4, r5]) - hV (keyB [2, 3, r2, r3, r4, r5]) + FzF zq [2, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_3 = true := by decide +kernel
  simp only [chkB2_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 4, r2, r3, r4, r5]) - hH (keyL [2, 4, r2, r3, r4, r5]) +
      hV (keyT [2, 4, r2, r3, r4, r5]) - hV (keyB [2, 4, r2, r3, r4, r5]) + FzF zq [2, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_4 :
    ∀ r2, r2 < 64 → allowed (code3 2 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 4, r2, r3, r4, r5]) - hH (keyL [2, 4, r2, r3, r4, r5]) +
      hV (keyT [2, 4, r2, r3, r4, r5]) - hV (keyB [2, 4, r2, r3, r4, r5]) + FzF zq [2, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_4 = true := by decide +kernel
  simp only [chkB2_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 5, r2, r3, r4, r5]) - hH (keyL [2, 5, r2, r3, r4, r5]) +
      hV (keyT [2, 5, r2, r3, r4, r5]) - hV (keyB [2, 5, r2, r3, r4, r5]) + FzF zq [2, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_5 :
    ∀ r2, r2 < 64 → allowed (code3 2 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 5, r2, r3, r4, r5]) - hH (keyL [2, 5, r2, r3, r4, r5]) +
      hV (keyT [2, 5, r2, r3, r4, r5]) - hV (keyB [2, 5, r2, r3, r4, r5]) + FzF zq [2, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_5 = true := by decide +kernel
  simp only [chkB2_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 6, r2, r3, r4, r5]) - hH (keyL [2, 6, r2, r3, r4, r5]) +
      hV (keyT [2, 6, r2, r3, r4, r5]) - hV (keyB [2, 6, r2, r3, r4, r5]) + FzF zq [2, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_6 :
    ∀ r2, r2 < 64 → allowed (code3 2 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 6, r2, r3, r4, r5]) - hH (keyL [2, 6, r2, r3, r4, r5]) +
      hV (keyT [2, 6, r2, r3, r4, r5]) - hV (keyB [2, 6, r2, r3, r4, r5]) + FzF zq [2, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_6 = true := by decide +kernel
  simp only [chkB2_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 7, r2, r3, r4, r5]) - hH (keyL [2, 7, r2, r3, r4, r5]) +
      hV (keyT [2, 7, r2, r3, r4, r5]) - hV (keyB [2, 7, r2, r3, r4, r5]) + FzF zq [2, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_7 :
    ∀ r2, r2 < 64 → allowed (code3 2 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 7, r2, r3, r4, r5]) - hH (keyL [2, 7, r2, r3, r4, r5]) +
      hV (keyT [2, 7, r2, r3, r4, r5]) - hV (keyB [2, 7, r2, r3, r4, r5]) + FzF zq [2, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_7 = true := by decide +kernel
  simp only [chkB2_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 8, r2, r3, r4, r5]) - hH (keyL [2, 8, r2, r3, r4, r5]) +
      hV (keyT [2, 8, r2, r3, r4, r5]) - hV (keyB [2, 8, r2, r3, r4, r5]) + FzF zq [2, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_8 :
    ∀ r2, r2 < 64 → allowed (code3 2 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 8, r2, r3, r4, r5]) - hH (keyL [2, 8, r2, r3, r4, r5]) +
      hV (keyT [2, 8, r2, r3, r4, r5]) - hV (keyB [2, 8, r2, r3, r4, r5]) + FzF zq [2, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_8 = true := by decide +kernel
  simp only [chkB2_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 9, r2, r3, r4, r5]) - hH (keyL [2, 9, r2, r3, r4, r5]) +
      hV (keyT [2, 9, r2, r3, r4, r5]) - hV (keyB [2, 9, r2, r3, r4, r5]) + FzF zq [2, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_9 :
    ∀ r2, r2 < 64 → allowed (code3 2 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 9, r2, r3, r4, r5]) - hH (keyL [2, 9, r2, r3, r4, r5]) +
      hV (keyT [2, 9, r2, r3, r4, r5]) - hV (keyB [2, 9, r2, r3, r4, r5]) + FzF zq [2, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_9 = true := by decide +kernel
  simp only [chkB2_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 10, r2, r3, r4, r5]) - hH (keyL [2, 10, r2, r3, r4, r5]) +
      hV (keyT [2, 10, r2, r3, r4, r5]) - hV (keyB [2, 10, r2, r3, r4, r5]) + FzF zq [2, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_10 :
    ∀ r2, r2 < 64 → allowed (code3 2 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 10, r2, r3, r4, r5]) - hH (keyL [2, 10, r2, r3, r4, r5]) +
      hV (keyT [2, 10, r2, r3, r4, r5]) - hV (keyB [2, 10, r2, r3, r4, r5]) + FzF zq [2, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_10 = true := by decide +kernel
  simp only [chkB2_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 11, r2, r3, r4, r5]) - hH (keyL [2, 11, r2, r3, r4, r5]) +
      hV (keyT [2, 11, r2, r3, r4, r5]) - hV (keyB [2, 11, r2, r3, r4, r5]) + FzF zq [2, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_11 :
    ∀ r2, r2 < 64 → allowed (code3 2 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 11, r2, r3, r4, r5]) - hH (keyL [2, 11, r2, r3, r4, r5]) +
      hV (keyT [2, 11, r2, r3, r4, r5]) - hV (keyB [2, 11, r2, r3, r4, r5]) + FzF zq [2, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_11 = true := by decide +kernel
  simp only [chkB2_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 12, r2, r3, r4, r5]) - hH (keyL [2, 12, r2, r3, r4, r5]) +
      hV (keyT [2, 12, r2, r3, r4, r5]) - hV (keyB [2, 12, r2, r3, r4, r5]) + FzF zq [2, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_12 :
    ∀ r2, r2 < 64 → allowed (code3 2 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 12, r2, r3, r4, r5]) - hH (keyL [2, 12, r2, r3, r4, r5]) +
      hV (keyT [2, 12, r2, r3, r4, r5]) - hV (keyB [2, 12, r2, r3, r4, r5]) + FzF zq [2, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_12 = true := by decide +kernel
  simp only [chkB2_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 13, r2, r3, r4, r5]) - hH (keyL [2, 13, r2, r3, r4, r5]) +
      hV (keyT [2, 13, r2, r3, r4, r5]) - hV (keyB [2, 13, r2, r3, r4, r5]) + FzF zq [2, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_13 :
    ∀ r2, r2 < 64 → allowed (code3 2 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 13, r2, r3, r4, r5]) - hH (keyL [2, 13, r2, r3, r4, r5]) +
      hV (keyT [2, 13, r2, r3, r4, r5]) - hV (keyB [2, 13, r2, r3, r4, r5]) + FzF zq [2, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_13 = true := by decide +kernel
  simp only [chkB2_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 14, r2, r3, r4, r5]) - hH (keyL [2, 14, r2, r3, r4, r5]) +
      hV (keyT [2, 14, r2, r3, r4, r5]) - hV (keyB [2, 14, r2, r3, r4, r5]) + FzF zq [2, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_14 :
    ∀ r2, r2 < 64 → allowed (code3 2 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 14, r2, r3, r4, r5]) - hH (keyL [2, 14, r2, r3, r4, r5]) +
      hV (keyT [2, 14, r2, r3, r4, r5]) - hV (keyB [2, 14, r2, r3, r4, r5]) + FzF zq [2, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_14 = true := by decide +kernel
  simp only [chkB2_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 15, r2, r3, r4, r5]) - hH (keyL [2, 15, r2, r3, r4, r5]) +
      hV (keyT [2, 15, r2, r3, r4, r5]) - hV (keyB [2, 15, r2, r3, r4, r5]) + FzF zq [2, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_15 :
    ∀ r2, r2 < 64 → allowed (code3 2 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 15, r2, r3, r4, r5]) - hH (keyL [2, 15, r2, r3, r4, r5]) +
      hV (keyT [2, 15, r2, r3, r4, r5]) - hV (keyB [2, 15, r2, r3, r4, r5]) + FzF zq [2, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_15 = true := by decide +kernel
  simp only [chkB2_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 16, r2, r3, r4, r5]) - hH (keyL [2, 16, r2, r3, r4, r5]) +
      hV (keyT [2, 16, r2, r3, r4, r5]) - hV (keyB [2, 16, r2, r3, r4, r5]) + FzF zq [2, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_16 :
    ∀ r2, r2 < 64 → allowed (code3 2 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 16, r2, r3, r4, r5]) - hH (keyL [2, 16, r2, r3, r4, r5]) +
      hV (keyT [2, 16, r2, r3, r4, r5]) - hV (keyB [2, 16, r2, r3, r4, r5]) + FzF zq [2, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_16 = true := by decide +kernel
  simp only [chkB2_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 17, r2, r3, r4, r5]) - hH (keyL [2, 17, r2, r3, r4, r5]) +
      hV (keyT [2, 17, r2, r3, r4, r5]) - hV (keyB [2, 17, r2, r3, r4, r5]) + FzF zq [2, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_17 :
    ∀ r2, r2 < 64 → allowed (code3 2 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 17, r2, r3, r4, r5]) - hH (keyL [2, 17, r2, r3, r4, r5]) +
      hV (keyT [2, 17, r2, r3, r4, r5]) - hV (keyB [2, 17, r2, r3, r4, r5]) + FzF zq [2, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_17 = true := by decide +kernel
  simp only [chkB2_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 18, r2, r3, r4, r5]) - hH (keyL [2, 18, r2, r3, r4, r5]) +
      hV (keyT [2, 18, r2, r3, r4, r5]) - hV (keyB [2, 18, r2, r3, r4, r5]) + FzF zq [2, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_18 :
    ∀ r2, r2 < 64 → allowed (code3 2 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 18, r2, r3, r4, r5]) - hH (keyL [2, 18, r2, r3, r4, r5]) +
      hV (keyT [2, 18, r2, r3, r4, r5]) - hV (keyB [2, 18, r2, r3, r4, r5]) + FzF zq [2, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_18 = true := by decide +kernel
  simp only [chkB2_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 19, r2, r3, r4, r5]) - hH (keyL [2, 19, r2, r3, r4, r5]) +
      hV (keyT [2, 19, r2, r3, r4, r5]) - hV (keyB [2, 19, r2, r3, r4, r5]) + FzF zq [2, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_19 :
    ∀ r2, r2 < 64 → allowed (code3 2 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 19, r2, r3, r4, r5]) - hH (keyL [2, 19, r2, r3, r4, r5]) +
      hV (keyT [2, 19, r2, r3, r4, r5]) - hV (keyB [2, 19, r2, r3, r4, r5]) + FzF zq [2, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_19 = true := by decide +kernel
  simp only [chkB2_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 20, r2, r3, r4, r5]) - hH (keyL [2, 20, r2, r3, r4, r5]) +
      hV (keyT [2, 20, r2, r3, r4, r5]) - hV (keyB [2, 20, r2, r3, r4, r5]) + FzF zq [2, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_20 :
    ∀ r2, r2 < 64 → allowed (code3 2 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 20, r2, r3, r4, r5]) - hH (keyL [2, 20, r2, r3, r4, r5]) +
      hV (keyT [2, 20, r2, r3, r4, r5]) - hV (keyB [2, 20, r2, r3, r4, r5]) + FzF zq [2, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_20 = true := by decide +kernel
  simp only [chkB2_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 21, r2, r3, r4, r5]) - hH (keyL [2, 21, r2, r3, r4, r5]) +
      hV (keyT [2, 21, r2, r3, r4, r5]) - hV (keyB [2, 21, r2, r3, r4, r5]) + FzF zq [2, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_21 :
    ∀ r2, r2 < 64 → allowed (code3 2 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 21, r2, r3, r4, r5]) - hH (keyL [2, 21, r2, r3, r4, r5]) +
      hV (keyT [2, 21, r2, r3, r4, r5]) - hV (keyB [2, 21, r2, r3, r4, r5]) + FzF zq [2, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_21 = true := by decide +kernel
  simp only [chkB2_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 22, r2, r3, r4, r5]) - hH (keyL [2, 22, r2, r3, r4, r5]) +
      hV (keyT [2, 22, r2, r3, r4, r5]) - hV (keyB [2, 22, r2, r3, r4, r5]) + FzF zq [2, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_22 :
    ∀ r2, r2 < 64 → allowed (code3 2 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 22, r2, r3, r4, r5]) - hH (keyL [2, 22, r2, r3, r4, r5]) +
      hV (keyT [2, 22, r2, r3, r4, r5]) - hV (keyB [2, 22, r2, r3, r4, r5]) + FzF zq [2, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_22 = true := by decide +kernel
  simp only [chkB2_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 23, r2, r3, r4, r5]) - hH (keyL [2, 23, r2, r3, r4, r5]) +
      hV (keyT [2, 23, r2, r3, r4, r5]) - hV (keyB [2, 23, r2, r3, r4, r5]) + FzF zq [2, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_23 :
    ∀ r2, r2 < 64 → allowed (code3 2 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 23, r2, r3, r4, r5]) - hH (keyL [2, 23, r2, r3, r4, r5]) +
      hV (keyT [2, 23, r2, r3, r4, r5]) - hV (keyB [2, 23, r2, r3, r4, r5]) + FzF zq [2, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_23 = true := by decide +kernel
  simp only [chkB2_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 24, r2, r3, r4, r5]) - hH (keyL [2, 24, r2, r3, r4, r5]) +
      hV (keyT [2, 24, r2, r3, r4, r5]) - hV (keyB [2, 24, r2, r3, r4, r5]) + FzF zq [2, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_24 :
    ∀ r2, r2 < 64 → allowed (code3 2 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 24, r2, r3, r4, r5]) - hH (keyL [2, 24, r2, r3, r4, r5]) +
      hV (keyT [2, 24, r2, r3, r4, r5]) - hV (keyB [2, 24, r2, r3, r4, r5]) + FzF zq [2, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_24 = true := by decide +kernel
  simp only [chkB2_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 25, r2, r3, r4, r5]) - hH (keyL [2, 25, r2, r3, r4, r5]) +
      hV (keyT [2, 25, r2, r3, r4, r5]) - hV (keyB [2, 25, r2, r3, r4, r5]) + FzF zq [2, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_25 :
    ∀ r2, r2 < 64 → allowed (code3 2 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 25, r2, r3, r4, r5]) - hH (keyL [2, 25, r2, r3, r4, r5]) +
      hV (keyT [2, 25, r2, r3, r4, r5]) - hV (keyB [2, 25, r2, r3, r4, r5]) + FzF zq [2, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_25 = true := by decide +kernel
  simp only [chkB2_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 26, r2, r3, r4, r5]) - hH (keyL [2, 26, r2, r3, r4, r5]) +
      hV (keyT [2, 26, r2, r3, r4, r5]) - hV (keyB [2, 26, r2, r3, r4, r5]) + FzF zq [2, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_26 :
    ∀ r2, r2 < 64 → allowed (code3 2 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 26, r2, r3, r4, r5]) - hH (keyL [2, 26, r2, r3, r4, r5]) +
      hV (keyT [2, 26, r2, r3, r4, r5]) - hV (keyB [2, 26, r2, r3, r4, r5]) + FzF zq [2, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_26 = true := by decide +kernel
  simp only [chkB2_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 27, r2, r3, r4, r5]) - hH (keyL [2, 27, r2, r3, r4, r5]) +
      hV (keyT [2, 27, r2, r3, r4, r5]) - hV (keyB [2, 27, r2, r3, r4, r5]) + FzF zq [2, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_27 :
    ∀ r2, r2 < 64 → allowed (code3 2 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 27, r2, r3, r4, r5]) - hH (keyL [2, 27, r2, r3, r4, r5]) +
      hV (keyT [2, 27, r2, r3, r4, r5]) - hV (keyB [2, 27, r2, r3, r4, r5]) + FzF zq [2, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_27 = true := by decide +kernel
  simp only [chkB2_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 28, r2, r3, r4, r5]) - hH (keyL [2, 28, r2, r3, r4, r5]) +
      hV (keyT [2, 28, r2, r3, r4, r5]) - hV (keyB [2, 28, r2, r3, r4, r5]) + FzF zq [2, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_28 :
    ∀ r2, r2 < 64 → allowed (code3 2 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 28, r2, r3, r4, r5]) - hH (keyL [2, 28, r2, r3, r4, r5]) +
      hV (keyT [2, 28, r2, r3, r4, r5]) - hV (keyB [2, 28, r2, r3, r4, r5]) + FzF zq [2, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_28 = true := by decide +kernel
  simp only [chkB2_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 29, r2, r3, r4, r5]) - hH (keyL [2, 29, r2, r3, r4, r5]) +
      hV (keyT [2, 29, r2, r3, r4, r5]) - hV (keyB [2, 29, r2, r3, r4, r5]) + FzF zq [2, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_29 :
    ∀ r2, r2 < 64 → allowed (code3 2 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 29, r2, r3, r4, r5]) - hH (keyL [2, 29, r2, r3, r4, r5]) +
      hV (keyT [2, 29, r2, r3, r4, r5]) - hV (keyB [2, 29, r2, r3, r4, r5]) + FzF zq [2, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_29 = true := by decide +kernel
  simp only [chkB2_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 30, r2, r3, r4, r5]) - hH (keyL [2, 30, r2, r3, r4, r5]) +
      hV (keyT [2, 30, r2, r3, r4, r5]) - hV (keyB [2, 30, r2, r3, r4, r5]) + FzF zq [2, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_30 :
    ∀ r2, r2 < 64 → allowed (code3 2 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 30, r2, r3, r4, r5]) - hH (keyL [2, 30, r2, r3, r4, r5]) +
      hV (keyT [2, 30, r2, r3, r4, r5]) - hV (keyB [2, 30, r2, r3, r4, r5]) + FzF zq [2, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_30 = true := by decide +kernel
  simp only [chkB2_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 31, r2, r3, r4, r5]) - hH (keyL [2, 31, r2, r3, r4, r5]) +
      hV (keyT [2, 31, r2, r3, r4, r5]) - hV (keyB [2, 31, r2, r3, r4, r5]) + FzF zq [2, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_31 :
    ∀ r2, r2 < 64 → allowed (code3 2 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 31, r2, r3, r4, r5]) - hH (keyL [2, 31, r2, r3, r4, r5]) +
      hV (keyT [2, 31, r2, r3, r4, r5]) - hV (keyB [2, 31, r2, r3, r4, r5]) + FzF zq [2, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_31 = true := by decide +kernel
  simp only [chkB2_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 32, r2, r3, r4, r5]) - hH (keyL [2, 32, r2, r3, r4, r5]) +
      hV (keyT [2, 32, r2, r3, r4, r5]) - hV (keyB [2, 32, r2, r3, r4, r5]) + FzF zq [2, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_32 :
    ∀ r2, r2 < 64 → allowed (code3 2 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 32, r2, r3, r4, r5]) - hH (keyL [2, 32, r2, r3, r4, r5]) +
      hV (keyT [2, 32, r2, r3, r4, r5]) - hV (keyB [2, 32, r2, r3, r4, r5]) + FzF zq [2, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_32 = true := by decide +kernel
  simp only [chkB2_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 33, r2, r3, r4, r5]) - hH (keyL [2, 33, r2, r3, r4, r5]) +
      hV (keyT [2, 33, r2, r3, r4, r5]) - hV (keyB [2, 33, r2, r3, r4, r5]) + FzF zq [2, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_33 :
    ∀ r2, r2 < 64 → allowed (code3 2 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 33, r2, r3, r4, r5]) - hH (keyL [2, 33, r2, r3, r4, r5]) +
      hV (keyT [2, 33, r2, r3, r4, r5]) - hV (keyB [2, 33, r2, r3, r4, r5]) + FzF zq [2, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_33 = true := by decide +kernel
  simp only [chkB2_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 34, r2, r3, r4, r5]) - hH (keyL [2, 34, r2, r3, r4, r5]) +
      hV (keyT [2, 34, r2, r3, r4, r5]) - hV (keyB [2, 34, r2, r3, r4, r5]) + FzF zq [2, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_34 :
    ∀ r2, r2 < 64 → allowed (code3 2 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 34, r2, r3, r4, r5]) - hH (keyL [2, 34, r2, r3, r4, r5]) +
      hV (keyT [2, 34, r2, r3, r4, r5]) - hV (keyB [2, 34, r2, r3, r4, r5]) + FzF zq [2, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_34 = true := by decide +kernel
  simp only [chkB2_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 35, r2, r3, r4, r5]) - hH (keyL [2, 35, r2, r3, r4, r5]) +
      hV (keyT [2, 35, r2, r3, r4, r5]) - hV (keyB [2, 35, r2, r3, r4, r5]) + FzF zq [2, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_35 :
    ∀ r2, r2 < 64 → allowed (code3 2 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 35, r2, r3, r4, r5]) - hH (keyL [2, 35, r2, r3, r4, r5]) +
      hV (keyT [2, 35, r2, r3, r4, r5]) - hV (keyB [2, 35, r2, r3, r4, r5]) + FzF zq [2, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_35 = true := by decide +kernel
  simp only [chkB2_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 36, r2, r3, r4, r5]) - hH (keyL [2, 36, r2, r3, r4, r5]) +
      hV (keyT [2, 36, r2, r3, r4, r5]) - hV (keyB [2, 36, r2, r3, r4, r5]) + FzF zq [2, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_36 :
    ∀ r2, r2 < 64 → allowed (code3 2 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 36, r2, r3, r4, r5]) - hH (keyL [2, 36, r2, r3, r4, r5]) +
      hV (keyT [2, 36, r2, r3, r4, r5]) - hV (keyB [2, 36, r2, r3, r4, r5]) + FzF zq [2, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_36 = true := by decide +kernel
  simp only [chkB2_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 37, r2, r3, r4, r5]) - hH (keyL [2, 37, r2, r3, r4, r5]) +
      hV (keyT [2, 37, r2, r3, r4, r5]) - hV (keyB [2, 37, r2, r3, r4, r5]) + FzF zq [2, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_37 :
    ∀ r2, r2 < 64 → allowed (code3 2 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 37, r2, r3, r4, r5]) - hH (keyL [2, 37, r2, r3, r4, r5]) +
      hV (keyT [2, 37, r2, r3, r4, r5]) - hV (keyB [2, 37, r2, r3, r4, r5]) + FzF zq [2, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_37 = true := by decide +kernel
  simp only [chkB2_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 38, r2, r3, r4, r5]) - hH (keyL [2, 38, r2, r3, r4, r5]) +
      hV (keyT [2, 38, r2, r3, r4, r5]) - hV (keyB [2, 38, r2, r3, r4, r5]) + FzF zq [2, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_38 :
    ∀ r2, r2 < 64 → allowed (code3 2 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 38, r2, r3, r4, r5]) - hH (keyL [2, 38, r2, r3, r4, r5]) +
      hV (keyT [2, 38, r2, r3, r4, r5]) - hV (keyB [2, 38, r2, r3, r4, r5]) + FzF zq [2, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_38 = true := by decide +kernel
  simp only [chkB2_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 39, r2, r3, r4, r5]) - hH (keyL [2, 39, r2, r3, r4, r5]) +
      hV (keyT [2, 39, r2, r3, r4, r5]) - hV (keyB [2, 39, r2, r3, r4, r5]) + FzF zq [2, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_39 :
    ∀ r2, r2 < 64 → allowed (code3 2 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 39, r2, r3, r4, r5]) - hH (keyL [2, 39, r2, r3, r4, r5]) +
      hV (keyT [2, 39, r2, r3, r4, r5]) - hV (keyB [2, 39, r2, r3, r4, r5]) + FzF zq [2, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_39 = true := by decide +kernel
  simp only [chkB2_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 40, r2, r3, r4, r5]) - hH (keyL [2, 40, r2, r3, r4, r5]) +
      hV (keyT [2, 40, r2, r3, r4, r5]) - hV (keyB [2, 40, r2, r3, r4, r5]) + FzF zq [2, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_40 :
    ∀ r2, r2 < 64 → allowed (code3 2 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 40, r2, r3, r4, r5]) - hH (keyL [2, 40, r2, r3, r4, r5]) +
      hV (keyT [2, 40, r2, r3, r4, r5]) - hV (keyB [2, 40, r2, r3, r4, r5]) + FzF zq [2, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_40 = true := by decide +kernel
  simp only [chkB2_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 41, r2, r3, r4, r5]) - hH (keyL [2, 41, r2, r3, r4, r5]) +
      hV (keyT [2, 41, r2, r3, r4, r5]) - hV (keyB [2, 41, r2, r3, r4, r5]) + FzF zq [2, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_41 :
    ∀ r2, r2 < 64 → allowed (code3 2 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 41, r2, r3, r4, r5]) - hH (keyL [2, 41, r2, r3, r4, r5]) +
      hV (keyT [2, 41, r2, r3, r4, r5]) - hV (keyB [2, 41, r2, r3, r4, r5]) + FzF zq [2, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_41 = true := by decide +kernel
  simp only [chkB2_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 42, r2, r3, r4, r5]) - hH (keyL [2, 42, r2, r3, r4, r5]) +
      hV (keyT [2, 42, r2, r3, r4, r5]) - hV (keyB [2, 42, r2, r3, r4, r5]) + FzF zq [2, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_42 :
    ∀ r2, r2 < 64 → allowed (code3 2 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 42, r2, r3, r4, r5]) - hH (keyL [2, 42, r2, r3, r4, r5]) +
      hV (keyT [2, 42, r2, r3, r4, r5]) - hV (keyB [2, 42, r2, r3, r4, r5]) + FzF zq [2, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_42 = true := by decide +kernel
  simp only [chkB2_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 43, r2, r3, r4, r5]) - hH (keyL [2, 43, r2, r3, r4, r5]) +
      hV (keyT [2, 43, r2, r3, r4, r5]) - hV (keyB [2, 43, r2, r3, r4, r5]) + FzF zq [2, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_43 :
    ∀ r2, r2 < 64 → allowed (code3 2 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 43, r2, r3, r4, r5]) - hH (keyL [2, 43, r2, r3, r4, r5]) +
      hV (keyT [2, 43, r2, r3, r4, r5]) - hV (keyB [2, 43, r2, r3, r4, r5]) + FzF zq [2, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_43 = true := by decide +kernel
  simp only [chkB2_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 44, r2, r3, r4, r5]) - hH (keyL [2, 44, r2, r3, r4, r5]) +
      hV (keyT [2, 44, r2, r3, r4, r5]) - hV (keyB [2, 44, r2, r3, r4, r5]) + FzF zq [2, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_44 :
    ∀ r2, r2 < 64 → allowed (code3 2 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 44, r2, r3, r4, r5]) - hH (keyL [2, 44, r2, r3, r4, r5]) +
      hV (keyT [2, 44, r2, r3, r4, r5]) - hV (keyB [2, 44, r2, r3, r4, r5]) + FzF zq [2, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_44 = true := by decide +kernel
  simp only [chkB2_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 45, r2, r3, r4, r5]) - hH (keyL [2, 45, r2, r3, r4, r5]) +
      hV (keyT [2, 45, r2, r3, r4, r5]) - hV (keyB [2, 45, r2, r3, r4, r5]) + FzF zq [2, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_45 :
    ∀ r2, r2 < 64 → allowed (code3 2 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 45, r2, r3, r4, r5]) - hH (keyL [2, 45, r2, r3, r4, r5]) +
      hV (keyT [2, 45, r2, r3, r4, r5]) - hV (keyB [2, 45, r2, r3, r4, r5]) + FzF zq [2, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_45 = true := by decide +kernel
  simp only [chkB2_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 46, r2, r3, r4, r5]) - hH (keyL [2, 46, r2, r3, r4, r5]) +
      hV (keyT [2, 46, r2, r3, r4, r5]) - hV (keyB [2, 46, r2, r3, r4, r5]) + FzF zq [2, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_46 :
    ∀ r2, r2 < 64 → allowed (code3 2 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 46, r2, r3, r4, r5]) - hH (keyL [2, 46, r2, r3, r4, r5]) +
      hV (keyT [2, 46, r2, r3, r4, r5]) - hV (keyB [2, 46, r2, r3, r4, r5]) + FzF zq [2, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_46 = true := by decide +kernel
  simp only [chkB2_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 47, r2, r3, r4, r5]) - hH (keyL [2, 47, r2, r3, r4, r5]) +
      hV (keyT [2, 47, r2, r3, r4, r5]) - hV (keyB [2, 47, r2, r3, r4, r5]) + FzF zq [2, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_47 :
    ∀ r2, r2 < 64 → allowed (code3 2 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 47, r2, r3, r4, r5]) - hH (keyL [2, 47, r2, r3, r4, r5]) +
      hV (keyT [2, 47, r2, r3, r4, r5]) - hV (keyB [2, 47, r2, r3, r4, r5]) + FzF zq [2, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_47 = true := by decide +kernel
  simp only [chkB2_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 48, r2, r3, r4, r5]) - hH (keyL [2, 48, r2, r3, r4, r5]) +
      hV (keyT [2, 48, r2, r3, r4, r5]) - hV (keyB [2, 48, r2, r3, r4, r5]) + FzF zq [2, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_48 :
    ∀ r2, r2 < 64 → allowed (code3 2 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 48, r2, r3, r4, r5]) - hH (keyL [2, 48, r2, r3, r4, r5]) +
      hV (keyT [2, 48, r2, r3, r4, r5]) - hV (keyB [2, 48, r2, r3, r4, r5]) + FzF zq [2, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_48 = true := by decide +kernel
  simp only [chkB2_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 49, r2, r3, r4, r5]) - hH (keyL [2, 49, r2, r3, r4, r5]) +
      hV (keyT [2, 49, r2, r3, r4, r5]) - hV (keyB [2, 49, r2, r3, r4, r5]) + FzF zq [2, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_49 :
    ∀ r2, r2 < 64 → allowed (code3 2 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 49, r2, r3, r4, r5]) - hH (keyL [2, 49, r2, r3, r4, r5]) +
      hV (keyT [2, 49, r2, r3, r4, r5]) - hV (keyB [2, 49, r2, r3, r4, r5]) + FzF zq [2, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_49 = true := by decide +kernel
  simp only [chkB2_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 50, r2, r3, r4, r5]) - hH (keyL [2, 50, r2, r3, r4, r5]) +
      hV (keyT [2, 50, r2, r3, r4, r5]) - hV (keyB [2, 50, r2, r3, r4, r5]) + FzF zq [2, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_50 :
    ∀ r2, r2 < 64 → allowed (code3 2 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 50, r2, r3, r4, r5]) - hH (keyL [2, 50, r2, r3, r4, r5]) +
      hV (keyT [2, 50, r2, r3, r4, r5]) - hV (keyB [2, 50, r2, r3, r4, r5]) + FzF zq [2, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_50 = true := by decide +kernel
  simp only [chkB2_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 51, r2, r3, r4, r5]) - hH (keyL [2, 51, r2, r3, r4, r5]) +
      hV (keyT [2, 51, r2, r3, r4, r5]) - hV (keyB [2, 51, r2, r3, r4, r5]) + FzF zq [2, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_51 :
    ∀ r2, r2 < 64 → allowed (code3 2 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 51, r2, r3, r4, r5]) - hH (keyL [2, 51, r2, r3, r4, r5]) +
      hV (keyT [2, 51, r2, r3, r4, r5]) - hV (keyB [2, 51, r2, r3, r4, r5]) + FzF zq [2, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_51 = true := by decide +kernel
  simp only [chkB2_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 52, r2, r3, r4, r5]) - hH (keyL [2, 52, r2, r3, r4, r5]) +
      hV (keyT [2, 52, r2, r3, r4, r5]) - hV (keyB [2, 52, r2, r3, r4, r5]) + FzF zq [2, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_52 :
    ∀ r2, r2 < 64 → allowed (code3 2 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 52, r2, r3, r4, r5]) - hH (keyL [2, 52, r2, r3, r4, r5]) +
      hV (keyT [2, 52, r2, r3, r4, r5]) - hV (keyB [2, 52, r2, r3, r4, r5]) + FzF zq [2, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_52 = true := by decide +kernel
  simp only [chkB2_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 53, r2, r3, r4, r5]) - hH (keyL [2, 53, r2, r3, r4, r5]) +
      hV (keyT [2, 53, r2, r3, r4, r5]) - hV (keyB [2, 53, r2, r3, r4, r5]) + FzF zq [2, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_53 :
    ∀ r2, r2 < 64 → allowed (code3 2 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 53, r2, r3, r4, r5]) - hH (keyL [2, 53, r2, r3, r4, r5]) +
      hV (keyT [2, 53, r2, r3, r4, r5]) - hV (keyB [2, 53, r2, r3, r4, r5]) + FzF zq [2, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_53 = true := by decide +kernel
  simp only [chkB2_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 54, r2, r3, r4, r5]) - hH (keyL [2, 54, r2, r3, r4, r5]) +
      hV (keyT [2, 54, r2, r3, r4, r5]) - hV (keyB [2, 54, r2, r3, r4, r5]) + FzF zq [2, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_54 :
    ∀ r2, r2 < 64 → allowed (code3 2 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 54, r2, r3, r4, r5]) - hH (keyL [2, 54, r2, r3, r4, r5]) +
      hV (keyT [2, 54, r2, r3, r4, r5]) - hV (keyB [2, 54, r2, r3, r4, r5]) + FzF zq [2, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_54 = true := by decide +kernel
  simp only [chkB2_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 55, r2, r3, r4, r5]) - hH (keyL [2, 55, r2, r3, r4, r5]) +
      hV (keyT [2, 55, r2, r3, r4, r5]) - hV (keyB [2, 55, r2, r3, r4, r5]) + FzF zq [2, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_55 :
    ∀ r2, r2 < 64 → allowed (code3 2 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 55, r2, r3, r4, r5]) - hH (keyL [2, 55, r2, r3, r4, r5]) +
      hV (keyT [2, 55, r2, r3, r4, r5]) - hV (keyB [2, 55, r2, r3, r4, r5]) + FzF zq [2, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_55 = true := by decide +kernel
  simp only [chkB2_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 56, r2, r3, r4, r5]) - hH (keyL [2, 56, r2, r3, r4, r5]) +
      hV (keyT [2, 56, r2, r3, r4, r5]) - hV (keyB [2, 56, r2, r3, r4, r5]) + FzF zq [2, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_56 :
    ∀ r2, r2 < 64 → allowed (code3 2 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 56, r2, r3, r4, r5]) - hH (keyL [2, 56, r2, r3, r4, r5]) +
      hV (keyT [2, 56, r2, r3, r4, r5]) - hV (keyB [2, 56, r2, r3, r4, r5]) + FzF zq [2, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_56 = true := by decide +kernel
  simp only [chkB2_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 57, r2, r3, r4, r5]) - hH (keyL [2, 57, r2, r3, r4, r5]) +
      hV (keyT [2, 57, r2, r3, r4, r5]) - hV (keyB [2, 57, r2, r3, r4, r5]) + FzF zq [2, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_57 :
    ∀ r2, r2 < 64 → allowed (code3 2 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 57, r2, r3, r4, r5]) - hH (keyL [2, 57, r2, r3, r4, r5]) +
      hV (keyT [2, 57, r2, r3, r4, r5]) - hV (keyB [2, 57, r2, r3, r4, r5]) + FzF zq [2, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_57 = true := by decide +kernel
  simp only [chkB2_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 58, r2, r3, r4, r5]) - hH (keyL [2, 58, r2, r3, r4, r5]) +
      hV (keyT [2, 58, r2, r3, r4, r5]) - hV (keyB [2, 58, r2, r3, r4, r5]) + FzF zq [2, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_58 :
    ∀ r2, r2 < 64 → allowed (code3 2 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 58, r2, r3, r4, r5]) - hH (keyL [2, 58, r2, r3, r4, r5]) +
      hV (keyT [2, 58, r2, r3, r4, r5]) - hV (keyB [2, 58, r2, r3, r4, r5]) + FzF zq [2, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_58 = true := by decide +kernel
  simp only [chkB2_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 59, r2, r3, r4, r5]) - hH (keyL [2, 59, r2, r3, r4, r5]) +
      hV (keyT [2, 59, r2, r3, r4, r5]) - hV (keyB [2, 59, r2, r3, r4, r5]) + FzF zq [2, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_59 :
    ∀ r2, r2 < 64 → allowed (code3 2 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 59, r2, r3, r4, r5]) - hH (keyL [2, 59, r2, r3, r4, r5]) +
      hV (keyT [2, 59, r2, r3, r4, r5]) - hV (keyB [2, 59, r2, r3, r4, r5]) + FzF zq [2, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_59 = true := by decide +kernel
  simp only [chkB2_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 60, r2, r3, r4, r5]) - hH (keyL [2, 60, r2, r3, r4, r5]) +
      hV (keyT [2, 60, r2, r3, r4, r5]) - hV (keyB [2, 60, r2, r3, r4, r5]) + FzF zq [2, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_60 :
    ∀ r2, r2 < 64 → allowed (code3 2 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 60, r2, r3, r4, r5]) - hH (keyL [2, 60, r2, r3, r4, r5]) +
      hV (keyT [2, 60, r2, r3, r4, r5]) - hV (keyB [2, 60, r2, r3, r4, r5]) + FzF zq [2, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_60 = true := by decide +kernel
  simp only [chkB2_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 61, r2, r3, r4, r5]) - hH (keyL [2, 61, r2, r3, r4, r5]) +
      hV (keyT [2, 61, r2, r3, r4, r5]) - hV (keyB [2, 61, r2, r3, r4, r5]) + FzF zq [2, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_61 :
    ∀ r2, r2 < 64 → allowed (code3 2 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 61, r2, r3, r4, r5]) - hH (keyL [2, 61, r2, r3, r4, r5]) +
      hV (keyT [2, 61, r2, r3, r4, r5]) - hV (keyB [2, 61, r2, r3, r4, r5]) + FzF zq [2, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_61 = true := by decide +kernel
  simp only [chkB2_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 62, r2, r3, r4, r5]) - hH (keyL [2, 62, r2, r3, r4, r5]) +
      hV (keyT [2, 62, r2, r3, r4, r5]) - hV (keyB [2, 62, r2, r3, r4, r5]) + FzF zq [2, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_62 :
    ∀ r2, r2 < 64 → allowed (code3 2 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 62, r2, r3, r4, r5]) - hH (keyL [2, 62, r2, r3, r4, r5]) +
      hV (keyT [2, 62, r2, r3, r4, r5]) - hV (keyB [2, 62, r2, r3, r4, r5]) + FzF zq [2, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_62 = true := by decide +kernel
  simp only [chkB2_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB2_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 2 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [2, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 63, r2, r3, r4, r5]) - hH (keyL [2, 63, r2, r3, r4, r5]) +
      hV (keyT [2, 63, r2, r3, r4, r5]) - hV (keyB [2, 63, r2, r3, r4, r5]) + FzF zq [2, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk2_63 :
    ∀ r2, r2 < 64 → allowed (code3 2 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, 63, r2, r3, r4, r5]) - hH (keyL [2, 63, r2, r3, r4, r5]) +
      hV (keyT [2, 63, r2, r3, r4, r5]) - hV (keyB [2, 63, r2, r3, r4, r5]) + FzF zq [2, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB2_63 = true := by decide +kernel
  simp only [chkB2_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 2 satisfies the certificate inequality. -/
theorem chk2 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 2 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [2, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [2, r1, r2, r3, r4, r5]) - hH (keyL [2, r1, r2, r3, r4, r5]) +
      hV (keyT [2, r1, r2, r3, r4, r5]) - hV (keyB [2, r1, r2, r3, r4, r5]) + FzF zq [2, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk2_0
  · exact chk2_1
  · exact chk2_2
  · exact chk2_3
  · exact chk2_4
  · exact chk2_5
  · exact chk2_6
  · exact chk2_7
  · exact chk2_8
  · exact chk2_9
  · exact chk2_10
  · exact chk2_11
  · exact chk2_12
  · exact chk2_13
  · exact chk2_14
  · exact chk2_15
  · exact chk2_16
  · exact chk2_17
  · exact chk2_18
  · exact chk2_19
  · exact chk2_20
  · exact chk2_21
  · exact chk2_22
  · exact chk2_23
  · exact chk2_24
  · exact chk2_25
  · exact chk2_26
  · exact chk2_27
  · exact chk2_28
  · exact chk2_29
  · exact chk2_30
  · exact chk2_31
  · exact chk2_32
  · exact chk2_33
  · exact chk2_34
  · exact chk2_35
  · exact chk2_36
  · exact chk2_37
  · exact chk2_38
  · exact chk2_39
  · exact chk2_40
  · exact chk2_41
  · exact chk2_42
  · exact chk2_43
  · exact chk2_44
  · exact chk2_45
  · exact chk2_46
  · exact chk2_47
  · exact chk2_48
  · exact chk2_49
  · exact chk2_50
  · exact chk2_51
  · exact chk2_52
  · exact chk2_53
  · exact chk2_54
  · exact chk2_55
  · exact chk2_56
  · exact chk2_57
  · exact chk2_58
  · exact chk2_59
  · exact chk2_60
  · exact chk2_61
  · exact chk2_62
  · exact chk2_63

end ThinCoupled.Proto6
