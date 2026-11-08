import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB1_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 0, r2, r3, r4, r5]) - hH (keyL [1, 0, r2, r3, r4, r5]) +
      hV (keyT [1, 0, r2, r3, r4, r5]) - hV (keyB [1, 0, r2, r3, r4, r5]) + FzF zq [1, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_0 :
    ∀ r2, r2 < 64 → allowed (code3 1 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 0, r2, r3, r4, r5]) - hH (keyL [1, 0, r2, r3, r4, r5]) +
      hV (keyT [1, 0, r2, r3, r4, r5]) - hV (keyB [1, 0, r2, r3, r4, r5]) + FzF zq [1, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_0 = true := by decide +kernel
  simp only [chkB1_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 1, r2, r3, r4, r5]) - hH (keyL [1, 1, r2, r3, r4, r5]) +
      hV (keyT [1, 1, r2, r3, r4, r5]) - hV (keyB [1, 1, r2, r3, r4, r5]) + FzF zq [1, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_1 :
    ∀ r2, r2 < 64 → allowed (code3 1 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 1, r2, r3, r4, r5]) - hH (keyL [1, 1, r2, r3, r4, r5]) +
      hV (keyT [1, 1, r2, r3, r4, r5]) - hV (keyB [1, 1, r2, r3, r4, r5]) + FzF zq [1, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_1 = true := by decide +kernel
  simp only [chkB1_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 2, r2, r3, r4, r5]) - hH (keyL [1, 2, r2, r3, r4, r5]) +
      hV (keyT [1, 2, r2, r3, r4, r5]) - hV (keyB [1, 2, r2, r3, r4, r5]) + FzF zq [1, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_2 :
    ∀ r2, r2 < 64 → allowed (code3 1 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 2, r2, r3, r4, r5]) - hH (keyL [1, 2, r2, r3, r4, r5]) +
      hV (keyT [1, 2, r2, r3, r4, r5]) - hV (keyB [1, 2, r2, r3, r4, r5]) + FzF zq [1, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_2 = true := by decide +kernel
  simp only [chkB1_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 3, r2, r3, r4, r5]) - hH (keyL [1, 3, r2, r3, r4, r5]) +
      hV (keyT [1, 3, r2, r3, r4, r5]) - hV (keyB [1, 3, r2, r3, r4, r5]) + FzF zq [1, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_3 :
    ∀ r2, r2 < 64 → allowed (code3 1 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 3, r2, r3, r4, r5]) - hH (keyL [1, 3, r2, r3, r4, r5]) +
      hV (keyT [1, 3, r2, r3, r4, r5]) - hV (keyB [1, 3, r2, r3, r4, r5]) + FzF zq [1, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_3 = true := by decide +kernel
  simp only [chkB1_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 4, r2, r3, r4, r5]) - hH (keyL [1, 4, r2, r3, r4, r5]) +
      hV (keyT [1, 4, r2, r3, r4, r5]) - hV (keyB [1, 4, r2, r3, r4, r5]) + FzF zq [1, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_4 :
    ∀ r2, r2 < 64 → allowed (code3 1 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 4, r2, r3, r4, r5]) - hH (keyL [1, 4, r2, r3, r4, r5]) +
      hV (keyT [1, 4, r2, r3, r4, r5]) - hV (keyB [1, 4, r2, r3, r4, r5]) + FzF zq [1, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_4 = true := by decide +kernel
  simp only [chkB1_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 5, r2, r3, r4, r5]) - hH (keyL [1, 5, r2, r3, r4, r5]) +
      hV (keyT [1, 5, r2, r3, r4, r5]) - hV (keyB [1, 5, r2, r3, r4, r5]) + FzF zq [1, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_5 :
    ∀ r2, r2 < 64 → allowed (code3 1 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 5, r2, r3, r4, r5]) - hH (keyL [1, 5, r2, r3, r4, r5]) +
      hV (keyT [1, 5, r2, r3, r4, r5]) - hV (keyB [1, 5, r2, r3, r4, r5]) + FzF zq [1, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_5 = true := by decide +kernel
  simp only [chkB1_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 6, r2, r3, r4, r5]) - hH (keyL [1, 6, r2, r3, r4, r5]) +
      hV (keyT [1, 6, r2, r3, r4, r5]) - hV (keyB [1, 6, r2, r3, r4, r5]) + FzF zq [1, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_6 :
    ∀ r2, r2 < 64 → allowed (code3 1 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 6, r2, r3, r4, r5]) - hH (keyL [1, 6, r2, r3, r4, r5]) +
      hV (keyT [1, 6, r2, r3, r4, r5]) - hV (keyB [1, 6, r2, r3, r4, r5]) + FzF zq [1, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_6 = true := by decide +kernel
  simp only [chkB1_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 7, r2, r3, r4, r5]) - hH (keyL [1, 7, r2, r3, r4, r5]) +
      hV (keyT [1, 7, r2, r3, r4, r5]) - hV (keyB [1, 7, r2, r3, r4, r5]) + FzF zq [1, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_7 :
    ∀ r2, r2 < 64 → allowed (code3 1 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 7, r2, r3, r4, r5]) - hH (keyL [1, 7, r2, r3, r4, r5]) +
      hV (keyT [1, 7, r2, r3, r4, r5]) - hV (keyB [1, 7, r2, r3, r4, r5]) + FzF zq [1, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_7 = true := by decide +kernel
  simp only [chkB1_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 8, r2, r3, r4, r5]) - hH (keyL [1, 8, r2, r3, r4, r5]) +
      hV (keyT [1, 8, r2, r3, r4, r5]) - hV (keyB [1, 8, r2, r3, r4, r5]) + FzF zq [1, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_8 :
    ∀ r2, r2 < 64 → allowed (code3 1 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 8, r2, r3, r4, r5]) - hH (keyL [1, 8, r2, r3, r4, r5]) +
      hV (keyT [1, 8, r2, r3, r4, r5]) - hV (keyB [1, 8, r2, r3, r4, r5]) + FzF zq [1, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_8 = true := by decide +kernel
  simp only [chkB1_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 9, r2, r3, r4, r5]) - hH (keyL [1, 9, r2, r3, r4, r5]) +
      hV (keyT [1, 9, r2, r3, r4, r5]) - hV (keyB [1, 9, r2, r3, r4, r5]) + FzF zq [1, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_9 :
    ∀ r2, r2 < 64 → allowed (code3 1 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 9, r2, r3, r4, r5]) - hH (keyL [1, 9, r2, r3, r4, r5]) +
      hV (keyT [1, 9, r2, r3, r4, r5]) - hV (keyB [1, 9, r2, r3, r4, r5]) + FzF zq [1, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_9 = true := by decide +kernel
  simp only [chkB1_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 10, r2, r3, r4, r5]) - hH (keyL [1, 10, r2, r3, r4, r5]) +
      hV (keyT [1, 10, r2, r3, r4, r5]) - hV (keyB [1, 10, r2, r3, r4, r5]) + FzF zq [1, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_10 :
    ∀ r2, r2 < 64 → allowed (code3 1 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 10, r2, r3, r4, r5]) - hH (keyL [1, 10, r2, r3, r4, r5]) +
      hV (keyT [1, 10, r2, r3, r4, r5]) - hV (keyB [1, 10, r2, r3, r4, r5]) + FzF zq [1, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_10 = true := by decide +kernel
  simp only [chkB1_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 11, r2, r3, r4, r5]) - hH (keyL [1, 11, r2, r3, r4, r5]) +
      hV (keyT [1, 11, r2, r3, r4, r5]) - hV (keyB [1, 11, r2, r3, r4, r5]) + FzF zq [1, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_11 :
    ∀ r2, r2 < 64 → allowed (code3 1 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 11, r2, r3, r4, r5]) - hH (keyL [1, 11, r2, r3, r4, r5]) +
      hV (keyT [1, 11, r2, r3, r4, r5]) - hV (keyB [1, 11, r2, r3, r4, r5]) + FzF zq [1, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_11 = true := by decide +kernel
  simp only [chkB1_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 12, r2, r3, r4, r5]) - hH (keyL [1, 12, r2, r3, r4, r5]) +
      hV (keyT [1, 12, r2, r3, r4, r5]) - hV (keyB [1, 12, r2, r3, r4, r5]) + FzF zq [1, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_12 :
    ∀ r2, r2 < 64 → allowed (code3 1 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 12, r2, r3, r4, r5]) - hH (keyL [1, 12, r2, r3, r4, r5]) +
      hV (keyT [1, 12, r2, r3, r4, r5]) - hV (keyB [1, 12, r2, r3, r4, r5]) + FzF zq [1, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_12 = true := by decide +kernel
  simp only [chkB1_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 13, r2, r3, r4, r5]) - hH (keyL [1, 13, r2, r3, r4, r5]) +
      hV (keyT [1, 13, r2, r3, r4, r5]) - hV (keyB [1, 13, r2, r3, r4, r5]) + FzF zq [1, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_13 :
    ∀ r2, r2 < 64 → allowed (code3 1 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 13, r2, r3, r4, r5]) - hH (keyL [1, 13, r2, r3, r4, r5]) +
      hV (keyT [1, 13, r2, r3, r4, r5]) - hV (keyB [1, 13, r2, r3, r4, r5]) + FzF zq [1, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_13 = true := by decide +kernel
  simp only [chkB1_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 14, r2, r3, r4, r5]) - hH (keyL [1, 14, r2, r3, r4, r5]) +
      hV (keyT [1, 14, r2, r3, r4, r5]) - hV (keyB [1, 14, r2, r3, r4, r5]) + FzF zq [1, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_14 :
    ∀ r2, r2 < 64 → allowed (code3 1 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 14, r2, r3, r4, r5]) - hH (keyL [1, 14, r2, r3, r4, r5]) +
      hV (keyT [1, 14, r2, r3, r4, r5]) - hV (keyB [1, 14, r2, r3, r4, r5]) + FzF zq [1, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_14 = true := by decide +kernel
  simp only [chkB1_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 15, r2, r3, r4, r5]) - hH (keyL [1, 15, r2, r3, r4, r5]) +
      hV (keyT [1, 15, r2, r3, r4, r5]) - hV (keyB [1, 15, r2, r3, r4, r5]) + FzF zq [1, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_15 :
    ∀ r2, r2 < 64 → allowed (code3 1 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 15, r2, r3, r4, r5]) - hH (keyL [1, 15, r2, r3, r4, r5]) +
      hV (keyT [1, 15, r2, r3, r4, r5]) - hV (keyB [1, 15, r2, r3, r4, r5]) + FzF zq [1, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_15 = true := by decide +kernel
  simp only [chkB1_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 16, r2, r3, r4, r5]) - hH (keyL [1, 16, r2, r3, r4, r5]) +
      hV (keyT [1, 16, r2, r3, r4, r5]) - hV (keyB [1, 16, r2, r3, r4, r5]) + FzF zq [1, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_16 :
    ∀ r2, r2 < 64 → allowed (code3 1 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 16, r2, r3, r4, r5]) - hH (keyL [1, 16, r2, r3, r4, r5]) +
      hV (keyT [1, 16, r2, r3, r4, r5]) - hV (keyB [1, 16, r2, r3, r4, r5]) + FzF zq [1, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_16 = true := by decide +kernel
  simp only [chkB1_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 17, r2, r3, r4, r5]) - hH (keyL [1, 17, r2, r3, r4, r5]) +
      hV (keyT [1, 17, r2, r3, r4, r5]) - hV (keyB [1, 17, r2, r3, r4, r5]) + FzF zq [1, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_17 :
    ∀ r2, r2 < 64 → allowed (code3 1 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 17, r2, r3, r4, r5]) - hH (keyL [1, 17, r2, r3, r4, r5]) +
      hV (keyT [1, 17, r2, r3, r4, r5]) - hV (keyB [1, 17, r2, r3, r4, r5]) + FzF zq [1, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_17 = true := by decide +kernel
  simp only [chkB1_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 18, r2, r3, r4, r5]) - hH (keyL [1, 18, r2, r3, r4, r5]) +
      hV (keyT [1, 18, r2, r3, r4, r5]) - hV (keyB [1, 18, r2, r3, r4, r5]) + FzF zq [1, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_18 :
    ∀ r2, r2 < 64 → allowed (code3 1 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 18, r2, r3, r4, r5]) - hH (keyL [1, 18, r2, r3, r4, r5]) +
      hV (keyT [1, 18, r2, r3, r4, r5]) - hV (keyB [1, 18, r2, r3, r4, r5]) + FzF zq [1, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_18 = true := by decide +kernel
  simp only [chkB1_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 19, r2, r3, r4, r5]) - hH (keyL [1, 19, r2, r3, r4, r5]) +
      hV (keyT [1, 19, r2, r3, r4, r5]) - hV (keyB [1, 19, r2, r3, r4, r5]) + FzF zq [1, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_19 :
    ∀ r2, r2 < 64 → allowed (code3 1 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 19, r2, r3, r4, r5]) - hH (keyL [1, 19, r2, r3, r4, r5]) +
      hV (keyT [1, 19, r2, r3, r4, r5]) - hV (keyB [1, 19, r2, r3, r4, r5]) + FzF zq [1, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_19 = true := by decide +kernel
  simp only [chkB1_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 20, r2, r3, r4, r5]) - hH (keyL [1, 20, r2, r3, r4, r5]) +
      hV (keyT [1, 20, r2, r3, r4, r5]) - hV (keyB [1, 20, r2, r3, r4, r5]) + FzF zq [1, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_20 :
    ∀ r2, r2 < 64 → allowed (code3 1 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 20, r2, r3, r4, r5]) - hH (keyL [1, 20, r2, r3, r4, r5]) +
      hV (keyT [1, 20, r2, r3, r4, r5]) - hV (keyB [1, 20, r2, r3, r4, r5]) + FzF zq [1, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_20 = true := by decide +kernel
  simp only [chkB1_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 21, r2, r3, r4, r5]) - hH (keyL [1, 21, r2, r3, r4, r5]) +
      hV (keyT [1, 21, r2, r3, r4, r5]) - hV (keyB [1, 21, r2, r3, r4, r5]) + FzF zq [1, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_21 :
    ∀ r2, r2 < 64 → allowed (code3 1 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 21, r2, r3, r4, r5]) - hH (keyL [1, 21, r2, r3, r4, r5]) +
      hV (keyT [1, 21, r2, r3, r4, r5]) - hV (keyB [1, 21, r2, r3, r4, r5]) + FzF zq [1, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_21 = true := by decide +kernel
  simp only [chkB1_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 22, r2, r3, r4, r5]) - hH (keyL [1, 22, r2, r3, r4, r5]) +
      hV (keyT [1, 22, r2, r3, r4, r5]) - hV (keyB [1, 22, r2, r3, r4, r5]) + FzF zq [1, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_22 :
    ∀ r2, r2 < 64 → allowed (code3 1 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 22, r2, r3, r4, r5]) - hH (keyL [1, 22, r2, r3, r4, r5]) +
      hV (keyT [1, 22, r2, r3, r4, r5]) - hV (keyB [1, 22, r2, r3, r4, r5]) + FzF zq [1, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_22 = true := by decide +kernel
  simp only [chkB1_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 23, r2, r3, r4, r5]) - hH (keyL [1, 23, r2, r3, r4, r5]) +
      hV (keyT [1, 23, r2, r3, r4, r5]) - hV (keyB [1, 23, r2, r3, r4, r5]) + FzF zq [1, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_23 :
    ∀ r2, r2 < 64 → allowed (code3 1 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 23, r2, r3, r4, r5]) - hH (keyL [1, 23, r2, r3, r4, r5]) +
      hV (keyT [1, 23, r2, r3, r4, r5]) - hV (keyB [1, 23, r2, r3, r4, r5]) + FzF zq [1, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_23 = true := by decide +kernel
  simp only [chkB1_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 24, r2, r3, r4, r5]) - hH (keyL [1, 24, r2, r3, r4, r5]) +
      hV (keyT [1, 24, r2, r3, r4, r5]) - hV (keyB [1, 24, r2, r3, r4, r5]) + FzF zq [1, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_24 :
    ∀ r2, r2 < 64 → allowed (code3 1 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 24, r2, r3, r4, r5]) - hH (keyL [1, 24, r2, r3, r4, r5]) +
      hV (keyT [1, 24, r2, r3, r4, r5]) - hV (keyB [1, 24, r2, r3, r4, r5]) + FzF zq [1, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_24 = true := by decide +kernel
  simp only [chkB1_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 25, r2, r3, r4, r5]) - hH (keyL [1, 25, r2, r3, r4, r5]) +
      hV (keyT [1, 25, r2, r3, r4, r5]) - hV (keyB [1, 25, r2, r3, r4, r5]) + FzF zq [1, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_25 :
    ∀ r2, r2 < 64 → allowed (code3 1 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 25, r2, r3, r4, r5]) - hH (keyL [1, 25, r2, r3, r4, r5]) +
      hV (keyT [1, 25, r2, r3, r4, r5]) - hV (keyB [1, 25, r2, r3, r4, r5]) + FzF zq [1, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_25 = true := by decide +kernel
  simp only [chkB1_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 26, r2, r3, r4, r5]) - hH (keyL [1, 26, r2, r3, r4, r5]) +
      hV (keyT [1, 26, r2, r3, r4, r5]) - hV (keyB [1, 26, r2, r3, r4, r5]) + FzF zq [1, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_26 :
    ∀ r2, r2 < 64 → allowed (code3 1 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 26, r2, r3, r4, r5]) - hH (keyL [1, 26, r2, r3, r4, r5]) +
      hV (keyT [1, 26, r2, r3, r4, r5]) - hV (keyB [1, 26, r2, r3, r4, r5]) + FzF zq [1, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_26 = true := by decide +kernel
  simp only [chkB1_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 27, r2, r3, r4, r5]) - hH (keyL [1, 27, r2, r3, r4, r5]) +
      hV (keyT [1, 27, r2, r3, r4, r5]) - hV (keyB [1, 27, r2, r3, r4, r5]) + FzF zq [1, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_27 :
    ∀ r2, r2 < 64 → allowed (code3 1 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 27, r2, r3, r4, r5]) - hH (keyL [1, 27, r2, r3, r4, r5]) +
      hV (keyT [1, 27, r2, r3, r4, r5]) - hV (keyB [1, 27, r2, r3, r4, r5]) + FzF zq [1, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_27 = true := by decide +kernel
  simp only [chkB1_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 28, r2, r3, r4, r5]) - hH (keyL [1, 28, r2, r3, r4, r5]) +
      hV (keyT [1, 28, r2, r3, r4, r5]) - hV (keyB [1, 28, r2, r3, r4, r5]) + FzF zq [1, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_28 :
    ∀ r2, r2 < 64 → allowed (code3 1 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 28, r2, r3, r4, r5]) - hH (keyL [1, 28, r2, r3, r4, r5]) +
      hV (keyT [1, 28, r2, r3, r4, r5]) - hV (keyB [1, 28, r2, r3, r4, r5]) + FzF zq [1, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_28 = true := by decide +kernel
  simp only [chkB1_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 29, r2, r3, r4, r5]) - hH (keyL [1, 29, r2, r3, r4, r5]) +
      hV (keyT [1, 29, r2, r3, r4, r5]) - hV (keyB [1, 29, r2, r3, r4, r5]) + FzF zq [1, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_29 :
    ∀ r2, r2 < 64 → allowed (code3 1 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 29, r2, r3, r4, r5]) - hH (keyL [1, 29, r2, r3, r4, r5]) +
      hV (keyT [1, 29, r2, r3, r4, r5]) - hV (keyB [1, 29, r2, r3, r4, r5]) + FzF zq [1, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_29 = true := by decide +kernel
  simp only [chkB1_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 30, r2, r3, r4, r5]) - hH (keyL [1, 30, r2, r3, r4, r5]) +
      hV (keyT [1, 30, r2, r3, r4, r5]) - hV (keyB [1, 30, r2, r3, r4, r5]) + FzF zq [1, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_30 :
    ∀ r2, r2 < 64 → allowed (code3 1 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 30, r2, r3, r4, r5]) - hH (keyL [1, 30, r2, r3, r4, r5]) +
      hV (keyT [1, 30, r2, r3, r4, r5]) - hV (keyB [1, 30, r2, r3, r4, r5]) + FzF zq [1, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_30 = true := by decide +kernel
  simp only [chkB1_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 31, r2, r3, r4, r5]) - hH (keyL [1, 31, r2, r3, r4, r5]) +
      hV (keyT [1, 31, r2, r3, r4, r5]) - hV (keyB [1, 31, r2, r3, r4, r5]) + FzF zq [1, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_31 :
    ∀ r2, r2 < 64 → allowed (code3 1 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 31, r2, r3, r4, r5]) - hH (keyL [1, 31, r2, r3, r4, r5]) +
      hV (keyT [1, 31, r2, r3, r4, r5]) - hV (keyB [1, 31, r2, r3, r4, r5]) + FzF zq [1, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_31 = true := by decide +kernel
  simp only [chkB1_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 32, r2, r3, r4, r5]) - hH (keyL [1, 32, r2, r3, r4, r5]) +
      hV (keyT [1, 32, r2, r3, r4, r5]) - hV (keyB [1, 32, r2, r3, r4, r5]) + FzF zq [1, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_32 :
    ∀ r2, r2 < 64 → allowed (code3 1 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 32, r2, r3, r4, r5]) - hH (keyL [1, 32, r2, r3, r4, r5]) +
      hV (keyT [1, 32, r2, r3, r4, r5]) - hV (keyB [1, 32, r2, r3, r4, r5]) + FzF zq [1, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_32 = true := by decide +kernel
  simp only [chkB1_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 33, r2, r3, r4, r5]) - hH (keyL [1, 33, r2, r3, r4, r5]) +
      hV (keyT [1, 33, r2, r3, r4, r5]) - hV (keyB [1, 33, r2, r3, r4, r5]) + FzF zq [1, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_33 :
    ∀ r2, r2 < 64 → allowed (code3 1 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 33, r2, r3, r4, r5]) - hH (keyL [1, 33, r2, r3, r4, r5]) +
      hV (keyT [1, 33, r2, r3, r4, r5]) - hV (keyB [1, 33, r2, r3, r4, r5]) + FzF zq [1, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_33 = true := by decide +kernel
  simp only [chkB1_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 34, r2, r3, r4, r5]) - hH (keyL [1, 34, r2, r3, r4, r5]) +
      hV (keyT [1, 34, r2, r3, r4, r5]) - hV (keyB [1, 34, r2, r3, r4, r5]) + FzF zq [1, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_34 :
    ∀ r2, r2 < 64 → allowed (code3 1 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 34, r2, r3, r4, r5]) - hH (keyL [1, 34, r2, r3, r4, r5]) +
      hV (keyT [1, 34, r2, r3, r4, r5]) - hV (keyB [1, 34, r2, r3, r4, r5]) + FzF zq [1, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_34 = true := by decide +kernel
  simp only [chkB1_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 35, r2, r3, r4, r5]) - hH (keyL [1, 35, r2, r3, r4, r5]) +
      hV (keyT [1, 35, r2, r3, r4, r5]) - hV (keyB [1, 35, r2, r3, r4, r5]) + FzF zq [1, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_35 :
    ∀ r2, r2 < 64 → allowed (code3 1 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 35, r2, r3, r4, r5]) - hH (keyL [1, 35, r2, r3, r4, r5]) +
      hV (keyT [1, 35, r2, r3, r4, r5]) - hV (keyB [1, 35, r2, r3, r4, r5]) + FzF zq [1, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_35 = true := by decide +kernel
  simp only [chkB1_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 36, r2, r3, r4, r5]) - hH (keyL [1, 36, r2, r3, r4, r5]) +
      hV (keyT [1, 36, r2, r3, r4, r5]) - hV (keyB [1, 36, r2, r3, r4, r5]) + FzF zq [1, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_36 :
    ∀ r2, r2 < 64 → allowed (code3 1 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 36, r2, r3, r4, r5]) - hH (keyL [1, 36, r2, r3, r4, r5]) +
      hV (keyT [1, 36, r2, r3, r4, r5]) - hV (keyB [1, 36, r2, r3, r4, r5]) + FzF zq [1, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_36 = true := by decide +kernel
  simp only [chkB1_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 37, r2, r3, r4, r5]) - hH (keyL [1, 37, r2, r3, r4, r5]) +
      hV (keyT [1, 37, r2, r3, r4, r5]) - hV (keyB [1, 37, r2, r3, r4, r5]) + FzF zq [1, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_37 :
    ∀ r2, r2 < 64 → allowed (code3 1 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 37, r2, r3, r4, r5]) - hH (keyL [1, 37, r2, r3, r4, r5]) +
      hV (keyT [1, 37, r2, r3, r4, r5]) - hV (keyB [1, 37, r2, r3, r4, r5]) + FzF zq [1, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_37 = true := by decide +kernel
  simp only [chkB1_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 38, r2, r3, r4, r5]) - hH (keyL [1, 38, r2, r3, r4, r5]) +
      hV (keyT [1, 38, r2, r3, r4, r5]) - hV (keyB [1, 38, r2, r3, r4, r5]) + FzF zq [1, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_38 :
    ∀ r2, r2 < 64 → allowed (code3 1 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 38, r2, r3, r4, r5]) - hH (keyL [1, 38, r2, r3, r4, r5]) +
      hV (keyT [1, 38, r2, r3, r4, r5]) - hV (keyB [1, 38, r2, r3, r4, r5]) + FzF zq [1, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_38 = true := by decide +kernel
  simp only [chkB1_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 39, r2, r3, r4, r5]) - hH (keyL [1, 39, r2, r3, r4, r5]) +
      hV (keyT [1, 39, r2, r3, r4, r5]) - hV (keyB [1, 39, r2, r3, r4, r5]) + FzF zq [1, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_39 :
    ∀ r2, r2 < 64 → allowed (code3 1 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 39, r2, r3, r4, r5]) - hH (keyL [1, 39, r2, r3, r4, r5]) +
      hV (keyT [1, 39, r2, r3, r4, r5]) - hV (keyB [1, 39, r2, r3, r4, r5]) + FzF zq [1, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_39 = true := by decide +kernel
  simp only [chkB1_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 40, r2, r3, r4, r5]) - hH (keyL [1, 40, r2, r3, r4, r5]) +
      hV (keyT [1, 40, r2, r3, r4, r5]) - hV (keyB [1, 40, r2, r3, r4, r5]) + FzF zq [1, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_40 :
    ∀ r2, r2 < 64 → allowed (code3 1 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 40, r2, r3, r4, r5]) - hH (keyL [1, 40, r2, r3, r4, r5]) +
      hV (keyT [1, 40, r2, r3, r4, r5]) - hV (keyB [1, 40, r2, r3, r4, r5]) + FzF zq [1, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_40 = true := by decide +kernel
  simp only [chkB1_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 41, r2, r3, r4, r5]) - hH (keyL [1, 41, r2, r3, r4, r5]) +
      hV (keyT [1, 41, r2, r3, r4, r5]) - hV (keyB [1, 41, r2, r3, r4, r5]) + FzF zq [1, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_41 :
    ∀ r2, r2 < 64 → allowed (code3 1 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 41, r2, r3, r4, r5]) - hH (keyL [1, 41, r2, r3, r4, r5]) +
      hV (keyT [1, 41, r2, r3, r4, r5]) - hV (keyB [1, 41, r2, r3, r4, r5]) + FzF zq [1, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_41 = true := by decide +kernel
  simp only [chkB1_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 42, r2, r3, r4, r5]) - hH (keyL [1, 42, r2, r3, r4, r5]) +
      hV (keyT [1, 42, r2, r3, r4, r5]) - hV (keyB [1, 42, r2, r3, r4, r5]) + FzF zq [1, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_42 :
    ∀ r2, r2 < 64 → allowed (code3 1 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 42, r2, r3, r4, r5]) - hH (keyL [1, 42, r2, r3, r4, r5]) +
      hV (keyT [1, 42, r2, r3, r4, r5]) - hV (keyB [1, 42, r2, r3, r4, r5]) + FzF zq [1, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_42 = true := by decide +kernel
  simp only [chkB1_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 43, r2, r3, r4, r5]) - hH (keyL [1, 43, r2, r3, r4, r5]) +
      hV (keyT [1, 43, r2, r3, r4, r5]) - hV (keyB [1, 43, r2, r3, r4, r5]) + FzF zq [1, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_43 :
    ∀ r2, r2 < 64 → allowed (code3 1 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 43, r2, r3, r4, r5]) - hH (keyL [1, 43, r2, r3, r4, r5]) +
      hV (keyT [1, 43, r2, r3, r4, r5]) - hV (keyB [1, 43, r2, r3, r4, r5]) + FzF zq [1, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_43 = true := by decide +kernel
  simp only [chkB1_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 44, r2, r3, r4, r5]) - hH (keyL [1, 44, r2, r3, r4, r5]) +
      hV (keyT [1, 44, r2, r3, r4, r5]) - hV (keyB [1, 44, r2, r3, r4, r5]) + FzF zq [1, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_44 :
    ∀ r2, r2 < 64 → allowed (code3 1 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 44, r2, r3, r4, r5]) - hH (keyL [1, 44, r2, r3, r4, r5]) +
      hV (keyT [1, 44, r2, r3, r4, r5]) - hV (keyB [1, 44, r2, r3, r4, r5]) + FzF zq [1, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_44 = true := by decide +kernel
  simp only [chkB1_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 45, r2, r3, r4, r5]) - hH (keyL [1, 45, r2, r3, r4, r5]) +
      hV (keyT [1, 45, r2, r3, r4, r5]) - hV (keyB [1, 45, r2, r3, r4, r5]) + FzF zq [1, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_45 :
    ∀ r2, r2 < 64 → allowed (code3 1 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 45, r2, r3, r4, r5]) - hH (keyL [1, 45, r2, r3, r4, r5]) +
      hV (keyT [1, 45, r2, r3, r4, r5]) - hV (keyB [1, 45, r2, r3, r4, r5]) + FzF zq [1, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_45 = true := by decide +kernel
  simp only [chkB1_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 46, r2, r3, r4, r5]) - hH (keyL [1, 46, r2, r3, r4, r5]) +
      hV (keyT [1, 46, r2, r3, r4, r5]) - hV (keyB [1, 46, r2, r3, r4, r5]) + FzF zq [1, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_46 :
    ∀ r2, r2 < 64 → allowed (code3 1 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 46, r2, r3, r4, r5]) - hH (keyL [1, 46, r2, r3, r4, r5]) +
      hV (keyT [1, 46, r2, r3, r4, r5]) - hV (keyB [1, 46, r2, r3, r4, r5]) + FzF zq [1, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_46 = true := by decide +kernel
  simp only [chkB1_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 47, r2, r3, r4, r5]) - hH (keyL [1, 47, r2, r3, r4, r5]) +
      hV (keyT [1, 47, r2, r3, r4, r5]) - hV (keyB [1, 47, r2, r3, r4, r5]) + FzF zq [1, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_47 :
    ∀ r2, r2 < 64 → allowed (code3 1 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 47, r2, r3, r4, r5]) - hH (keyL [1, 47, r2, r3, r4, r5]) +
      hV (keyT [1, 47, r2, r3, r4, r5]) - hV (keyB [1, 47, r2, r3, r4, r5]) + FzF zq [1, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_47 = true := by decide +kernel
  simp only [chkB1_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 48, r2, r3, r4, r5]) - hH (keyL [1, 48, r2, r3, r4, r5]) +
      hV (keyT [1, 48, r2, r3, r4, r5]) - hV (keyB [1, 48, r2, r3, r4, r5]) + FzF zq [1, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_48 :
    ∀ r2, r2 < 64 → allowed (code3 1 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 48, r2, r3, r4, r5]) - hH (keyL [1, 48, r2, r3, r4, r5]) +
      hV (keyT [1, 48, r2, r3, r4, r5]) - hV (keyB [1, 48, r2, r3, r4, r5]) + FzF zq [1, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_48 = true := by decide +kernel
  simp only [chkB1_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 49, r2, r3, r4, r5]) - hH (keyL [1, 49, r2, r3, r4, r5]) +
      hV (keyT [1, 49, r2, r3, r4, r5]) - hV (keyB [1, 49, r2, r3, r4, r5]) + FzF zq [1, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_49 :
    ∀ r2, r2 < 64 → allowed (code3 1 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 49, r2, r3, r4, r5]) - hH (keyL [1, 49, r2, r3, r4, r5]) +
      hV (keyT [1, 49, r2, r3, r4, r5]) - hV (keyB [1, 49, r2, r3, r4, r5]) + FzF zq [1, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_49 = true := by decide +kernel
  simp only [chkB1_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 50, r2, r3, r4, r5]) - hH (keyL [1, 50, r2, r3, r4, r5]) +
      hV (keyT [1, 50, r2, r3, r4, r5]) - hV (keyB [1, 50, r2, r3, r4, r5]) + FzF zq [1, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_50 :
    ∀ r2, r2 < 64 → allowed (code3 1 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 50, r2, r3, r4, r5]) - hH (keyL [1, 50, r2, r3, r4, r5]) +
      hV (keyT [1, 50, r2, r3, r4, r5]) - hV (keyB [1, 50, r2, r3, r4, r5]) + FzF zq [1, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_50 = true := by decide +kernel
  simp only [chkB1_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 51, r2, r3, r4, r5]) - hH (keyL [1, 51, r2, r3, r4, r5]) +
      hV (keyT [1, 51, r2, r3, r4, r5]) - hV (keyB [1, 51, r2, r3, r4, r5]) + FzF zq [1, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_51 :
    ∀ r2, r2 < 64 → allowed (code3 1 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 51, r2, r3, r4, r5]) - hH (keyL [1, 51, r2, r3, r4, r5]) +
      hV (keyT [1, 51, r2, r3, r4, r5]) - hV (keyB [1, 51, r2, r3, r4, r5]) + FzF zq [1, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_51 = true := by decide +kernel
  simp only [chkB1_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 52, r2, r3, r4, r5]) - hH (keyL [1, 52, r2, r3, r4, r5]) +
      hV (keyT [1, 52, r2, r3, r4, r5]) - hV (keyB [1, 52, r2, r3, r4, r5]) + FzF zq [1, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_52 :
    ∀ r2, r2 < 64 → allowed (code3 1 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 52, r2, r3, r4, r5]) - hH (keyL [1, 52, r2, r3, r4, r5]) +
      hV (keyT [1, 52, r2, r3, r4, r5]) - hV (keyB [1, 52, r2, r3, r4, r5]) + FzF zq [1, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_52 = true := by decide +kernel
  simp only [chkB1_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 53, r2, r3, r4, r5]) - hH (keyL [1, 53, r2, r3, r4, r5]) +
      hV (keyT [1, 53, r2, r3, r4, r5]) - hV (keyB [1, 53, r2, r3, r4, r5]) + FzF zq [1, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_53 :
    ∀ r2, r2 < 64 → allowed (code3 1 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 53, r2, r3, r4, r5]) - hH (keyL [1, 53, r2, r3, r4, r5]) +
      hV (keyT [1, 53, r2, r3, r4, r5]) - hV (keyB [1, 53, r2, r3, r4, r5]) + FzF zq [1, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_53 = true := by decide +kernel
  simp only [chkB1_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 54, r2, r3, r4, r5]) - hH (keyL [1, 54, r2, r3, r4, r5]) +
      hV (keyT [1, 54, r2, r3, r4, r5]) - hV (keyB [1, 54, r2, r3, r4, r5]) + FzF zq [1, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_54 :
    ∀ r2, r2 < 64 → allowed (code3 1 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 54, r2, r3, r4, r5]) - hH (keyL [1, 54, r2, r3, r4, r5]) +
      hV (keyT [1, 54, r2, r3, r4, r5]) - hV (keyB [1, 54, r2, r3, r4, r5]) + FzF zq [1, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_54 = true := by decide +kernel
  simp only [chkB1_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 55, r2, r3, r4, r5]) - hH (keyL [1, 55, r2, r3, r4, r5]) +
      hV (keyT [1, 55, r2, r3, r4, r5]) - hV (keyB [1, 55, r2, r3, r4, r5]) + FzF zq [1, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_55 :
    ∀ r2, r2 < 64 → allowed (code3 1 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 55, r2, r3, r4, r5]) - hH (keyL [1, 55, r2, r3, r4, r5]) +
      hV (keyT [1, 55, r2, r3, r4, r5]) - hV (keyB [1, 55, r2, r3, r4, r5]) + FzF zq [1, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_55 = true := by decide +kernel
  simp only [chkB1_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 56, r2, r3, r4, r5]) - hH (keyL [1, 56, r2, r3, r4, r5]) +
      hV (keyT [1, 56, r2, r3, r4, r5]) - hV (keyB [1, 56, r2, r3, r4, r5]) + FzF zq [1, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_56 :
    ∀ r2, r2 < 64 → allowed (code3 1 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 56, r2, r3, r4, r5]) - hH (keyL [1, 56, r2, r3, r4, r5]) +
      hV (keyT [1, 56, r2, r3, r4, r5]) - hV (keyB [1, 56, r2, r3, r4, r5]) + FzF zq [1, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_56 = true := by decide +kernel
  simp only [chkB1_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 57, r2, r3, r4, r5]) - hH (keyL [1, 57, r2, r3, r4, r5]) +
      hV (keyT [1, 57, r2, r3, r4, r5]) - hV (keyB [1, 57, r2, r3, r4, r5]) + FzF zq [1, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_57 :
    ∀ r2, r2 < 64 → allowed (code3 1 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 57, r2, r3, r4, r5]) - hH (keyL [1, 57, r2, r3, r4, r5]) +
      hV (keyT [1, 57, r2, r3, r4, r5]) - hV (keyB [1, 57, r2, r3, r4, r5]) + FzF zq [1, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_57 = true := by decide +kernel
  simp only [chkB1_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 58, r2, r3, r4, r5]) - hH (keyL [1, 58, r2, r3, r4, r5]) +
      hV (keyT [1, 58, r2, r3, r4, r5]) - hV (keyB [1, 58, r2, r3, r4, r5]) + FzF zq [1, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_58 :
    ∀ r2, r2 < 64 → allowed (code3 1 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 58, r2, r3, r4, r5]) - hH (keyL [1, 58, r2, r3, r4, r5]) +
      hV (keyT [1, 58, r2, r3, r4, r5]) - hV (keyB [1, 58, r2, r3, r4, r5]) + FzF zq [1, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_58 = true := by decide +kernel
  simp only [chkB1_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 59, r2, r3, r4, r5]) - hH (keyL [1, 59, r2, r3, r4, r5]) +
      hV (keyT [1, 59, r2, r3, r4, r5]) - hV (keyB [1, 59, r2, r3, r4, r5]) + FzF zq [1, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_59 :
    ∀ r2, r2 < 64 → allowed (code3 1 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 59, r2, r3, r4, r5]) - hH (keyL [1, 59, r2, r3, r4, r5]) +
      hV (keyT [1, 59, r2, r3, r4, r5]) - hV (keyB [1, 59, r2, r3, r4, r5]) + FzF zq [1, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_59 = true := by decide +kernel
  simp only [chkB1_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 60, r2, r3, r4, r5]) - hH (keyL [1, 60, r2, r3, r4, r5]) +
      hV (keyT [1, 60, r2, r3, r4, r5]) - hV (keyB [1, 60, r2, r3, r4, r5]) + FzF zq [1, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_60 :
    ∀ r2, r2 < 64 → allowed (code3 1 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 60, r2, r3, r4, r5]) - hH (keyL [1, 60, r2, r3, r4, r5]) +
      hV (keyT [1, 60, r2, r3, r4, r5]) - hV (keyB [1, 60, r2, r3, r4, r5]) + FzF zq [1, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_60 = true := by decide +kernel
  simp only [chkB1_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 61, r2, r3, r4, r5]) - hH (keyL [1, 61, r2, r3, r4, r5]) +
      hV (keyT [1, 61, r2, r3, r4, r5]) - hV (keyB [1, 61, r2, r3, r4, r5]) + FzF zq [1, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_61 :
    ∀ r2, r2 < 64 → allowed (code3 1 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 61, r2, r3, r4, r5]) - hH (keyL [1, 61, r2, r3, r4, r5]) +
      hV (keyT [1, 61, r2, r3, r4, r5]) - hV (keyB [1, 61, r2, r3, r4, r5]) + FzF zq [1, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_61 = true := by decide +kernel
  simp only [chkB1_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 62, r2, r3, r4, r5]) - hH (keyL [1, 62, r2, r3, r4, r5]) +
      hV (keyT [1, 62, r2, r3, r4, r5]) - hV (keyB [1, 62, r2, r3, r4, r5]) + FzF zq [1, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_62 :
    ∀ r2, r2 < 64 → allowed (code3 1 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 62, r2, r3, r4, r5]) - hH (keyL [1, 62, r2, r3, r4, r5]) +
      hV (keyT [1, 62, r2, r3, r4, r5]) - hV (keyB [1, 62, r2, r3, r4, r5]) + FzF zq [1, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_62 = true := by decide +kernel
  simp only [chkB1_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB1_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 1 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [1, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 63, r2, r3, r4, r5]) - hH (keyL [1, 63, r2, r3, r4, r5]) +
      hV (keyT [1, 63, r2, r3, r4, r5]) - hV (keyB [1, 63, r2, r3, r4, r5]) + FzF zq [1, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk1_63 :
    ∀ r2, r2 < 64 → allowed (code3 1 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, 63, r2, r3, r4, r5]) - hH (keyL [1, 63, r2, r3, r4, r5]) +
      hV (keyT [1, 63, r2, r3, r4, r5]) - hV (keyB [1, 63, r2, r3, r4, r5]) + FzF zq [1, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB1_63 = true := by decide +kernel
  simp only [chkB1_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 1 satisfies the certificate inequality. -/
theorem chk1 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 1 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [1, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [1, r1, r2, r3, r4, r5]) - hH (keyL [1, r1, r2, r3, r4, r5]) +
      hV (keyT [1, r1, r2, r3, r4, r5]) - hV (keyB [1, r1, r2, r3, r4, r5]) + FzF zq [1, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk1_0
  · exact chk1_1
  · exact chk1_2
  · exact chk1_3
  · exact chk1_4
  · exact chk1_5
  · exact chk1_6
  · exact chk1_7
  · exact chk1_8
  · exact chk1_9
  · exact chk1_10
  · exact chk1_11
  · exact chk1_12
  · exact chk1_13
  · exact chk1_14
  · exact chk1_15
  · exact chk1_16
  · exact chk1_17
  · exact chk1_18
  · exact chk1_19
  · exact chk1_20
  · exact chk1_21
  · exact chk1_22
  · exact chk1_23
  · exact chk1_24
  · exact chk1_25
  · exact chk1_26
  · exact chk1_27
  · exact chk1_28
  · exact chk1_29
  · exact chk1_30
  · exact chk1_31
  · exact chk1_32
  · exact chk1_33
  · exact chk1_34
  · exact chk1_35
  · exact chk1_36
  · exact chk1_37
  · exact chk1_38
  · exact chk1_39
  · exact chk1_40
  · exact chk1_41
  · exact chk1_42
  · exact chk1_43
  · exact chk1_44
  · exact chk1_45
  · exact chk1_46
  · exact chk1_47
  · exact chk1_48
  · exact chk1_49
  · exact chk1_50
  · exact chk1_51
  · exact chk1_52
  · exact chk1_53
  · exact chk1_54
  · exact chk1_55
  · exact chk1_56
  · exact chk1_57
  · exact chk1_58
  · exact chk1_59
  · exact chk1_60
  · exact chk1_61
  · exact chk1_62
  · exact chk1_63

end ThinCoupled.Proto6
