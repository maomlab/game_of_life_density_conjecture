import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB48_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 0, r2, r3, r4, r5]) - hH (keyL [48, 0, r2, r3, r4, r5]) +
      hV (keyT [48, 0, r2, r3, r4, r5]) - hV (keyB [48, 0, r2, r3, r4, r5]) + FzF zq [48, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_0 :
    ∀ r2, r2 < 64 → allowed (code3 48 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 0, r2, r3, r4, r5]) - hH (keyL [48, 0, r2, r3, r4, r5]) +
      hV (keyT [48, 0, r2, r3, r4, r5]) - hV (keyB [48, 0, r2, r3, r4, r5]) + FzF zq [48, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_0 = true := by decide +kernel
  simp only [chkB48_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 1, r2, r3, r4, r5]) - hH (keyL [48, 1, r2, r3, r4, r5]) +
      hV (keyT [48, 1, r2, r3, r4, r5]) - hV (keyB [48, 1, r2, r3, r4, r5]) + FzF zq [48, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_1 :
    ∀ r2, r2 < 64 → allowed (code3 48 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 1, r2, r3, r4, r5]) - hH (keyL [48, 1, r2, r3, r4, r5]) +
      hV (keyT [48, 1, r2, r3, r4, r5]) - hV (keyB [48, 1, r2, r3, r4, r5]) + FzF zq [48, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_1 = true := by decide +kernel
  simp only [chkB48_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 2, r2, r3, r4, r5]) - hH (keyL [48, 2, r2, r3, r4, r5]) +
      hV (keyT [48, 2, r2, r3, r4, r5]) - hV (keyB [48, 2, r2, r3, r4, r5]) + FzF zq [48, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_2 :
    ∀ r2, r2 < 64 → allowed (code3 48 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 2, r2, r3, r4, r5]) - hH (keyL [48, 2, r2, r3, r4, r5]) +
      hV (keyT [48, 2, r2, r3, r4, r5]) - hV (keyB [48, 2, r2, r3, r4, r5]) + FzF zq [48, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_2 = true := by decide +kernel
  simp only [chkB48_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 3, r2, r3, r4, r5]) - hH (keyL [48, 3, r2, r3, r4, r5]) +
      hV (keyT [48, 3, r2, r3, r4, r5]) - hV (keyB [48, 3, r2, r3, r4, r5]) + FzF zq [48, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_3 :
    ∀ r2, r2 < 64 → allowed (code3 48 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 3, r2, r3, r4, r5]) - hH (keyL [48, 3, r2, r3, r4, r5]) +
      hV (keyT [48, 3, r2, r3, r4, r5]) - hV (keyB [48, 3, r2, r3, r4, r5]) + FzF zq [48, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_3 = true := by decide +kernel
  simp only [chkB48_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 4, r2, r3, r4, r5]) - hH (keyL [48, 4, r2, r3, r4, r5]) +
      hV (keyT [48, 4, r2, r3, r4, r5]) - hV (keyB [48, 4, r2, r3, r4, r5]) + FzF zq [48, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_4 :
    ∀ r2, r2 < 64 → allowed (code3 48 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 4, r2, r3, r4, r5]) - hH (keyL [48, 4, r2, r3, r4, r5]) +
      hV (keyT [48, 4, r2, r3, r4, r5]) - hV (keyB [48, 4, r2, r3, r4, r5]) + FzF zq [48, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_4 = true := by decide +kernel
  simp only [chkB48_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 5, r2, r3, r4, r5]) - hH (keyL [48, 5, r2, r3, r4, r5]) +
      hV (keyT [48, 5, r2, r3, r4, r5]) - hV (keyB [48, 5, r2, r3, r4, r5]) + FzF zq [48, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_5 :
    ∀ r2, r2 < 64 → allowed (code3 48 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 5, r2, r3, r4, r5]) - hH (keyL [48, 5, r2, r3, r4, r5]) +
      hV (keyT [48, 5, r2, r3, r4, r5]) - hV (keyB [48, 5, r2, r3, r4, r5]) + FzF zq [48, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_5 = true := by decide +kernel
  simp only [chkB48_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 6, r2, r3, r4, r5]) - hH (keyL [48, 6, r2, r3, r4, r5]) +
      hV (keyT [48, 6, r2, r3, r4, r5]) - hV (keyB [48, 6, r2, r3, r4, r5]) + FzF zq [48, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_6 :
    ∀ r2, r2 < 64 → allowed (code3 48 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 6, r2, r3, r4, r5]) - hH (keyL [48, 6, r2, r3, r4, r5]) +
      hV (keyT [48, 6, r2, r3, r4, r5]) - hV (keyB [48, 6, r2, r3, r4, r5]) + FzF zq [48, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_6 = true := by decide +kernel
  simp only [chkB48_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 7, r2, r3, r4, r5]) - hH (keyL [48, 7, r2, r3, r4, r5]) +
      hV (keyT [48, 7, r2, r3, r4, r5]) - hV (keyB [48, 7, r2, r3, r4, r5]) + FzF zq [48, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_7 :
    ∀ r2, r2 < 64 → allowed (code3 48 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 7, r2, r3, r4, r5]) - hH (keyL [48, 7, r2, r3, r4, r5]) +
      hV (keyT [48, 7, r2, r3, r4, r5]) - hV (keyB [48, 7, r2, r3, r4, r5]) + FzF zq [48, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_7 = true := by decide +kernel
  simp only [chkB48_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 8, r2, r3, r4, r5]) - hH (keyL [48, 8, r2, r3, r4, r5]) +
      hV (keyT [48, 8, r2, r3, r4, r5]) - hV (keyB [48, 8, r2, r3, r4, r5]) + FzF zq [48, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_8 :
    ∀ r2, r2 < 64 → allowed (code3 48 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 8, r2, r3, r4, r5]) - hH (keyL [48, 8, r2, r3, r4, r5]) +
      hV (keyT [48, 8, r2, r3, r4, r5]) - hV (keyB [48, 8, r2, r3, r4, r5]) + FzF zq [48, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_8 = true := by decide +kernel
  simp only [chkB48_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 9, r2, r3, r4, r5]) - hH (keyL [48, 9, r2, r3, r4, r5]) +
      hV (keyT [48, 9, r2, r3, r4, r5]) - hV (keyB [48, 9, r2, r3, r4, r5]) + FzF zq [48, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_9 :
    ∀ r2, r2 < 64 → allowed (code3 48 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 9, r2, r3, r4, r5]) - hH (keyL [48, 9, r2, r3, r4, r5]) +
      hV (keyT [48, 9, r2, r3, r4, r5]) - hV (keyB [48, 9, r2, r3, r4, r5]) + FzF zq [48, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_9 = true := by decide +kernel
  simp only [chkB48_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 10, r2, r3, r4, r5]) - hH (keyL [48, 10, r2, r3, r4, r5]) +
      hV (keyT [48, 10, r2, r3, r4, r5]) - hV (keyB [48, 10, r2, r3, r4, r5]) + FzF zq [48, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_10 :
    ∀ r2, r2 < 64 → allowed (code3 48 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 10, r2, r3, r4, r5]) - hH (keyL [48, 10, r2, r3, r4, r5]) +
      hV (keyT [48, 10, r2, r3, r4, r5]) - hV (keyB [48, 10, r2, r3, r4, r5]) + FzF zq [48, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_10 = true := by decide +kernel
  simp only [chkB48_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 11, r2, r3, r4, r5]) - hH (keyL [48, 11, r2, r3, r4, r5]) +
      hV (keyT [48, 11, r2, r3, r4, r5]) - hV (keyB [48, 11, r2, r3, r4, r5]) + FzF zq [48, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_11 :
    ∀ r2, r2 < 64 → allowed (code3 48 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 11, r2, r3, r4, r5]) - hH (keyL [48, 11, r2, r3, r4, r5]) +
      hV (keyT [48, 11, r2, r3, r4, r5]) - hV (keyB [48, 11, r2, r3, r4, r5]) + FzF zq [48, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_11 = true := by decide +kernel
  simp only [chkB48_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 12, r2, r3, r4, r5]) - hH (keyL [48, 12, r2, r3, r4, r5]) +
      hV (keyT [48, 12, r2, r3, r4, r5]) - hV (keyB [48, 12, r2, r3, r4, r5]) + FzF zq [48, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_12 :
    ∀ r2, r2 < 64 → allowed (code3 48 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 12, r2, r3, r4, r5]) - hH (keyL [48, 12, r2, r3, r4, r5]) +
      hV (keyT [48, 12, r2, r3, r4, r5]) - hV (keyB [48, 12, r2, r3, r4, r5]) + FzF zq [48, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_12 = true := by decide +kernel
  simp only [chkB48_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 13, r2, r3, r4, r5]) - hH (keyL [48, 13, r2, r3, r4, r5]) +
      hV (keyT [48, 13, r2, r3, r4, r5]) - hV (keyB [48, 13, r2, r3, r4, r5]) + FzF zq [48, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_13 :
    ∀ r2, r2 < 64 → allowed (code3 48 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 13, r2, r3, r4, r5]) - hH (keyL [48, 13, r2, r3, r4, r5]) +
      hV (keyT [48, 13, r2, r3, r4, r5]) - hV (keyB [48, 13, r2, r3, r4, r5]) + FzF zq [48, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_13 = true := by decide +kernel
  simp only [chkB48_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 14, r2, r3, r4, r5]) - hH (keyL [48, 14, r2, r3, r4, r5]) +
      hV (keyT [48, 14, r2, r3, r4, r5]) - hV (keyB [48, 14, r2, r3, r4, r5]) + FzF zq [48, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_14 :
    ∀ r2, r2 < 64 → allowed (code3 48 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 14, r2, r3, r4, r5]) - hH (keyL [48, 14, r2, r3, r4, r5]) +
      hV (keyT [48, 14, r2, r3, r4, r5]) - hV (keyB [48, 14, r2, r3, r4, r5]) + FzF zq [48, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_14 = true := by decide +kernel
  simp only [chkB48_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 15, r2, r3, r4, r5]) - hH (keyL [48, 15, r2, r3, r4, r5]) +
      hV (keyT [48, 15, r2, r3, r4, r5]) - hV (keyB [48, 15, r2, r3, r4, r5]) + FzF zq [48, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_15 :
    ∀ r2, r2 < 64 → allowed (code3 48 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 15, r2, r3, r4, r5]) - hH (keyL [48, 15, r2, r3, r4, r5]) +
      hV (keyT [48, 15, r2, r3, r4, r5]) - hV (keyB [48, 15, r2, r3, r4, r5]) + FzF zq [48, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_15 = true := by decide +kernel
  simp only [chkB48_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 16, r2, r3, r4, r5]) - hH (keyL [48, 16, r2, r3, r4, r5]) +
      hV (keyT [48, 16, r2, r3, r4, r5]) - hV (keyB [48, 16, r2, r3, r4, r5]) + FzF zq [48, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_16 :
    ∀ r2, r2 < 64 → allowed (code3 48 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 16, r2, r3, r4, r5]) - hH (keyL [48, 16, r2, r3, r4, r5]) +
      hV (keyT [48, 16, r2, r3, r4, r5]) - hV (keyB [48, 16, r2, r3, r4, r5]) + FzF zq [48, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_16 = true := by decide +kernel
  simp only [chkB48_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 17, r2, r3, r4, r5]) - hH (keyL [48, 17, r2, r3, r4, r5]) +
      hV (keyT [48, 17, r2, r3, r4, r5]) - hV (keyB [48, 17, r2, r3, r4, r5]) + FzF zq [48, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_17 :
    ∀ r2, r2 < 64 → allowed (code3 48 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 17, r2, r3, r4, r5]) - hH (keyL [48, 17, r2, r3, r4, r5]) +
      hV (keyT [48, 17, r2, r3, r4, r5]) - hV (keyB [48, 17, r2, r3, r4, r5]) + FzF zq [48, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_17 = true := by decide +kernel
  simp only [chkB48_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 18, r2, r3, r4, r5]) - hH (keyL [48, 18, r2, r3, r4, r5]) +
      hV (keyT [48, 18, r2, r3, r4, r5]) - hV (keyB [48, 18, r2, r3, r4, r5]) + FzF zq [48, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_18 :
    ∀ r2, r2 < 64 → allowed (code3 48 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 18, r2, r3, r4, r5]) - hH (keyL [48, 18, r2, r3, r4, r5]) +
      hV (keyT [48, 18, r2, r3, r4, r5]) - hV (keyB [48, 18, r2, r3, r4, r5]) + FzF zq [48, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_18 = true := by decide +kernel
  simp only [chkB48_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 19, r2, r3, r4, r5]) - hH (keyL [48, 19, r2, r3, r4, r5]) +
      hV (keyT [48, 19, r2, r3, r4, r5]) - hV (keyB [48, 19, r2, r3, r4, r5]) + FzF zq [48, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_19 :
    ∀ r2, r2 < 64 → allowed (code3 48 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 19, r2, r3, r4, r5]) - hH (keyL [48, 19, r2, r3, r4, r5]) +
      hV (keyT [48, 19, r2, r3, r4, r5]) - hV (keyB [48, 19, r2, r3, r4, r5]) + FzF zq [48, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_19 = true := by decide +kernel
  simp only [chkB48_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 20, r2, r3, r4, r5]) - hH (keyL [48, 20, r2, r3, r4, r5]) +
      hV (keyT [48, 20, r2, r3, r4, r5]) - hV (keyB [48, 20, r2, r3, r4, r5]) + FzF zq [48, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_20 :
    ∀ r2, r2 < 64 → allowed (code3 48 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 20, r2, r3, r4, r5]) - hH (keyL [48, 20, r2, r3, r4, r5]) +
      hV (keyT [48, 20, r2, r3, r4, r5]) - hV (keyB [48, 20, r2, r3, r4, r5]) + FzF zq [48, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_20 = true := by decide +kernel
  simp only [chkB48_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 21, r2, r3, r4, r5]) - hH (keyL [48, 21, r2, r3, r4, r5]) +
      hV (keyT [48, 21, r2, r3, r4, r5]) - hV (keyB [48, 21, r2, r3, r4, r5]) + FzF zq [48, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_21 :
    ∀ r2, r2 < 64 → allowed (code3 48 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 21, r2, r3, r4, r5]) - hH (keyL [48, 21, r2, r3, r4, r5]) +
      hV (keyT [48, 21, r2, r3, r4, r5]) - hV (keyB [48, 21, r2, r3, r4, r5]) + FzF zq [48, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_21 = true := by decide +kernel
  simp only [chkB48_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 22, r2, r3, r4, r5]) - hH (keyL [48, 22, r2, r3, r4, r5]) +
      hV (keyT [48, 22, r2, r3, r4, r5]) - hV (keyB [48, 22, r2, r3, r4, r5]) + FzF zq [48, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_22 :
    ∀ r2, r2 < 64 → allowed (code3 48 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 22, r2, r3, r4, r5]) - hH (keyL [48, 22, r2, r3, r4, r5]) +
      hV (keyT [48, 22, r2, r3, r4, r5]) - hV (keyB [48, 22, r2, r3, r4, r5]) + FzF zq [48, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_22 = true := by decide +kernel
  simp only [chkB48_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 23, r2, r3, r4, r5]) - hH (keyL [48, 23, r2, r3, r4, r5]) +
      hV (keyT [48, 23, r2, r3, r4, r5]) - hV (keyB [48, 23, r2, r3, r4, r5]) + FzF zq [48, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_23 :
    ∀ r2, r2 < 64 → allowed (code3 48 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 23, r2, r3, r4, r5]) - hH (keyL [48, 23, r2, r3, r4, r5]) +
      hV (keyT [48, 23, r2, r3, r4, r5]) - hV (keyB [48, 23, r2, r3, r4, r5]) + FzF zq [48, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_23 = true := by decide +kernel
  simp only [chkB48_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 24, r2, r3, r4, r5]) - hH (keyL [48, 24, r2, r3, r4, r5]) +
      hV (keyT [48, 24, r2, r3, r4, r5]) - hV (keyB [48, 24, r2, r3, r4, r5]) + FzF zq [48, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_24 :
    ∀ r2, r2 < 64 → allowed (code3 48 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 24, r2, r3, r4, r5]) - hH (keyL [48, 24, r2, r3, r4, r5]) +
      hV (keyT [48, 24, r2, r3, r4, r5]) - hV (keyB [48, 24, r2, r3, r4, r5]) + FzF zq [48, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_24 = true := by decide +kernel
  simp only [chkB48_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 25, r2, r3, r4, r5]) - hH (keyL [48, 25, r2, r3, r4, r5]) +
      hV (keyT [48, 25, r2, r3, r4, r5]) - hV (keyB [48, 25, r2, r3, r4, r5]) + FzF zq [48, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_25 :
    ∀ r2, r2 < 64 → allowed (code3 48 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 25, r2, r3, r4, r5]) - hH (keyL [48, 25, r2, r3, r4, r5]) +
      hV (keyT [48, 25, r2, r3, r4, r5]) - hV (keyB [48, 25, r2, r3, r4, r5]) + FzF zq [48, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_25 = true := by decide +kernel
  simp only [chkB48_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 26, r2, r3, r4, r5]) - hH (keyL [48, 26, r2, r3, r4, r5]) +
      hV (keyT [48, 26, r2, r3, r4, r5]) - hV (keyB [48, 26, r2, r3, r4, r5]) + FzF zq [48, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_26 :
    ∀ r2, r2 < 64 → allowed (code3 48 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 26, r2, r3, r4, r5]) - hH (keyL [48, 26, r2, r3, r4, r5]) +
      hV (keyT [48, 26, r2, r3, r4, r5]) - hV (keyB [48, 26, r2, r3, r4, r5]) + FzF zq [48, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_26 = true := by decide +kernel
  simp only [chkB48_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 27, r2, r3, r4, r5]) - hH (keyL [48, 27, r2, r3, r4, r5]) +
      hV (keyT [48, 27, r2, r3, r4, r5]) - hV (keyB [48, 27, r2, r3, r4, r5]) + FzF zq [48, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_27 :
    ∀ r2, r2 < 64 → allowed (code3 48 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 27, r2, r3, r4, r5]) - hH (keyL [48, 27, r2, r3, r4, r5]) +
      hV (keyT [48, 27, r2, r3, r4, r5]) - hV (keyB [48, 27, r2, r3, r4, r5]) + FzF zq [48, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_27 = true := by decide +kernel
  simp only [chkB48_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 28, r2, r3, r4, r5]) - hH (keyL [48, 28, r2, r3, r4, r5]) +
      hV (keyT [48, 28, r2, r3, r4, r5]) - hV (keyB [48, 28, r2, r3, r4, r5]) + FzF zq [48, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_28 :
    ∀ r2, r2 < 64 → allowed (code3 48 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 28, r2, r3, r4, r5]) - hH (keyL [48, 28, r2, r3, r4, r5]) +
      hV (keyT [48, 28, r2, r3, r4, r5]) - hV (keyB [48, 28, r2, r3, r4, r5]) + FzF zq [48, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_28 = true := by decide +kernel
  simp only [chkB48_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 29, r2, r3, r4, r5]) - hH (keyL [48, 29, r2, r3, r4, r5]) +
      hV (keyT [48, 29, r2, r3, r4, r5]) - hV (keyB [48, 29, r2, r3, r4, r5]) + FzF zq [48, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_29 :
    ∀ r2, r2 < 64 → allowed (code3 48 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 29, r2, r3, r4, r5]) - hH (keyL [48, 29, r2, r3, r4, r5]) +
      hV (keyT [48, 29, r2, r3, r4, r5]) - hV (keyB [48, 29, r2, r3, r4, r5]) + FzF zq [48, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_29 = true := by decide +kernel
  simp only [chkB48_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 30, r2, r3, r4, r5]) - hH (keyL [48, 30, r2, r3, r4, r5]) +
      hV (keyT [48, 30, r2, r3, r4, r5]) - hV (keyB [48, 30, r2, r3, r4, r5]) + FzF zq [48, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_30 :
    ∀ r2, r2 < 64 → allowed (code3 48 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 30, r2, r3, r4, r5]) - hH (keyL [48, 30, r2, r3, r4, r5]) +
      hV (keyT [48, 30, r2, r3, r4, r5]) - hV (keyB [48, 30, r2, r3, r4, r5]) + FzF zq [48, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_30 = true := by decide +kernel
  simp only [chkB48_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 31, r2, r3, r4, r5]) - hH (keyL [48, 31, r2, r3, r4, r5]) +
      hV (keyT [48, 31, r2, r3, r4, r5]) - hV (keyB [48, 31, r2, r3, r4, r5]) + FzF zq [48, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_31 :
    ∀ r2, r2 < 64 → allowed (code3 48 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 31, r2, r3, r4, r5]) - hH (keyL [48, 31, r2, r3, r4, r5]) +
      hV (keyT [48, 31, r2, r3, r4, r5]) - hV (keyB [48, 31, r2, r3, r4, r5]) + FzF zq [48, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_31 = true := by decide +kernel
  simp only [chkB48_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 32, r2, r3, r4, r5]) - hH (keyL [48, 32, r2, r3, r4, r5]) +
      hV (keyT [48, 32, r2, r3, r4, r5]) - hV (keyB [48, 32, r2, r3, r4, r5]) + FzF zq [48, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_32 :
    ∀ r2, r2 < 64 → allowed (code3 48 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 32, r2, r3, r4, r5]) - hH (keyL [48, 32, r2, r3, r4, r5]) +
      hV (keyT [48, 32, r2, r3, r4, r5]) - hV (keyB [48, 32, r2, r3, r4, r5]) + FzF zq [48, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_32 = true := by decide +kernel
  simp only [chkB48_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 33, r2, r3, r4, r5]) - hH (keyL [48, 33, r2, r3, r4, r5]) +
      hV (keyT [48, 33, r2, r3, r4, r5]) - hV (keyB [48, 33, r2, r3, r4, r5]) + FzF zq [48, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_33 :
    ∀ r2, r2 < 64 → allowed (code3 48 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 33, r2, r3, r4, r5]) - hH (keyL [48, 33, r2, r3, r4, r5]) +
      hV (keyT [48, 33, r2, r3, r4, r5]) - hV (keyB [48, 33, r2, r3, r4, r5]) + FzF zq [48, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_33 = true := by decide +kernel
  simp only [chkB48_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 34, r2, r3, r4, r5]) - hH (keyL [48, 34, r2, r3, r4, r5]) +
      hV (keyT [48, 34, r2, r3, r4, r5]) - hV (keyB [48, 34, r2, r3, r4, r5]) + FzF zq [48, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_34 :
    ∀ r2, r2 < 64 → allowed (code3 48 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 34, r2, r3, r4, r5]) - hH (keyL [48, 34, r2, r3, r4, r5]) +
      hV (keyT [48, 34, r2, r3, r4, r5]) - hV (keyB [48, 34, r2, r3, r4, r5]) + FzF zq [48, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_34 = true := by decide +kernel
  simp only [chkB48_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 35, r2, r3, r4, r5]) - hH (keyL [48, 35, r2, r3, r4, r5]) +
      hV (keyT [48, 35, r2, r3, r4, r5]) - hV (keyB [48, 35, r2, r3, r4, r5]) + FzF zq [48, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_35 :
    ∀ r2, r2 < 64 → allowed (code3 48 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 35, r2, r3, r4, r5]) - hH (keyL [48, 35, r2, r3, r4, r5]) +
      hV (keyT [48, 35, r2, r3, r4, r5]) - hV (keyB [48, 35, r2, r3, r4, r5]) + FzF zq [48, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_35 = true := by decide +kernel
  simp only [chkB48_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 36, r2, r3, r4, r5]) - hH (keyL [48, 36, r2, r3, r4, r5]) +
      hV (keyT [48, 36, r2, r3, r4, r5]) - hV (keyB [48, 36, r2, r3, r4, r5]) + FzF zq [48, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_36 :
    ∀ r2, r2 < 64 → allowed (code3 48 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 36, r2, r3, r4, r5]) - hH (keyL [48, 36, r2, r3, r4, r5]) +
      hV (keyT [48, 36, r2, r3, r4, r5]) - hV (keyB [48, 36, r2, r3, r4, r5]) + FzF zq [48, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_36 = true := by decide +kernel
  simp only [chkB48_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 37, r2, r3, r4, r5]) - hH (keyL [48, 37, r2, r3, r4, r5]) +
      hV (keyT [48, 37, r2, r3, r4, r5]) - hV (keyB [48, 37, r2, r3, r4, r5]) + FzF zq [48, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_37 :
    ∀ r2, r2 < 64 → allowed (code3 48 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 37, r2, r3, r4, r5]) - hH (keyL [48, 37, r2, r3, r4, r5]) +
      hV (keyT [48, 37, r2, r3, r4, r5]) - hV (keyB [48, 37, r2, r3, r4, r5]) + FzF zq [48, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_37 = true := by decide +kernel
  simp only [chkB48_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 38, r2, r3, r4, r5]) - hH (keyL [48, 38, r2, r3, r4, r5]) +
      hV (keyT [48, 38, r2, r3, r4, r5]) - hV (keyB [48, 38, r2, r3, r4, r5]) + FzF zq [48, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_38 :
    ∀ r2, r2 < 64 → allowed (code3 48 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 38, r2, r3, r4, r5]) - hH (keyL [48, 38, r2, r3, r4, r5]) +
      hV (keyT [48, 38, r2, r3, r4, r5]) - hV (keyB [48, 38, r2, r3, r4, r5]) + FzF zq [48, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_38 = true := by decide +kernel
  simp only [chkB48_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 39, r2, r3, r4, r5]) - hH (keyL [48, 39, r2, r3, r4, r5]) +
      hV (keyT [48, 39, r2, r3, r4, r5]) - hV (keyB [48, 39, r2, r3, r4, r5]) + FzF zq [48, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_39 :
    ∀ r2, r2 < 64 → allowed (code3 48 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 39, r2, r3, r4, r5]) - hH (keyL [48, 39, r2, r3, r4, r5]) +
      hV (keyT [48, 39, r2, r3, r4, r5]) - hV (keyB [48, 39, r2, r3, r4, r5]) + FzF zq [48, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_39 = true := by decide +kernel
  simp only [chkB48_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 40, r2, r3, r4, r5]) - hH (keyL [48, 40, r2, r3, r4, r5]) +
      hV (keyT [48, 40, r2, r3, r4, r5]) - hV (keyB [48, 40, r2, r3, r4, r5]) + FzF zq [48, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_40 :
    ∀ r2, r2 < 64 → allowed (code3 48 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 40, r2, r3, r4, r5]) - hH (keyL [48, 40, r2, r3, r4, r5]) +
      hV (keyT [48, 40, r2, r3, r4, r5]) - hV (keyB [48, 40, r2, r3, r4, r5]) + FzF zq [48, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_40 = true := by decide +kernel
  simp only [chkB48_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 41, r2, r3, r4, r5]) - hH (keyL [48, 41, r2, r3, r4, r5]) +
      hV (keyT [48, 41, r2, r3, r4, r5]) - hV (keyB [48, 41, r2, r3, r4, r5]) + FzF zq [48, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_41 :
    ∀ r2, r2 < 64 → allowed (code3 48 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 41, r2, r3, r4, r5]) - hH (keyL [48, 41, r2, r3, r4, r5]) +
      hV (keyT [48, 41, r2, r3, r4, r5]) - hV (keyB [48, 41, r2, r3, r4, r5]) + FzF zq [48, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_41 = true := by decide +kernel
  simp only [chkB48_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 42, r2, r3, r4, r5]) - hH (keyL [48, 42, r2, r3, r4, r5]) +
      hV (keyT [48, 42, r2, r3, r4, r5]) - hV (keyB [48, 42, r2, r3, r4, r5]) + FzF zq [48, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_42 :
    ∀ r2, r2 < 64 → allowed (code3 48 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 42, r2, r3, r4, r5]) - hH (keyL [48, 42, r2, r3, r4, r5]) +
      hV (keyT [48, 42, r2, r3, r4, r5]) - hV (keyB [48, 42, r2, r3, r4, r5]) + FzF zq [48, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_42 = true := by decide +kernel
  simp only [chkB48_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 43, r2, r3, r4, r5]) - hH (keyL [48, 43, r2, r3, r4, r5]) +
      hV (keyT [48, 43, r2, r3, r4, r5]) - hV (keyB [48, 43, r2, r3, r4, r5]) + FzF zq [48, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_43 :
    ∀ r2, r2 < 64 → allowed (code3 48 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 43, r2, r3, r4, r5]) - hH (keyL [48, 43, r2, r3, r4, r5]) +
      hV (keyT [48, 43, r2, r3, r4, r5]) - hV (keyB [48, 43, r2, r3, r4, r5]) + FzF zq [48, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_43 = true := by decide +kernel
  simp only [chkB48_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 44, r2, r3, r4, r5]) - hH (keyL [48, 44, r2, r3, r4, r5]) +
      hV (keyT [48, 44, r2, r3, r4, r5]) - hV (keyB [48, 44, r2, r3, r4, r5]) + FzF zq [48, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_44 :
    ∀ r2, r2 < 64 → allowed (code3 48 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 44, r2, r3, r4, r5]) - hH (keyL [48, 44, r2, r3, r4, r5]) +
      hV (keyT [48, 44, r2, r3, r4, r5]) - hV (keyB [48, 44, r2, r3, r4, r5]) + FzF zq [48, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_44 = true := by decide +kernel
  simp only [chkB48_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 45, r2, r3, r4, r5]) - hH (keyL [48, 45, r2, r3, r4, r5]) +
      hV (keyT [48, 45, r2, r3, r4, r5]) - hV (keyB [48, 45, r2, r3, r4, r5]) + FzF zq [48, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_45 :
    ∀ r2, r2 < 64 → allowed (code3 48 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 45, r2, r3, r4, r5]) - hH (keyL [48, 45, r2, r3, r4, r5]) +
      hV (keyT [48, 45, r2, r3, r4, r5]) - hV (keyB [48, 45, r2, r3, r4, r5]) + FzF zq [48, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_45 = true := by decide +kernel
  simp only [chkB48_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 46, r2, r3, r4, r5]) - hH (keyL [48, 46, r2, r3, r4, r5]) +
      hV (keyT [48, 46, r2, r3, r4, r5]) - hV (keyB [48, 46, r2, r3, r4, r5]) + FzF zq [48, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_46 :
    ∀ r2, r2 < 64 → allowed (code3 48 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 46, r2, r3, r4, r5]) - hH (keyL [48, 46, r2, r3, r4, r5]) +
      hV (keyT [48, 46, r2, r3, r4, r5]) - hV (keyB [48, 46, r2, r3, r4, r5]) + FzF zq [48, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_46 = true := by decide +kernel
  simp only [chkB48_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 47, r2, r3, r4, r5]) - hH (keyL [48, 47, r2, r3, r4, r5]) +
      hV (keyT [48, 47, r2, r3, r4, r5]) - hV (keyB [48, 47, r2, r3, r4, r5]) + FzF zq [48, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_47 :
    ∀ r2, r2 < 64 → allowed (code3 48 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 47, r2, r3, r4, r5]) - hH (keyL [48, 47, r2, r3, r4, r5]) +
      hV (keyT [48, 47, r2, r3, r4, r5]) - hV (keyB [48, 47, r2, r3, r4, r5]) + FzF zq [48, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_47 = true := by decide +kernel
  simp only [chkB48_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 48, r2, r3, r4, r5]) - hH (keyL [48, 48, r2, r3, r4, r5]) +
      hV (keyT [48, 48, r2, r3, r4, r5]) - hV (keyB [48, 48, r2, r3, r4, r5]) + FzF zq [48, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_48 :
    ∀ r2, r2 < 64 → allowed (code3 48 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 48, r2, r3, r4, r5]) - hH (keyL [48, 48, r2, r3, r4, r5]) +
      hV (keyT [48, 48, r2, r3, r4, r5]) - hV (keyB [48, 48, r2, r3, r4, r5]) + FzF zq [48, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_48 = true := by decide +kernel
  simp only [chkB48_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 49, r2, r3, r4, r5]) - hH (keyL [48, 49, r2, r3, r4, r5]) +
      hV (keyT [48, 49, r2, r3, r4, r5]) - hV (keyB [48, 49, r2, r3, r4, r5]) + FzF zq [48, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_49 :
    ∀ r2, r2 < 64 → allowed (code3 48 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 49, r2, r3, r4, r5]) - hH (keyL [48, 49, r2, r3, r4, r5]) +
      hV (keyT [48, 49, r2, r3, r4, r5]) - hV (keyB [48, 49, r2, r3, r4, r5]) + FzF zq [48, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_49 = true := by decide +kernel
  simp only [chkB48_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 50, r2, r3, r4, r5]) - hH (keyL [48, 50, r2, r3, r4, r5]) +
      hV (keyT [48, 50, r2, r3, r4, r5]) - hV (keyB [48, 50, r2, r3, r4, r5]) + FzF zq [48, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_50 :
    ∀ r2, r2 < 64 → allowed (code3 48 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 50, r2, r3, r4, r5]) - hH (keyL [48, 50, r2, r3, r4, r5]) +
      hV (keyT [48, 50, r2, r3, r4, r5]) - hV (keyB [48, 50, r2, r3, r4, r5]) + FzF zq [48, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_50 = true := by decide +kernel
  simp only [chkB48_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 51, r2, r3, r4, r5]) - hH (keyL [48, 51, r2, r3, r4, r5]) +
      hV (keyT [48, 51, r2, r3, r4, r5]) - hV (keyB [48, 51, r2, r3, r4, r5]) + FzF zq [48, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_51 :
    ∀ r2, r2 < 64 → allowed (code3 48 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 51, r2, r3, r4, r5]) - hH (keyL [48, 51, r2, r3, r4, r5]) +
      hV (keyT [48, 51, r2, r3, r4, r5]) - hV (keyB [48, 51, r2, r3, r4, r5]) + FzF zq [48, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_51 = true := by decide +kernel
  simp only [chkB48_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 52, r2, r3, r4, r5]) - hH (keyL [48, 52, r2, r3, r4, r5]) +
      hV (keyT [48, 52, r2, r3, r4, r5]) - hV (keyB [48, 52, r2, r3, r4, r5]) + FzF zq [48, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_52 :
    ∀ r2, r2 < 64 → allowed (code3 48 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 52, r2, r3, r4, r5]) - hH (keyL [48, 52, r2, r3, r4, r5]) +
      hV (keyT [48, 52, r2, r3, r4, r5]) - hV (keyB [48, 52, r2, r3, r4, r5]) + FzF zq [48, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_52 = true := by decide +kernel
  simp only [chkB48_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 53, r2, r3, r4, r5]) - hH (keyL [48, 53, r2, r3, r4, r5]) +
      hV (keyT [48, 53, r2, r3, r4, r5]) - hV (keyB [48, 53, r2, r3, r4, r5]) + FzF zq [48, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_53 :
    ∀ r2, r2 < 64 → allowed (code3 48 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 53, r2, r3, r4, r5]) - hH (keyL [48, 53, r2, r3, r4, r5]) +
      hV (keyT [48, 53, r2, r3, r4, r5]) - hV (keyB [48, 53, r2, r3, r4, r5]) + FzF zq [48, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_53 = true := by decide +kernel
  simp only [chkB48_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 54, r2, r3, r4, r5]) - hH (keyL [48, 54, r2, r3, r4, r5]) +
      hV (keyT [48, 54, r2, r3, r4, r5]) - hV (keyB [48, 54, r2, r3, r4, r5]) + FzF zq [48, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_54 :
    ∀ r2, r2 < 64 → allowed (code3 48 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 54, r2, r3, r4, r5]) - hH (keyL [48, 54, r2, r3, r4, r5]) +
      hV (keyT [48, 54, r2, r3, r4, r5]) - hV (keyB [48, 54, r2, r3, r4, r5]) + FzF zq [48, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_54 = true := by decide +kernel
  simp only [chkB48_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 55, r2, r3, r4, r5]) - hH (keyL [48, 55, r2, r3, r4, r5]) +
      hV (keyT [48, 55, r2, r3, r4, r5]) - hV (keyB [48, 55, r2, r3, r4, r5]) + FzF zq [48, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_55 :
    ∀ r2, r2 < 64 → allowed (code3 48 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 55, r2, r3, r4, r5]) - hH (keyL [48, 55, r2, r3, r4, r5]) +
      hV (keyT [48, 55, r2, r3, r4, r5]) - hV (keyB [48, 55, r2, r3, r4, r5]) + FzF zq [48, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_55 = true := by decide +kernel
  simp only [chkB48_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 56, r2, r3, r4, r5]) - hH (keyL [48, 56, r2, r3, r4, r5]) +
      hV (keyT [48, 56, r2, r3, r4, r5]) - hV (keyB [48, 56, r2, r3, r4, r5]) + FzF zq [48, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_56 :
    ∀ r2, r2 < 64 → allowed (code3 48 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 56, r2, r3, r4, r5]) - hH (keyL [48, 56, r2, r3, r4, r5]) +
      hV (keyT [48, 56, r2, r3, r4, r5]) - hV (keyB [48, 56, r2, r3, r4, r5]) + FzF zq [48, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_56 = true := by decide +kernel
  simp only [chkB48_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 57, r2, r3, r4, r5]) - hH (keyL [48, 57, r2, r3, r4, r5]) +
      hV (keyT [48, 57, r2, r3, r4, r5]) - hV (keyB [48, 57, r2, r3, r4, r5]) + FzF zq [48, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_57 :
    ∀ r2, r2 < 64 → allowed (code3 48 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 57, r2, r3, r4, r5]) - hH (keyL [48, 57, r2, r3, r4, r5]) +
      hV (keyT [48, 57, r2, r3, r4, r5]) - hV (keyB [48, 57, r2, r3, r4, r5]) + FzF zq [48, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_57 = true := by decide +kernel
  simp only [chkB48_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 58, r2, r3, r4, r5]) - hH (keyL [48, 58, r2, r3, r4, r5]) +
      hV (keyT [48, 58, r2, r3, r4, r5]) - hV (keyB [48, 58, r2, r3, r4, r5]) + FzF zq [48, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_58 :
    ∀ r2, r2 < 64 → allowed (code3 48 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 58, r2, r3, r4, r5]) - hH (keyL [48, 58, r2, r3, r4, r5]) +
      hV (keyT [48, 58, r2, r3, r4, r5]) - hV (keyB [48, 58, r2, r3, r4, r5]) + FzF zq [48, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_58 = true := by decide +kernel
  simp only [chkB48_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 59, r2, r3, r4, r5]) - hH (keyL [48, 59, r2, r3, r4, r5]) +
      hV (keyT [48, 59, r2, r3, r4, r5]) - hV (keyB [48, 59, r2, r3, r4, r5]) + FzF zq [48, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_59 :
    ∀ r2, r2 < 64 → allowed (code3 48 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 59, r2, r3, r4, r5]) - hH (keyL [48, 59, r2, r3, r4, r5]) +
      hV (keyT [48, 59, r2, r3, r4, r5]) - hV (keyB [48, 59, r2, r3, r4, r5]) + FzF zq [48, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_59 = true := by decide +kernel
  simp only [chkB48_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 60, r2, r3, r4, r5]) - hH (keyL [48, 60, r2, r3, r4, r5]) +
      hV (keyT [48, 60, r2, r3, r4, r5]) - hV (keyB [48, 60, r2, r3, r4, r5]) + FzF zq [48, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_60 :
    ∀ r2, r2 < 64 → allowed (code3 48 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 60, r2, r3, r4, r5]) - hH (keyL [48, 60, r2, r3, r4, r5]) +
      hV (keyT [48, 60, r2, r3, r4, r5]) - hV (keyB [48, 60, r2, r3, r4, r5]) + FzF zq [48, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_60 = true := by decide +kernel
  simp only [chkB48_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 61, r2, r3, r4, r5]) - hH (keyL [48, 61, r2, r3, r4, r5]) +
      hV (keyT [48, 61, r2, r3, r4, r5]) - hV (keyB [48, 61, r2, r3, r4, r5]) + FzF zq [48, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_61 :
    ∀ r2, r2 < 64 → allowed (code3 48 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 61, r2, r3, r4, r5]) - hH (keyL [48, 61, r2, r3, r4, r5]) +
      hV (keyT [48, 61, r2, r3, r4, r5]) - hV (keyB [48, 61, r2, r3, r4, r5]) + FzF zq [48, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_61 = true := by decide +kernel
  simp only [chkB48_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 62, r2, r3, r4, r5]) - hH (keyL [48, 62, r2, r3, r4, r5]) +
      hV (keyT [48, 62, r2, r3, r4, r5]) - hV (keyB [48, 62, r2, r3, r4, r5]) + FzF zq [48, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_62 :
    ∀ r2, r2 < 64 → allowed (code3 48 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 62, r2, r3, r4, r5]) - hH (keyL [48, 62, r2, r3, r4, r5]) +
      hV (keyT [48, 62, r2, r3, r4, r5]) - hV (keyB [48, 62, r2, r3, r4, r5]) + FzF zq [48, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_62 = true := by decide +kernel
  simp only [chkB48_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB48_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 48 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [48, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 63, r2, r3, r4, r5]) - hH (keyL [48, 63, r2, r3, r4, r5]) +
      hV (keyT [48, 63, r2, r3, r4, r5]) - hV (keyB [48, 63, r2, r3, r4, r5]) + FzF zq [48, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk48_63 :
    ∀ r2, r2 < 64 → allowed (code3 48 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, 63, r2, r3, r4, r5]) - hH (keyL [48, 63, r2, r3, r4, r5]) +
      hV (keyT [48, 63, r2, r3, r4, r5]) - hV (keyB [48, 63, r2, r3, r4, r5]) + FzF zq [48, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB48_63 = true := by decide +kernel
  simp only [chkB48_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 48 satisfies the certificate inequality. -/
theorem chk48 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 48 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [48, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [48, r1, r2, r3, r4, r5]) - hH (keyL [48, r1, r2, r3, r4, r5]) +
      hV (keyT [48, r1, r2, r3, r4, r5]) - hV (keyB [48, r1, r2, r3, r4, r5]) + FzF zq [48, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk48_0
  · exact chk48_1
  · exact chk48_2
  · exact chk48_3
  · exact chk48_4
  · exact chk48_5
  · exact chk48_6
  · exact chk48_7
  · exact chk48_8
  · exact chk48_9
  · exact chk48_10
  · exact chk48_11
  · exact chk48_12
  · exact chk48_13
  · exact chk48_14
  · exact chk48_15
  · exact chk48_16
  · exact chk48_17
  · exact chk48_18
  · exact chk48_19
  · exact chk48_20
  · exact chk48_21
  · exact chk48_22
  · exact chk48_23
  · exact chk48_24
  · exact chk48_25
  · exact chk48_26
  · exact chk48_27
  · exact chk48_28
  · exact chk48_29
  · exact chk48_30
  · exact chk48_31
  · exact chk48_32
  · exact chk48_33
  · exact chk48_34
  · exact chk48_35
  · exact chk48_36
  · exact chk48_37
  · exact chk48_38
  · exact chk48_39
  · exact chk48_40
  · exact chk48_41
  · exact chk48_42
  · exact chk48_43
  · exact chk48_44
  · exact chk48_45
  · exact chk48_46
  · exact chk48_47
  · exact chk48_48
  · exact chk48_49
  · exact chk48_50
  · exact chk48_51
  · exact chk48_52
  · exact chk48_53
  · exact chk48_54
  · exact chk48_55
  · exact chk48_56
  · exact chk48_57
  · exact chk48_58
  · exact chk48_59
  · exact chk48_60
  · exact chk48_61
  · exact chk48_62
  · exact chk48_63

end ThinCoupled.Proto6
