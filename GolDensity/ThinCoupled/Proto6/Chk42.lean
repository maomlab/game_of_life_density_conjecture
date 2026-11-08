import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB42_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 0, r2, r3, r4, r5]) - hH (keyL [42, 0, r2, r3, r4, r5]) +
      hV (keyT [42, 0, r2, r3, r4, r5]) - hV (keyB [42, 0, r2, r3, r4, r5]) + FzF zq [42, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_0 :
    ∀ r2, r2 < 64 → allowed (code3 42 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 0, r2, r3, r4, r5]) - hH (keyL [42, 0, r2, r3, r4, r5]) +
      hV (keyT [42, 0, r2, r3, r4, r5]) - hV (keyB [42, 0, r2, r3, r4, r5]) + FzF zq [42, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_0 = true := by decide +kernel
  simp only [chkB42_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 1, r2, r3, r4, r5]) - hH (keyL [42, 1, r2, r3, r4, r5]) +
      hV (keyT [42, 1, r2, r3, r4, r5]) - hV (keyB [42, 1, r2, r3, r4, r5]) + FzF zq [42, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_1 :
    ∀ r2, r2 < 64 → allowed (code3 42 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 1, r2, r3, r4, r5]) - hH (keyL [42, 1, r2, r3, r4, r5]) +
      hV (keyT [42, 1, r2, r3, r4, r5]) - hV (keyB [42, 1, r2, r3, r4, r5]) + FzF zq [42, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_1 = true := by decide +kernel
  simp only [chkB42_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 2, r2, r3, r4, r5]) - hH (keyL [42, 2, r2, r3, r4, r5]) +
      hV (keyT [42, 2, r2, r3, r4, r5]) - hV (keyB [42, 2, r2, r3, r4, r5]) + FzF zq [42, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_2 :
    ∀ r2, r2 < 64 → allowed (code3 42 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 2, r2, r3, r4, r5]) - hH (keyL [42, 2, r2, r3, r4, r5]) +
      hV (keyT [42, 2, r2, r3, r4, r5]) - hV (keyB [42, 2, r2, r3, r4, r5]) + FzF zq [42, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_2 = true := by decide +kernel
  simp only [chkB42_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 3, r2, r3, r4, r5]) - hH (keyL [42, 3, r2, r3, r4, r5]) +
      hV (keyT [42, 3, r2, r3, r4, r5]) - hV (keyB [42, 3, r2, r3, r4, r5]) + FzF zq [42, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_3 :
    ∀ r2, r2 < 64 → allowed (code3 42 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 3, r2, r3, r4, r5]) - hH (keyL [42, 3, r2, r3, r4, r5]) +
      hV (keyT [42, 3, r2, r3, r4, r5]) - hV (keyB [42, 3, r2, r3, r4, r5]) + FzF zq [42, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_3 = true := by decide +kernel
  simp only [chkB42_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 4, r2, r3, r4, r5]) - hH (keyL [42, 4, r2, r3, r4, r5]) +
      hV (keyT [42, 4, r2, r3, r4, r5]) - hV (keyB [42, 4, r2, r3, r4, r5]) + FzF zq [42, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_4 :
    ∀ r2, r2 < 64 → allowed (code3 42 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 4, r2, r3, r4, r5]) - hH (keyL [42, 4, r2, r3, r4, r5]) +
      hV (keyT [42, 4, r2, r3, r4, r5]) - hV (keyB [42, 4, r2, r3, r4, r5]) + FzF zq [42, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_4 = true := by decide +kernel
  simp only [chkB42_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 5, r2, r3, r4, r5]) - hH (keyL [42, 5, r2, r3, r4, r5]) +
      hV (keyT [42, 5, r2, r3, r4, r5]) - hV (keyB [42, 5, r2, r3, r4, r5]) + FzF zq [42, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_5 :
    ∀ r2, r2 < 64 → allowed (code3 42 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 5, r2, r3, r4, r5]) - hH (keyL [42, 5, r2, r3, r4, r5]) +
      hV (keyT [42, 5, r2, r3, r4, r5]) - hV (keyB [42, 5, r2, r3, r4, r5]) + FzF zq [42, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_5 = true := by decide +kernel
  simp only [chkB42_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 6, r2, r3, r4, r5]) - hH (keyL [42, 6, r2, r3, r4, r5]) +
      hV (keyT [42, 6, r2, r3, r4, r5]) - hV (keyB [42, 6, r2, r3, r4, r5]) + FzF zq [42, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_6 :
    ∀ r2, r2 < 64 → allowed (code3 42 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 6, r2, r3, r4, r5]) - hH (keyL [42, 6, r2, r3, r4, r5]) +
      hV (keyT [42, 6, r2, r3, r4, r5]) - hV (keyB [42, 6, r2, r3, r4, r5]) + FzF zq [42, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_6 = true := by decide +kernel
  simp only [chkB42_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 7, r2, r3, r4, r5]) - hH (keyL [42, 7, r2, r3, r4, r5]) +
      hV (keyT [42, 7, r2, r3, r4, r5]) - hV (keyB [42, 7, r2, r3, r4, r5]) + FzF zq [42, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_7 :
    ∀ r2, r2 < 64 → allowed (code3 42 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 7, r2, r3, r4, r5]) - hH (keyL [42, 7, r2, r3, r4, r5]) +
      hV (keyT [42, 7, r2, r3, r4, r5]) - hV (keyB [42, 7, r2, r3, r4, r5]) + FzF zq [42, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_7 = true := by decide +kernel
  simp only [chkB42_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 8, r2, r3, r4, r5]) - hH (keyL [42, 8, r2, r3, r4, r5]) +
      hV (keyT [42, 8, r2, r3, r4, r5]) - hV (keyB [42, 8, r2, r3, r4, r5]) + FzF zq [42, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_8 :
    ∀ r2, r2 < 64 → allowed (code3 42 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 8, r2, r3, r4, r5]) - hH (keyL [42, 8, r2, r3, r4, r5]) +
      hV (keyT [42, 8, r2, r3, r4, r5]) - hV (keyB [42, 8, r2, r3, r4, r5]) + FzF zq [42, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_8 = true := by decide +kernel
  simp only [chkB42_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 9, r2, r3, r4, r5]) - hH (keyL [42, 9, r2, r3, r4, r5]) +
      hV (keyT [42, 9, r2, r3, r4, r5]) - hV (keyB [42, 9, r2, r3, r4, r5]) + FzF zq [42, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_9 :
    ∀ r2, r2 < 64 → allowed (code3 42 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 9, r2, r3, r4, r5]) - hH (keyL [42, 9, r2, r3, r4, r5]) +
      hV (keyT [42, 9, r2, r3, r4, r5]) - hV (keyB [42, 9, r2, r3, r4, r5]) + FzF zq [42, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_9 = true := by decide +kernel
  simp only [chkB42_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 10, r2, r3, r4, r5]) - hH (keyL [42, 10, r2, r3, r4, r5]) +
      hV (keyT [42, 10, r2, r3, r4, r5]) - hV (keyB [42, 10, r2, r3, r4, r5]) + FzF zq [42, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_10 :
    ∀ r2, r2 < 64 → allowed (code3 42 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 10, r2, r3, r4, r5]) - hH (keyL [42, 10, r2, r3, r4, r5]) +
      hV (keyT [42, 10, r2, r3, r4, r5]) - hV (keyB [42, 10, r2, r3, r4, r5]) + FzF zq [42, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_10 = true := by decide +kernel
  simp only [chkB42_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 11, r2, r3, r4, r5]) - hH (keyL [42, 11, r2, r3, r4, r5]) +
      hV (keyT [42, 11, r2, r3, r4, r5]) - hV (keyB [42, 11, r2, r3, r4, r5]) + FzF zq [42, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_11 :
    ∀ r2, r2 < 64 → allowed (code3 42 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 11, r2, r3, r4, r5]) - hH (keyL [42, 11, r2, r3, r4, r5]) +
      hV (keyT [42, 11, r2, r3, r4, r5]) - hV (keyB [42, 11, r2, r3, r4, r5]) + FzF zq [42, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_11 = true := by decide +kernel
  simp only [chkB42_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 12, r2, r3, r4, r5]) - hH (keyL [42, 12, r2, r3, r4, r5]) +
      hV (keyT [42, 12, r2, r3, r4, r5]) - hV (keyB [42, 12, r2, r3, r4, r5]) + FzF zq [42, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_12 :
    ∀ r2, r2 < 64 → allowed (code3 42 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 12, r2, r3, r4, r5]) - hH (keyL [42, 12, r2, r3, r4, r5]) +
      hV (keyT [42, 12, r2, r3, r4, r5]) - hV (keyB [42, 12, r2, r3, r4, r5]) + FzF zq [42, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_12 = true := by decide +kernel
  simp only [chkB42_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 13, r2, r3, r4, r5]) - hH (keyL [42, 13, r2, r3, r4, r5]) +
      hV (keyT [42, 13, r2, r3, r4, r5]) - hV (keyB [42, 13, r2, r3, r4, r5]) + FzF zq [42, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_13 :
    ∀ r2, r2 < 64 → allowed (code3 42 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 13, r2, r3, r4, r5]) - hH (keyL [42, 13, r2, r3, r4, r5]) +
      hV (keyT [42, 13, r2, r3, r4, r5]) - hV (keyB [42, 13, r2, r3, r4, r5]) + FzF zq [42, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_13 = true := by decide +kernel
  simp only [chkB42_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 14, r2, r3, r4, r5]) - hH (keyL [42, 14, r2, r3, r4, r5]) +
      hV (keyT [42, 14, r2, r3, r4, r5]) - hV (keyB [42, 14, r2, r3, r4, r5]) + FzF zq [42, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_14 :
    ∀ r2, r2 < 64 → allowed (code3 42 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 14, r2, r3, r4, r5]) - hH (keyL [42, 14, r2, r3, r4, r5]) +
      hV (keyT [42, 14, r2, r3, r4, r5]) - hV (keyB [42, 14, r2, r3, r4, r5]) + FzF zq [42, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_14 = true := by decide +kernel
  simp only [chkB42_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 15, r2, r3, r4, r5]) - hH (keyL [42, 15, r2, r3, r4, r5]) +
      hV (keyT [42, 15, r2, r3, r4, r5]) - hV (keyB [42, 15, r2, r3, r4, r5]) + FzF zq [42, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_15 :
    ∀ r2, r2 < 64 → allowed (code3 42 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 15, r2, r3, r4, r5]) - hH (keyL [42, 15, r2, r3, r4, r5]) +
      hV (keyT [42, 15, r2, r3, r4, r5]) - hV (keyB [42, 15, r2, r3, r4, r5]) + FzF zq [42, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_15 = true := by decide +kernel
  simp only [chkB42_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 16, r2, r3, r4, r5]) - hH (keyL [42, 16, r2, r3, r4, r5]) +
      hV (keyT [42, 16, r2, r3, r4, r5]) - hV (keyB [42, 16, r2, r3, r4, r5]) + FzF zq [42, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_16 :
    ∀ r2, r2 < 64 → allowed (code3 42 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 16, r2, r3, r4, r5]) - hH (keyL [42, 16, r2, r3, r4, r5]) +
      hV (keyT [42, 16, r2, r3, r4, r5]) - hV (keyB [42, 16, r2, r3, r4, r5]) + FzF zq [42, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_16 = true := by decide +kernel
  simp only [chkB42_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 17, r2, r3, r4, r5]) - hH (keyL [42, 17, r2, r3, r4, r5]) +
      hV (keyT [42, 17, r2, r3, r4, r5]) - hV (keyB [42, 17, r2, r3, r4, r5]) + FzF zq [42, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_17 :
    ∀ r2, r2 < 64 → allowed (code3 42 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 17, r2, r3, r4, r5]) - hH (keyL [42, 17, r2, r3, r4, r5]) +
      hV (keyT [42, 17, r2, r3, r4, r5]) - hV (keyB [42, 17, r2, r3, r4, r5]) + FzF zq [42, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_17 = true := by decide +kernel
  simp only [chkB42_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 18, r2, r3, r4, r5]) - hH (keyL [42, 18, r2, r3, r4, r5]) +
      hV (keyT [42, 18, r2, r3, r4, r5]) - hV (keyB [42, 18, r2, r3, r4, r5]) + FzF zq [42, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_18 :
    ∀ r2, r2 < 64 → allowed (code3 42 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 18, r2, r3, r4, r5]) - hH (keyL [42, 18, r2, r3, r4, r5]) +
      hV (keyT [42, 18, r2, r3, r4, r5]) - hV (keyB [42, 18, r2, r3, r4, r5]) + FzF zq [42, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_18 = true := by decide +kernel
  simp only [chkB42_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 19, r2, r3, r4, r5]) - hH (keyL [42, 19, r2, r3, r4, r5]) +
      hV (keyT [42, 19, r2, r3, r4, r5]) - hV (keyB [42, 19, r2, r3, r4, r5]) + FzF zq [42, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_19 :
    ∀ r2, r2 < 64 → allowed (code3 42 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 19, r2, r3, r4, r5]) - hH (keyL [42, 19, r2, r3, r4, r5]) +
      hV (keyT [42, 19, r2, r3, r4, r5]) - hV (keyB [42, 19, r2, r3, r4, r5]) + FzF zq [42, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_19 = true := by decide +kernel
  simp only [chkB42_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 20, r2, r3, r4, r5]) - hH (keyL [42, 20, r2, r3, r4, r5]) +
      hV (keyT [42, 20, r2, r3, r4, r5]) - hV (keyB [42, 20, r2, r3, r4, r5]) + FzF zq [42, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_20 :
    ∀ r2, r2 < 64 → allowed (code3 42 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 20, r2, r3, r4, r5]) - hH (keyL [42, 20, r2, r3, r4, r5]) +
      hV (keyT [42, 20, r2, r3, r4, r5]) - hV (keyB [42, 20, r2, r3, r4, r5]) + FzF zq [42, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_20 = true := by decide +kernel
  simp only [chkB42_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 21, r2, r3, r4, r5]) - hH (keyL [42, 21, r2, r3, r4, r5]) +
      hV (keyT [42, 21, r2, r3, r4, r5]) - hV (keyB [42, 21, r2, r3, r4, r5]) + FzF zq [42, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_21 :
    ∀ r2, r2 < 64 → allowed (code3 42 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 21, r2, r3, r4, r5]) - hH (keyL [42, 21, r2, r3, r4, r5]) +
      hV (keyT [42, 21, r2, r3, r4, r5]) - hV (keyB [42, 21, r2, r3, r4, r5]) + FzF zq [42, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_21 = true := by decide +kernel
  simp only [chkB42_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 22, r2, r3, r4, r5]) - hH (keyL [42, 22, r2, r3, r4, r5]) +
      hV (keyT [42, 22, r2, r3, r4, r5]) - hV (keyB [42, 22, r2, r3, r4, r5]) + FzF zq [42, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_22 :
    ∀ r2, r2 < 64 → allowed (code3 42 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 22, r2, r3, r4, r5]) - hH (keyL [42, 22, r2, r3, r4, r5]) +
      hV (keyT [42, 22, r2, r3, r4, r5]) - hV (keyB [42, 22, r2, r3, r4, r5]) + FzF zq [42, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_22 = true := by decide +kernel
  simp only [chkB42_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 23, r2, r3, r4, r5]) - hH (keyL [42, 23, r2, r3, r4, r5]) +
      hV (keyT [42, 23, r2, r3, r4, r5]) - hV (keyB [42, 23, r2, r3, r4, r5]) + FzF zq [42, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_23 :
    ∀ r2, r2 < 64 → allowed (code3 42 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 23, r2, r3, r4, r5]) - hH (keyL [42, 23, r2, r3, r4, r5]) +
      hV (keyT [42, 23, r2, r3, r4, r5]) - hV (keyB [42, 23, r2, r3, r4, r5]) + FzF zq [42, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_23 = true := by decide +kernel
  simp only [chkB42_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 24, r2, r3, r4, r5]) - hH (keyL [42, 24, r2, r3, r4, r5]) +
      hV (keyT [42, 24, r2, r3, r4, r5]) - hV (keyB [42, 24, r2, r3, r4, r5]) + FzF zq [42, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_24 :
    ∀ r2, r2 < 64 → allowed (code3 42 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 24, r2, r3, r4, r5]) - hH (keyL [42, 24, r2, r3, r4, r5]) +
      hV (keyT [42, 24, r2, r3, r4, r5]) - hV (keyB [42, 24, r2, r3, r4, r5]) + FzF zq [42, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_24 = true := by decide +kernel
  simp only [chkB42_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 25, r2, r3, r4, r5]) - hH (keyL [42, 25, r2, r3, r4, r5]) +
      hV (keyT [42, 25, r2, r3, r4, r5]) - hV (keyB [42, 25, r2, r3, r4, r5]) + FzF zq [42, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_25 :
    ∀ r2, r2 < 64 → allowed (code3 42 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 25, r2, r3, r4, r5]) - hH (keyL [42, 25, r2, r3, r4, r5]) +
      hV (keyT [42, 25, r2, r3, r4, r5]) - hV (keyB [42, 25, r2, r3, r4, r5]) + FzF zq [42, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_25 = true := by decide +kernel
  simp only [chkB42_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 26, r2, r3, r4, r5]) - hH (keyL [42, 26, r2, r3, r4, r5]) +
      hV (keyT [42, 26, r2, r3, r4, r5]) - hV (keyB [42, 26, r2, r3, r4, r5]) + FzF zq [42, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_26 :
    ∀ r2, r2 < 64 → allowed (code3 42 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 26, r2, r3, r4, r5]) - hH (keyL [42, 26, r2, r3, r4, r5]) +
      hV (keyT [42, 26, r2, r3, r4, r5]) - hV (keyB [42, 26, r2, r3, r4, r5]) + FzF zq [42, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_26 = true := by decide +kernel
  simp only [chkB42_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 27, r2, r3, r4, r5]) - hH (keyL [42, 27, r2, r3, r4, r5]) +
      hV (keyT [42, 27, r2, r3, r4, r5]) - hV (keyB [42, 27, r2, r3, r4, r5]) + FzF zq [42, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_27 :
    ∀ r2, r2 < 64 → allowed (code3 42 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 27, r2, r3, r4, r5]) - hH (keyL [42, 27, r2, r3, r4, r5]) +
      hV (keyT [42, 27, r2, r3, r4, r5]) - hV (keyB [42, 27, r2, r3, r4, r5]) + FzF zq [42, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_27 = true := by decide +kernel
  simp only [chkB42_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 28, r2, r3, r4, r5]) - hH (keyL [42, 28, r2, r3, r4, r5]) +
      hV (keyT [42, 28, r2, r3, r4, r5]) - hV (keyB [42, 28, r2, r3, r4, r5]) + FzF zq [42, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_28 :
    ∀ r2, r2 < 64 → allowed (code3 42 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 28, r2, r3, r4, r5]) - hH (keyL [42, 28, r2, r3, r4, r5]) +
      hV (keyT [42, 28, r2, r3, r4, r5]) - hV (keyB [42, 28, r2, r3, r4, r5]) + FzF zq [42, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_28 = true := by decide +kernel
  simp only [chkB42_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 29, r2, r3, r4, r5]) - hH (keyL [42, 29, r2, r3, r4, r5]) +
      hV (keyT [42, 29, r2, r3, r4, r5]) - hV (keyB [42, 29, r2, r3, r4, r5]) + FzF zq [42, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_29 :
    ∀ r2, r2 < 64 → allowed (code3 42 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 29, r2, r3, r4, r5]) - hH (keyL [42, 29, r2, r3, r4, r5]) +
      hV (keyT [42, 29, r2, r3, r4, r5]) - hV (keyB [42, 29, r2, r3, r4, r5]) + FzF zq [42, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_29 = true := by decide +kernel
  simp only [chkB42_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 30, r2, r3, r4, r5]) - hH (keyL [42, 30, r2, r3, r4, r5]) +
      hV (keyT [42, 30, r2, r3, r4, r5]) - hV (keyB [42, 30, r2, r3, r4, r5]) + FzF zq [42, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_30 :
    ∀ r2, r2 < 64 → allowed (code3 42 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 30, r2, r3, r4, r5]) - hH (keyL [42, 30, r2, r3, r4, r5]) +
      hV (keyT [42, 30, r2, r3, r4, r5]) - hV (keyB [42, 30, r2, r3, r4, r5]) + FzF zq [42, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_30 = true := by decide +kernel
  simp only [chkB42_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 31, r2, r3, r4, r5]) - hH (keyL [42, 31, r2, r3, r4, r5]) +
      hV (keyT [42, 31, r2, r3, r4, r5]) - hV (keyB [42, 31, r2, r3, r4, r5]) + FzF zq [42, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_31 :
    ∀ r2, r2 < 64 → allowed (code3 42 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 31, r2, r3, r4, r5]) - hH (keyL [42, 31, r2, r3, r4, r5]) +
      hV (keyT [42, 31, r2, r3, r4, r5]) - hV (keyB [42, 31, r2, r3, r4, r5]) + FzF zq [42, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_31 = true := by decide +kernel
  simp only [chkB42_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 32, r2, r3, r4, r5]) - hH (keyL [42, 32, r2, r3, r4, r5]) +
      hV (keyT [42, 32, r2, r3, r4, r5]) - hV (keyB [42, 32, r2, r3, r4, r5]) + FzF zq [42, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_32 :
    ∀ r2, r2 < 64 → allowed (code3 42 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 32, r2, r3, r4, r5]) - hH (keyL [42, 32, r2, r3, r4, r5]) +
      hV (keyT [42, 32, r2, r3, r4, r5]) - hV (keyB [42, 32, r2, r3, r4, r5]) + FzF zq [42, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_32 = true := by decide +kernel
  simp only [chkB42_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 33, r2, r3, r4, r5]) - hH (keyL [42, 33, r2, r3, r4, r5]) +
      hV (keyT [42, 33, r2, r3, r4, r5]) - hV (keyB [42, 33, r2, r3, r4, r5]) + FzF zq [42, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_33 :
    ∀ r2, r2 < 64 → allowed (code3 42 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 33, r2, r3, r4, r5]) - hH (keyL [42, 33, r2, r3, r4, r5]) +
      hV (keyT [42, 33, r2, r3, r4, r5]) - hV (keyB [42, 33, r2, r3, r4, r5]) + FzF zq [42, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_33 = true := by decide +kernel
  simp only [chkB42_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 34, r2, r3, r4, r5]) - hH (keyL [42, 34, r2, r3, r4, r5]) +
      hV (keyT [42, 34, r2, r3, r4, r5]) - hV (keyB [42, 34, r2, r3, r4, r5]) + FzF zq [42, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_34 :
    ∀ r2, r2 < 64 → allowed (code3 42 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 34, r2, r3, r4, r5]) - hH (keyL [42, 34, r2, r3, r4, r5]) +
      hV (keyT [42, 34, r2, r3, r4, r5]) - hV (keyB [42, 34, r2, r3, r4, r5]) + FzF zq [42, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_34 = true := by decide +kernel
  simp only [chkB42_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 35, r2, r3, r4, r5]) - hH (keyL [42, 35, r2, r3, r4, r5]) +
      hV (keyT [42, 35, r2, r3, r4, r5]) - hV (keyB [42, 35, r2, r3, r4, r5]) + FzF zq [42, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_35 :
    ∀ r2, r2 < 64 → allowed (code3 42 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 35, r2, r3, r4, r5]) - hH (keyL [42, 35, r2, r3, r4, r5]) +
      hV (keyT [42, 35, r2, r3, r4, r5]) - hV (keyB [42, 35, r2, r3, r4, r5]) + FzF zq [42, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_35 = true := by decide +kernel
  simp only [chkB42_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 36, r2, r3, r4, r5]) - hH (keyL [42, 36, r2, r3, r4, r5]) +
      hV (keyT [42, 36, r2, r3, r4, r5]) - hV (keyB [42, 36, r2, r3, r4, r5]) + FzF zq [42, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_36 :
    ∀ r2, r2 < 64 → allowed (code3 42 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 36, r2, r3, r4, r5]) - hH (keyL [42, 36, r2, r3, r4, r5]) +
      hV (keyT [42, 36, r2, r3, r4, r5]) - hV (keyB [42, 36, r2, r3, r4, r5]) + FzF zq [42, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_36 = true := by decide +kernel
  simp only [chkB42_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 37, r2, r3, r4, r5]) - hH (keyL [42, 37, r2, r3, r4, r5]) +
      hV (keyT [42, 37, r2, r3, r4, r5]) - hV (keyB [42, 37, r2, r3, r4, r5]) + FzF zq [42, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_37 :
    ∀ r2, r2 < 64 → allowed (code3 42 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 37, r2, r3, r4, r5]) - hH (keyL [42, 37, r2, r3, r4, r5]) +
      hV (keyT [42, 37, r2, r3, r4, r5]) - hV (keyB [42, 37, r2, r3, r4, r5]) + FzF zq [42, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_37 = true := by decide +kernel
  simp only [chkB42_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 38, r2, r3, r4, r5]) - hH (keyL [42, 38, r2, r3, r4, r5]) +
      hV (keyT [42, 38, r2, r3, r4, r5]) - hV (keyB [42, 38, r2, r3, r4, r5]) + FzF zq [42, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_38 :
    ∀ r2, r2 < 64 → allowed (code3 42 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 38, r2, r3, r4, r5]) - hH (keyL [42, 38, r2, r3, r4, r5]) +
      hV (keyT [42, 38, r2, r3, r4, r5]) - hV (keyB [42, 38, r2, r3, r4, r5]) + FzF zq [42, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_38 = true := by decide +kernel
  simp only [chkB42_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 39, r2, r3, r4, r5]) - hH (keyL [42, 39, r2, r3, r4, r5]) +
      hV (keyT [42, 39, r2, r3, r4, r5]) - hV (keyB [42, 39, r2, r3, r4, r5]) + FzF zq [42, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_39 :
    ∀ r2, r2 < 64 → allowed (code3 42 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 39, r2, r3, r4, r5]) - hH (keyL [42, 39, r2, r3, r4, r5]) +
      hV (keyT [42, 39, r2, r3, r4, r5]) - hV (keyB [42, 39, r2, r3, r4, r5]) + FzF zq [42, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_39 = true := by decide +kernel
  simp only [chkB42_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 40, r2, r3, r4, r5]) - hH (keyL [42, 40, r2, r3, r4, r5]) +
      hV (keyT [42, 40, r2, r3, r4, r5]) - hV (keyB [42, 40, r2, r3, r4, r5]) + FzF zq [42, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_40 :
    ∀ r2, r2 < 64 → allowed (code3 42 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 40, r2, r3, r4, r5]) - hH (keyL [42, 40, r2, r3, r4, r5]) +
      hV (keyT [42, 40, r2, r3, r4, r5]) - hV (keyB [42, 40, r2, r3, r4, r5]) + FzF zq [42, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_40 = true := by decide +kernel
  simp only [chkB42_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 41, r2, r3, r4, r5]) - hH (keyL [42, 41, r2, r3, r4, r5]) +
      hV (keyT [42, 41, r2, r3, r4, r5]) - hV (keyB [42, 41, r2, r3, r4, r5]) + FzF zq [42, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_41 :
    ∀ r2, r2 < 64 → allowed (code3 42 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 41, r2, r3, r4, r5]) - hH (keyL [42, 41, r2, r3, r4, r5]) +
      hV (keyT [42, 41, r2, r3, r4, r5]) - hV (keyB [42, 41, r2, r3, r4, r5]) + FzF zq [42, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_41 = true := by decide +kernel
  simp only [chkB42_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 42, r2, r3, r4, r5]) - hH (keyL [42, 42, r2, r3, r4, r5]) +
      hV (keyT [42, 42, r2, r3, r4, r5]) - hV (keyB [42, 42, r2, r3, r4, r5]) + FzF zq [42, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_42 :
    ∀ r2, r2 < 64 → allowed (code3 42 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 42, r2, r3, r4, r5]) - hH (keyL [42, 42, r2, r3, r4, r5]) +
      hV (keyT [42, 42, r2, r3, r4, r5]) - hV (keyB [42, 42, r2, r3, r4, r5]) + FzF zq [42, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_42 = true := by decide +kernel
  simp only [chkB42_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 43, r2, r3, r4, r5]) - hH (keyL [42, 43, r2, r3, r4, r5]) +
      hV (keyT [42, 43, r2, r3, r4, r5]) - hV (keyB [42, 43, r2, r3, r4, r5]) + FzF zq [42, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_43 :
    ∀ r2, r2 < 64 → allowed (code3 42 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 43, r2, r3, r4, r5]) - hH (keyL [42, 43, r2, r3, r4, r5]) +
      hV (keyT [42, 43, r2, r3, r4, r5]) - hV (keyB [42, 43, r2, r3, r4, r5]) + FzF zq [42, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_43 = true := by decide +kernel
  simp only [chkB42_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 44, r2, r3, r4, r5]) - hH (keyL [42, 44, r2, r3, r4, r5]) +
      hV (keyT [42, 44, r2, r3, r4, r5]) - hV (keyB [42, 44, r2, r3, r4, r5]) + FzF zq [42, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_44 :
    ∀ r2, r2 < 64 → allowed (code3 42 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 44, r2, r3, r4, r5]) - hH (keyL [42, 44, r2, r3, r4, r5]) +
      hV (keyT [42, 44, r2, r3, r4, r5]) - hV (keyB [42, 44, r2, r3, r4, r5]) + FzF zq [42, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_44 = true := by decide +kernel
  simp only [chkB42_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 45, r2, r3, r4, r5]) - hH (keyL [42, 45, r2, r3, r4, r5]) +
      hV (keyT [42, 45, r2, r3, r4, r5]) - hV (keyB [42, 45, r2, r3, r4, r5]) + FzF zq [42, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_45 :
    ∀ r2, r2 < 64 → allowed (code3 42 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 45, r2, r3, r4, r5]) - hH (keyL [42, 45, r2, r3, r4, r5]) +
      hV (keyT [42, 45, r2, r3, r4, r5]) - hV (keyB [42, 45, r2, r3, r4, r5]) + FzF zq [42, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_45 = true := by decide +kernel
  simp only [chkB42_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 46, r2, r3, r4, r5]) - hH (keyL [42, 46, r2, r3, r4, r5]) +
      hV (keyT [42, 46, r2, r3, r4, r5]) - hV (keyB [42, 46, r2, r3, r4, r5]) + FzF zq [42, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_46 :
    ∀ r2, r2 < 64 → allowed (code3 42 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 46, r2, r3, r4, r5]) - hH (keyL [42, 46, r2, r3, r4, r5]) +
      hV (keyT [42, 46, r2, r3, r4, r5]) - hV (keyB [42, 46, r2, r3, r4, r5]) + FzF zq [42, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_46 = true := by decide +kernel
  simp only [chkB42_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 47, r2, r3, r4, r5]) - hH (keyL [42, 47, r2, r3, r4, r5]) +
      hV (keyT [42, 47, r2, r3, r4, r5]) - hV (keyB [42, 47, r2, r3, r4, r5]) + FzF zq [42, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_47 :
    ∀ r2, r2 < 64 → allowed (code3 42 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 47, r2, r3, r4, r5]) - hH (keyL [42, 47, r2, r3, r4, r5]) +
      hV (keyT [42, 47, r2, r3, r4, r5]) - hV (keyB [42, 47, r2, r3, r4, r5]) + FzF zq [42, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_47 = true := by decide +kernel
  simp only [chkB42_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 48, r2, r3, r4, r5]) - hH (keyL [42, 48, r2, r3, r4, r5]) +
      hV (keyT [42, 48, r2, r3, r4, r5]) - hV (keyB [42, 48, r2, r3, r4, r5]) + FzF zq [42, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_48 :
    ∀ r2, r2 < 64 → allowed (code3 42 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 48, r2, r3, r4, r5]) - hH (keyL [42, 48, r2, r3, r4, r5]) +
      hV (keyT [42, 48, r2, r3, r4, r5]) - hV (keyB [42, 48, r2, r3, r4, r5]) + FzF zq [42, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_48 = true := by decide +kernel
  simp only [chkB42_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 49, r2, r3, r4, r5]) - hH (keyL [42, 49, r2, r3, r4, r5]) +
      hV (keyT [42, 49, r2, r3, r4, r5]) - hV (keyB [42, 49, r2, r3, r4, r5]) + FzF zq [42, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_49 :
    ∀ r2, r2 < 64 → allowed (code3 42 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 49, r2, r3, r4, r5]) - hH (keyL [42, 49, r2, r3, r4, r5]) +
      hV (keyT [42, 49, r2, r3, r4, r5]) - hV (keyB [42, 49, r2, r3, r4, r5]) + FzF zq [42, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_49 = true := by decide +kernel
  simp only [chkB42_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 50, r2, r3, r4, r5]) - hH (keyL [42, 50, r2, r3, r4, r5]) +
      hV (keyT [42, 50, r2, r3, r4, r5]) - hV (keyB [42, 50, r2, r3, r4, r5]) + FzF zq [42, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_50 :
    ∀ r2, r2 < 64 → allowed (code3 42 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 50, r2, r3, r4, r5]) - hH (keyL [42, 50, r2, r3, r4, r5]) +
      hV (keyT [42, 50, r2, r3, r4, r5]) - hV (keyB [42, 50, r2, r3, r4, r5]) + FzF zq [42, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_50 = true := by decide +kernel
  simp only [chkB42_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 51, r2, r3, r4, r5]) - hH (keyL [42, 51, r2, r3, r4, r5]) +
      hV (keyT [42, 51, r2, r3, r4, r5]) - hV (keyB [42, 51, r2, r3, r4, r5]) + FzF zq [42, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_51 :
    ∀ r2, r2 < 64 → allowed (code3 42 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 51, r2, r3, r4, r5]) - hH (keyL [42, 51, r2, r3, r4, r5]) +
      hV (keyT [42, 51, r2, r3, r4, r5]) - hV (keyB [42, 51, r2, r3, r4, r5]) + FzF zq [42, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_51 = true := by decide +kernel
  simp only [chkB42_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 52, r2, r3, r4, r5]) - hH (keyL [42, 52, r2, r3, r4, r5]) +
      hV (keyT [42, 52, r2, r3, r4, r5]) - hV (keyB [42, 52, r2, r3, r4, r5]) + FzF zq [42, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_52 :
    ∀ r2, r2 < 64 → allowed (code3 42 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 52, r2, r3, r4, r5]) - hH (keyL [42, 52, r2, r3, r4, r5]) +
      hV (keyT [42, 52, r2, r3, r4, r5]) - hV (keyB [42, 52, r2, r3, r4, r5]) + FzF zq [42, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_52 = true := by decide +kernel
  simp only [chkB42_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 53, r2, r3, r4, r5]) - hH (keyL [42, 53, r2, r3, r4, r5]) +
      hV (keyT [42, 53, r2, r3, r4, r5]) - hV (keyB [42, 53, r2, r3, r4, r5]) + FzF zq [42, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_53 :
    ∀ r2, r2 < 64 → allowed (code3 42 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 53, r2, r3, r4, r5]) - hH (keyL [42, 53, r2, r3, r4, r5]) +
      hV (keyT [42, 53, r2, r3, r4, r5]) - hV (keyB [42, 53, r2, r3, r4, r5]) + FzF zq [42, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_53 = true := by decide +kernel
  simp only [chkB42_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 54, r2, r3, r4, r5]) - hH (keyL [42, 54, r2, r3, r4, r5]) +
      hV (keyT [42, 54, r2, r3, r4, r5]) - hV (keyB [42, 54, r2, r3, r4, r5]) + FzF zq [42, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_54 :
    ∀ r2, r2 < 64 → allowed (code3 42 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 54, r2, r3, r4, r5]) - hH (keyL [42, 54, r2, r3, r4, r5]) +
      hV (keyT [42, 54, r2, r3, r4, r5]) - hV (keyB [42, 54, r2, r3, r4, r5]) + FzF zq [42, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_54 = true := by decide +kernel
  simp only [chkB42_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 55, r2, r3, r4, r5]) - hH (keyL [42, 55, r2, r3, r4, r5]) +
      hV (keyT [42, 55, r2, r3, r4, r5]) - hV (keyB [42, 55, r2, r3, r4, r5]) + FzF zq [42, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_55 :
    ∀ r2, r2 < 64 → allowed (code3 42 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 55, r2, r3, r4, r5]) - hH (keyL [42, 55, r2, r3, r4, r5]) +
      hV (keyT [42, 55, r2, r3, r4, r5]) - hV (keyB [42, 55, r2, r3, r4, r5]) + FzF zq [42, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_55 = true := by decide +kernel
  simp only [chkB42_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 56, r2, r3, r4, r5]) - hH (keyL [42, 56, r2, r3, r4, r5]) +
      hV (keyT [42, 56, r2, r3, r4, r5]) - hV (keyB [42, 56, r2, r3, r4, r5]) + FzF zq [42, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_56 :
    ∀ r2, r2 < 64 → allowed (code3 42 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 56, r2, r3, r4, r5]) - hH (keyL [42, 56, r2, r3, r4, r5]) +
      hV (keyT [42, 56, r2, r3, r4, r5]) - hV (keyB [42, 56, r2, r3, r4, r5]) + FzF zq [42, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_56 = true := by decide +kernel
  simp only [chkB42_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 57, r2, r3, r4, r5]) - hH (keyL [42, 57, r2, r3, r4, r5]) +
      hV (keyT [42, 57, r2, r3, r4, r5]) - hV (keyB [42, 57, r2, r3, r4, r5]) + FzF zq [42, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_57 :
    ∀ r2, r2 < 64 → allowed (code3 42 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 57, r2, r3, r4, r5]) - hH (keyL [42, 57, r2, r3, r4, r5]) +
      hV (keyT [42, 57, r2, r3, r4, r5]) - hV (keyB [42, 57, r2, r3, r4, r5]) + FzF zq [42, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_57 = true := by decide +kernel
  simp only [chkB42_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 58, r2, r3, r4, r5]) - hH (keyL [42, 58, r2, r3, r4, r5]) +
      hV (keyT [42, 58, r2, r3, r4, r5]) - hV (keyB [42, 58, r2, r3, r4, r5]) + FzF zq [42, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_58 :
    ∀ r2, r2 < 64 → allowed (code3 42 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 58, r2, r3, r4, r5]) - hH (keyL [42, 58, r2, r3, r4, r5]) +
      hV (keyT [42, 58, r2, r3, r4, r5]) - hV (keyB [42, 58, r2, r3, r4, r5]) + FzF zq [42, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_58 = true := by decide +kernel
  simp only [chkB42_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 59, r2, r3, r4, r5]) - hH (keyL [42, 59, r2, r3, r4, r5]) +
      hV (keyT [42, 59, r2, r3, r4, r5]) - hV (keyB [42, 59, r2, r3, r4, r5]) + FzF zq [42, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_59 :
    ∀ r2, r2 < 64 → allowed (code3 42 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 59, r2, r3, r4, r5]) - hH (keyL [42, 59, r2, r3, r4, r5]) +
      hV (keyT [42, 59, r2, r3, r4, r5]) - hV (keyB [42, 59, r2, r3, r4, r5]) + FzF zq [42, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_59 = true := by decide +kernel
  simp only [chkB42_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 60, r2, r3, r4, r5]) - hH (keyL [42, 60, r2, r3, r4, r5]) +
      hV (keyT [42, 60, r2, r3, r4, r5]) - hV (keyB [42, 60, r2, r3, r4, r5]) + FzF zq [42, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_60 :
    ∀ r2, r2 < 64 → allowed (code3 42 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 60, r2, r3, r4, r5]) - hH (keyL [42, 60, r2, r3, r4, r5]) +
      hV (keyT [42, 60, r2, r3, r4, r5]) - hV (keyB [42, 60, r2, r3, r4, r5]) + FzF zq [42, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_60 = true := by decide +kernel
  simp only [chkB42_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 61, r2, r3, r4, r5]) - hH (keyL [42, 61, r2, r3, r4, r5]) +
      hV (keyT [42, 61, r2, r3, r4, r5]) - hV (keyB [42, 61, r2, r3, r4, r5]) + FzF zq [42, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_61 :
    ∀ r2, r2 < 64 → allowed (code3 42 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 61, r2, r3, r4, r5]) - hH (keyL [42, 61, r2, r3, r4, r5]) +
      hV (keyT [42, 61, r2, r3, r4, r5]) - hV (keyB [42, 61, r2, r3, r4, r5]) + FzF zq [42, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_61 = true := by decide +kernel
  simp only [chkB42_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 62, r2, r3, r4, r5]) - hH (keyL [42, 62, r2, r3, r4, r5]) +
      hV (keyT [42, 62, r2, r3, r4, r5]) - hV (keyB [42, 62, r2, r3, r4, r5]) + FzF zq [42, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_62 :
    ∀ r2, r2 < 64 → allowed (code3 42 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 62, r2, r3, r4, r5]) - hH (keyL [42, 62, r2, r3, r4, r5]) +
      hV (keyT [42, 62, r2, r3, r4, r5]) - hV (keyB [42, 62, r2, r3, r4, r5]) + FzF zq [42, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_62 = true := by decide +kernel
  simp only [chkB42_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB42_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 42 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [42, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 63, r2, r3, r4, r5]) - hH (keyL [42, 63, r2, r3, r4, r5]) +
      hV (keyT [42, 63, r2, r3, r4, r5]) - hV (keyB [42, 63, r2, r3, r4, r5]) + FzF zq [42, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk42_63 :
    ∀ r2, r2 < 64 → allowed (code3 42 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, 63, r2, r3, r4, r5]) - hH (keyL [42, 63, r2, r3, r4, r5]) +
      hV (keyT [42, 63, r2, r3, r4, r5]) - hV (keyB [42, 63, r2, r3, r4, r5]) + FzF zq [42, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB42_63 = true := by decide +kernel
  simp only [chkB42_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 42 satisfies the certificate inequality. -/
theorem chk42 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 42 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [42, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [42, r1, r2, r3, r4, r5]) - hH (keyL [42, r1, r2, r3, r4, r5]) +
      hV (keyT [42, r1, r2, r3, r4, r5]) - hV (keyB [42, r1, r2, r3, r4, r5]) + FzF zq [42, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk42_0
  · exact chk42_1
  · exact chk42_2
  · exact chk42_3
  · exact chk42_4
  · exact chk42_5
  · exact chk42_6
  · exact chk42_7
  · exact chk42_8
  · exact chk42_9
  · exact chk42_10
  · exact chk42_11
  · exact chk42_12
  · exact chk42_13
  · exact chk42_14
  · exact chk42_15
  · exact chk42_16
  · exact chk42_17
  · exact chk42_18
  · exact chk42_19
  · exact chk42_20
  · exact chk42_21
  · exact chk42_22
  · exact chk42_23
  · exact chk42_24
  · exact chk42_25
  · exact chk42_26
  · exact chk42_27
  · exact chk42_28
  · exact chk42_29
  · exact chk42_30
  · exact chk42_31
  · exact chk42_32
  · exact chk42_33
  · exact chk42_34
  · exact chk42_35
  · exact chk42_36
  · exact chk42_37
  · exact chk42_38
  · exact chk42_39
  · exact chk42_40
  · exact chk42_41
  · exact chk42_42
  · exact chk42_43
  · exact chk42_44
  · exact chk42_45
  · exact chk42_46
  · exact chk42_47
  · exact chk42_48
  · exact chk42_49
  · exact chk42_50
  · exact chk42_51
  · exact chk42_52
  · exact chk42_53
  · exact chk42_54
  · exact chk42_55
  · exact chk42_56
  · exact chk42_57
  · exact chk42_58
  · exact chk42_59
  · exact chk42_60
  · exact chk42_61
  · exact chk42_62
  · exact chk42_63

end ThinCoupled.Proto6
