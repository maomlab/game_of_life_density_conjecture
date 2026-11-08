import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB0_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 0, r2, r3, r4, r5]) - hH (keyL [0, 0, r2, r3, r4, r5]) +
      hV (keyT [0, 0, r2, r3, r4, r5]) - hV (keyB [0, 0, r2, r3, r4, r5]) + FzF zq [0, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_0 :
    ∀ r2, r2 < 64 → allowed (code3 0 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 0, r2, r3, r4, r5]) - hH (keyL [0, 0, r2, r3, r4, r5]) +
      hV (keyT [0, 0, r2, r3, r4, r5]) - hV (keyB [0, 0, r2, r3, r4, r5]) + FzF zq [0, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_0 = true := by decide +kernel
  simp only [chkB0_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 1, r2, r3, r4, r5]) - hH (keyL [0, 1, r2, r3, r4, r5]) +
      hV (keyT [0, 1, r2, r3, r4, r5]) - hV (keyB [0, 1, r2, r3, r4, r5]) + FzF zq [0, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_1 :
    ∀ r2, r2 < 64 → allowed (code3 0 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 1, r2, r3, r4, r5]) - hH (keyL [0, 1, r2, r3, r4, r5]) +
      hV (keyT [0, 1, r2, r3, r4, r5]) - hV (keyB [0, 1, r2, r3, r4, r5]) + FzF zq [0, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_1 = true := by decide +kernel
  simp only [chkB0_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 2, r2, r3, r4, r5]) - hH (keyL [0, 2, r2, r3, r4, r5]) +
      hV (keyT [0, 2, r2, r3, r4, r5]) - hV (keyB [0, 2, r2, r3, r4, r5]) + FzF zq [0, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_2 :
    ∀ r2, r2 < 64 → allowed (code3 0 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 2, r2, r3, r4, r5]) - hH (keyL [0, 2, r2, r3, r4, r5]) +
      hV (keyT [0, 2, r2, r3, r4, r5]) - hV (keyB [0, 2, r2, r3, r4, r5]) + FzF zq [0, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_2 = true := by decide +kernel
  simp only [chkB0_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 3, r2, r3, r4, r5]) - hH (keyL [0, 3, r2, r3, r4, r5]) +
      hV (keyT [0, 3, r2, r3, r4, r5]) - hV (keyB [0, 3, r2, r3, r4, r5]) + FzF zq [0, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_3 :
    ∀ r2, r2 < 64 → allowed (code3 0 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 3, r2, r3, r4, r5]) - hH (keyL [0, 3, r2, r3, r4, r5]) +
      hV (keyT [0, 3, r2, r3, r4, r5]) - hV (keyB [0, 3, r2, r3, r4, r5]) + FzF zq [0, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_3 = true := by decide +kernel
  simp only [chkB0_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 4, r2, r3, r4, r5]) - hH (keyL [0, 4, r2, r3, r4, r5]) +
      hV (keyT [0, 4, r2, r3, r4, r5]) - hV (keyB [0, 4, r2, r3, r4, r5]) + FzF zq [0, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_4 :
    ∀ r2, r2 < 64 → allowed (code3 0 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 4, r2, r3, r4, r5]) - hH (keyL [0, 4, r2, r3, r4, r5]) +
      hV (keyT [0, 4, r2, r3, r4, r5]) - hV (keyB [0, 4, r2, r3, r4, r5]) + FzF zq [0, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_4 = true := by decide +kernel
  simp only [chkB0_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 5, r2, r3, r4, r5]) - hH (keyL [0, 5, r2, r3, r4, r5]) +
      hV (keyT [0, 5, r2, r3, r4, r5]) - hV (keyB [0, 5, r2, r3, r4, r5]) + FzF zq [0, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_5 :
    ∀ r2, r2 < 64 → allowed (code3 0 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 5, r2, r3, r4, r5]) - hH (keyL [0, 5, r2, r3, r4, r5]) +
      hV (keyT [0, 5, r2, r3, r4, r5]) - hV (keyB [0, 5, r2, r3, r4, r5]) + FzF zq [0, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_5 = true := by decide +kernel
  simp only [chkB0_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 6, r2, r3, r4, r5]) - hH (keyL [0, 6, r2, r3, r4, r5]) +
      hV (keyT [0, 6, r2, r3, r4, r5]) - hV (keyB [0, 6, r2, r3, r4, r5]) + FzF zq [0, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_6 :
    ∀ r2, r2 < 64 → allowed (code3 0 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 6, r2, r3, r4, r5]) - hH (keyL [0, 6, r2, r3, r4, r5]) +
      hV (keyT [0, 6, r2, r3, r4, r5]) - hV (keyB [0, 6, r2, r3, r4, r5]) + FzF zq [0, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_6 = true := by decide +kernel
  simp only [chkB0_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 7, r2, r3, r4, r5]) - hH (keyL [0, 7, r2, r3, r4, r5]) +
      hV (keyT [0, 7, r2, r3, r4, r5]) - hV (keyB [0, 7, r2, r3, r4, r5]) + FzF zq [0, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_7 :
    ∀ r2, r2 < 64 → allowed (code3 0 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 7, r2, r3, r4, r5]) - hH (keyL [0, 7, r2, r3, r4, r5]) +
      hV (keyT [0, 7, r2, r3, r4, r5]) - hV (keyB [0, 7, r2, r3, r4, r5]) + FzF zq [0, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_7 = true := by decide +kernel
  simp only [chkB0_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 8, r2, r3, r4, r5]) - hH (keyL [0, 8, r2, r3, r4, r5]) +
      hV (keyT [0, 8, r2, r3, r4, r5]) - hV (keyB [0, 8, r2, r3, r4, r5]) + FzF zq [0, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_8 :
    ∀ r2, r2 < 64 → allowed (code3 0 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 8, r2, r3, r4, r5]) - hH (keyL [0, 8, r2, r3, r4, r5]) +
      hV (keyT [0, 8, r2, r3, r4, r5]) - hV (keyB [0, 8, r2, r3, r4, r5]) + FzF zq [0, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_8 = true := by decide +kernel
  simp only [chkB0_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 9, r2, r3, r4, r5]) - hH (keyL [0, 9, r2, r3, r4, r5]) +
      hV (keyT [0, 9, r2, r3, r4, r5]) - hV (keyB [0, 9, r2, r3, r4, r5]) + FzF zq [0, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_9 :
    ∀ r2, r2 < 64 → allowed (code3 0 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 9, r2, r3, r4, r5]) - hH (keyL [0, 9, r2, r3, r4, r5]) +
      hV (keyT [0, 9, r2, r3, r4, r5]) - hV (keyB [0, 9, r2, r3, r4, r5]) + FzF zq [0, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_9 = true := by decide +kernel
  simp only [chkB0_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 10, r2, r3, r4, r5]) - hH (keyL [0, 10, r2, r3, r4, r5]) +
      hV (keyT [0, 10, r2, r3, r4, r5]) - hV (keyB [0, 10, r2, r3, r4, r5]) + FzF zq [0, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_10 :
    ∀ r2, r2 < 64 → allowed (code3 0 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 10, r2, r3, r4, r5]) - hH (keyL [0, 10, r2, r3, r4, r5]) +
      hV (keyT [0, 10, r2, r3, r4, r5]) - hV (keyB [0, 10, r2, r3, r4, r5]) + FzF zq [0, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_10 = true := by decide +kernel
  simp only [chkB0_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 11, r2, r3, r4, r5]) - hH (keyL [0, 11, r2, r3, r4, r5]) +
      hV (keyT [0, 11, r2, r3, r4, r5]) - hV (keyB [0, 11, r2, r3, r4, r5]) + FzF zq [0, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_11 :
    ∀ r2, r2 < 64 → allowed (code3 0 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 11, r2, r3, r4, r5]) - hH (keyL [0, 11, r2, r3, r4, r5]) +
      hV (keyT [0, 11, r2, r3, r4, r5]) - hV (keyB [0, 11, r2, r3, r4, r5]) + FzF zq [0, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_11 = true := by decide +kernel
  simp only [chkB0_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 12, r2, r3, r4, r5]) - hH (keyL [0, 12, r2, r3, r4, r5]) +
      hV (keyT [0, 12, r2, r3, r4, r5]) - hV (keyB [0, 12, r2, r3, r4, r5]) + FzF zq [0, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_12 :
    ∀ r2, r2 < 64 → allowed (code3 0 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 12, r2, r3, r4, r5]) - hH (keyL [0, 12, r2, r3, r4, r5]) +
      hV (keyT [0, 12, r2, r3, r4, r5]) - hV (keyB [0, 12, r2, r3, r4, r5]) + FzF zq [0, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_12 = true := by decide +kernel
  simp only [chkB0_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 13, r2, r3, r4, r5]) - hH (keyL [0, 13, r2, r3, r4, r5]) +
      hV (keyT [0, 13, r2, r3, r4, r5]) - hV (keyB [0, 13, r2, r3, r4, r5]) + FzF zq [0, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_13 :
    ∀ r2, r2 < 64 → allowed (code3 0 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 13, r2, r3, r4, r5]) - hH (keyL [0, 13, r2, r3, r4, r5]) +
      hV (keyT [0, 13, r2, r3, r4, r5]) - hV (keyB [0, 13, r2, r3, r4, r5]) + FzF zq [0, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_13 = true := by decide +kernel
  simp only [chkB0_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 14, r2, r3, r4, r5]) - hH (keyL [0, 14, r2, r3, r4, r5]) +
      hV (keyT [0, 14, r2, r3, r4, r5]) - hV (keyB [0, 14, r2, r3, r4, r5]) + FzF zq [0, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_14 :
    ∀ r2, r2 < 64 → allowed (code3 0 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 14, r2, r3, r4, r5]) - hH (keyL [0, 14, r2, r3, r4, r5]) +
      hV (keyT [0, 14, r2, r3, r4, r5]) - hV (keyB [0, 14, r2, r3, r4, r5]) + FzF zq [0, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_14 = true := by decide +kernel
  simp only [chkB0_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 15, r2, r3, r4, r5]) - hH (keyL [0, 15, r2, r3, r4, r5]) +
      hV (keyT [0, 15, r2, r3, r4, r5]) - hV (keyB [0, 15, r2, r3, r4, r5]) + FzF zq [0, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_15 :
    ∀ r2, r2 < 64 → allowed (code3 0 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 15, r2, r3, r4, r5]) - hH (keyL [0, 15, r2, r3, r4, r5]) +
      hV (keyT [0, 15, r2, r3, r4, r5]) - hV (keyB [0, 15, r2, r3, r4, r5]) + FzF zq [0, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_15 = true := by decide +kernel
  simp only [chkB0_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 16, r2, r3, r4, r5]) - hH (keyL [0, 16, r2, r3, r4, r5]) +
      hV (keyT [0, 16, r2, r3, r4, r5]) - hV (keyB [0, 16, r2, r3, r4, r5]) + FzF zq [0, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_16 :
    ∀ r2, r2 < 64 → allowed (code3 0 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 16, r2, r3, r4, r5]) - hH (keyL [0, 16, r2, r3, r4, r5]) +
      hV (keyT [0, 16, r2, r3, r4, r5]) - hV (keyB [0, 16, r2, r3, r4, r5]) + FzF zq [0, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_16 = true := by decide +kernel
  simp only [chkB0_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 17, r2, r3, r4, r5]) - hH (keyL [0, 17, r2, r3, r4, r5]) +
      hV (keyT [0, 17, r2, r3, r4, r5]) - hV (keyB [0, 17, r2, r3, r4, r5]) + FzF zq [0, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_17 :
    ∀ r2, r2 < 64 → allowed (code3 0 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 17, r2, r3, r4, r5]) - hH (keyL [0, 17, r2, r3, r4, r5]) +
      hV (keyT [0, 17, r2, r3, r4, r5]) - hV (keyB [0, 17, r2, r3, r4, r5]) + FzF zq [0, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_17 = true := by decide +kernel
  simp only [chkB0_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 18, r2, r3, r4, r5]) - hH (keyL [0, 18, r2, r3, r4, r5]) +
      hV (keyT [0, 18, r2, r3, r4, r5]) - hV (keyB [0, 18, r2, r3, r4, r5]) + FzF zq [0, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_18 :
    ∀ r2, r2 < 64 → allowed (code3 0 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 18, r2, r3, r4, r5]) - hH (keyL [0, 18, r2, r3, r4, r5]) +
      hV (keyT [0, 18, r2, r3, r4, r5]) - hV (keyB [0, 18, r2, r3, r4, r5]) + FzF zq [0, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_18 = true := by decide +kernel
  simp only [chkB0_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 19, r2, r3, r4, r5]) - hH (keyL [0, 19, r2, r3, r4, r5]) +
      hV (keyT [0, 19, r2, r3, r4, r5]) - hV (keyB [0, 19, r2, r3, r4, r5]) + FzF zq [0, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_19 :
    ∀ r2, r2 < 64 → allowed (code3 0 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 19, r2, r3, r4, r5]) - hH (keyL [0, 19, r2, r3, r4, r5]) +
      hV (keyT [0, 19, r2, r3, r4, r5]) - hV (keyB [0, 19, r2, r3, r4, r5]) + FzF zq [0, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_19 = true := by decide +kernel
  simp only [chkB0_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 20, r2, r3, r4, r5]) - hH (keyL [0, 20, r2, r3, r4, r5]) +
      hV (keyT [0, 20, r2, r3, r4, r5]) - hV (keyB [0, 20, r2, r3, r4, r5]) + FzF zq [0, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_20 :
    ∀ r2, r2 < 64 → allowed (code3 0 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 20, r2, r3, r4, r5]) - hH (keyL [0, 20, r2, r3, r4, r5]) +
      hV (keyT [0, 20, r2, r3, r4, r5]) - hV (keyB [0, 20, r2, r3, r4, r5]) + FzF zq [0, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_20 = true := by decide +kernel
  simp only [chkB0_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 21, r2, r3, r4, r5]) - hH (keyL [0, 21, r2, r3, r4, r5]) +
      hV (keyT [0, 21, r2, r3, r4, r5]) - hV (keyB [0, 21, r2, r3, r4, r5]) + FzF zq [0, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_21 :
    ∀ r2, r2 < 64 → allowed (code3 0 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 21, r2, r3, r4, r5]) - hH (keyL [0, 21, r2, r3, r4, r5]) +
      hV (keyT [0, 21, r2, r3, r4, r5]) - hV (keyB [0, 21, r2, r3, r4, r5]) + FzF zq [0, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_21 = true := by decide +kernel
  simp only [chkB0_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 22, r2, r3, r4, r5]) - hH (keyL [0, 22, r2, r3, r4, r5]) +
      hV (keyT [0, 22, r2, r3, r4, r5]) - hV (keyB [0, 22, r2, r3, r4, r5]) + FzF zq [0, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_22 :
    ∀ r2, r2 < 64 → allowed (code3 0 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 22, r2, r3, r4, r5]) - hH (keyL [0, 22, r2, r3, r4, r5]) +
      hV (keyT [0, 22, r2, r3, r4, r5]) - hV (keyB [0, 22, r2, r3, r4, r5]) + FzF zq [0, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_22 = true := by decide +kernel
  simp only [chkB0_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 23, r2, r3, r4, r5]) - hH (keyL [0, 23, r2, r3, r4, r5]) +
      hV (keyT [0, 23, r2, r3, r4, r5]) - hV (keyB [0, 23, r2, r3, r4, r5]) + FzF zq [0, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_23 :
    ∀ r2, r2 < 64 → allowed (code3 0 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 23, r2, r3, r4, r5]) - hH (keyL [0, 23, r2, r3, r4, r5]) +
      hV (keyT [0, 23, r2, r3, r4, r5]) - hV (keyB [0, 23, r2, r3, r4, r5]) + FzF zq [0, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_23 = true := by decide +kernel
  simp only [chkB0_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 24, r2, r3, r4, r5]) - hH (keyL [0, 24, r2, r3, r4, r5]) +
      hV (keyT [0, 24, r2, r3, r4, r5]) - hV (keyB [0, 24, r2, r3, r4, r5]) + FzF zq [0, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_24 :
    ∀ r2, r2 < 64 → allowed (code3 0 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 24, r2, r3, r4, r5]) - hH (keyL [0, 24, r2, r3, r4, r5]) +
      hV (keyT [0, 24, r2, r3, r4, r5]) - hV (keyB [0, 24, r2, r3, r4, r5]) + FzF zq [0, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_24 = true := by decide +kernel
  simp only [chkB0_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 25, r2, r3, r4, r5]) - hH (keyL [0, 25, r2, r3, r4, r5]) +
      hV (keyT [0, 25, r2, r3, r4, r5]) - hV (keyB [0, 25, r2, r3, r4, r5]) + FzF zq [0, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_25 :
    ∀ r2, r2 < 64 → allowed (code3 0 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 25, r2, r3, r4, r5]) - hH (keyL [0, 25, r2, r3, r4, r5]) +
      hV (keyT [0, 25, r2, r3, r4, r5]) - hV (keyB [0, 25, r2, r3, r4, r5]) + FzF zq [0, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_25 = true := by decide +kernel
  simp only [chkB0_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 26, r2, r3, r4, r5]) - hH (keyL [0, 26, r2, r3, r4, r5]) +
      hV (keyT [0, 26, r2, r3, r4, r5]) - hV (keyB [0, 26, r2, r3, r4, r5]) + FzF zq [0, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_26 :
    ∀ r2, r2 < 64 → allowed (code3 0 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 26, r2, r3, r4, r5]) - hH (keyL [0, 26, r2, r3, r4, r5]) +
      hV (keyT [0, 26, r2, r3, r4, r5]) - hV (keyB [0, 26, r2, r3, r4, r5]) + FzF zq [0, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_26 = true := by decide +kernel
  simp only [chkB0_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 27, r2, r3, r4, r5]) - hH (keyL [0, 27, r2, r3, r4, r5]) +
      hV (keyT [0, 27, r2, r3, r4, r5]) - hV (keyB [0, 27, r2, r3, r4, r5]) + FzF zq [0, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_27 :
    ∀ r2, r2 < 64 → allowed (code3 0 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 27, r2, r3, r4, r5]) - hH (keyL [0, 27, r2, r3, r4, r5]) +
      hV (keyT [0, 27, r2, r3, r4, r5]) - hV (keyB [0, 27, r2, r3, r4, r5]) + FzF zq [0, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_27 = true := by decide +kernel
  simp only [chkB0_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 28, r2, r3, r4, r5]) - hH (keyL [0, 28, r2, r3, r4, r5]) +
      hV (keyT [0, 28, r2, r3, r4, r5]) - hV (keyB [0, 28, r2, r3, r4, r5]) + FzF zq [0, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_28 :
    ∀ r2, r2 < 64 → allowed (code3 0 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 28, r2, r3, r4, r5]) - hH (keyL [0, 28, r2, r3, r4, r5]) +
      hV (keyT [0, 28, r2, r3, r4, r5]) - hV (keyB [0, 28, r2, r3, r4, r5]) + FzF zq [0, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_28 = true := by decide +kernel
  simp only [chkB0_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 29, r2, r3, r4, r5]) - hH (keyL [0, 29, r2, r3, r4, r5]) +
      hV (keyT [0, 29, r2, r3, r4, r5]) - hV (keyB [0, 29, r2, r3, r4, r5]) + FzF zq [0, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_29 :
    ∀ r2, r2 < 64 → allowed (code3 0 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 29, r2, r3, r4, r5]) - hH (keyL [0, 29, r2, r3, r4, r5]) +
      hV (keyT [0, 29, r2, r3, r4, r5]) - hV (keyB [0, 29, r2, r3, r4, r5]) + FzF zq [0, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_29 = true := by decide +kernel
  simp only [chkB0_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 30, r2, r3, r4, r5]) - hH (keyL [0, 30, r2, r3, r4, r5]) +
      hV (keyT [0, 30, r2, r3, r4, r5]) - hV (keyB [0, 30, r2, r3, r4, r5]) + FzF zq [0, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_30 :
    ∀ r2, r2 < 64 → allowed (code3 0 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 30, r2, r3, r4, r5]) - hH (keyL [0, 30, r2, r3, r4, r5]) +
      hV (keyT [0, 30, r2, r3, r4, r5]) - hV (keyB [0, 30, r2, r3, r4, r5]) + FzF zq [0, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_30 = true := by decide +kernel
  simp only [chkB0_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 31, r2, r3, r4, r5]) - hH (keyL [0, 31, r2, r3, r4, r5]) +
      hV (keyT [0, 31, r2, r3, r4, r5]) - hV (keyB [0, 31, r2, r3, r4, r5]) + FzF zq [0, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_31 :
    ∀ r2, r2 < 64 → allowed (code3 0 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 31, r2, r3, r4, r5]) - hH (keyL [0, 31, r2, r3, r4, r5]) +
      hV (keyT [0, 31, r2, r3, r4, r5]) - hV (keyB [0, 31, r2, r3, r4, r5]) + FzF zq [0, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_31 = true := by decide +kernel
  simp only [chkB0_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 32, r2, r3, r4, r5]) - hH (keyL [0, 32, r2, r3, r4, r5]) +
      hV (keyT [0, 32, r2, r3, r4, r5]) - hV (keyB [0, 32, r2, r3, r4, r5]) + FzF zq [0, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_32 :
    ∀ r2, r2 < 64 → allowed (code3 0 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 32, r2, r3, r4, r5]) - hH (keyL [0, 32, r2, r3, r4, r5]) +
      hV (keyT [0, 32, r2, r3, r4, r5]) - hV (keyB [0, 32, r2, r3, r4, r5]) + FzF zq [0, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_32 = true := by decide +kernel
  simp only [chkB0_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 33, r2, r3, r4, r5]) - hH (keyL [0, 33, r2, r3, r4, r5]) +
      hV (keyT [0, 33, r2, r3, r4, r5]) - hV (keyB [0, 33, r2, r3, r4, r5]) + FzF zq [0, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_33 :
    ∀ r2, r2 < 64 → allowed (code3 0 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 33, r2, r3, r4, r5]) - hH (keyL [0, 33, r2, r3, r4, r5]) +
      hV (keyT [0, 33, r2, r3, r4, r5]) - hV (keyB [0, 33, r2, r3, r4, r5]) + FzF zq [0, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_33 = true := by decide +kernel
  simp only [chkB0_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 34, r2, r3, r4, r5]) - hH (keyL [0, 34, r2, r3, r4, r5]) +
      hV (keyT [0, 34, r2, r3, r4, r5]) - hV (keyB [0, 34, r2, r3, r4, r5]) + FzF zq [0, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_34 :
    ∀ r2, r2 < 64 → allowed (code3 0 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 34, r2, r3, r4, r5]) - hH (keyL [0, 34, r2, r3, r4, r5]) +
      hV (keyT [0, 34, r2, r3, r4, r5]) - hV (keyB [0, 34, r2, r3, r4, r5]) + FzF zq [0, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_34 = true := by decide +kernel
  simp only [chkB0_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 35, r2, r3, r4, r5]) - hH (keyL [0, 35, r2, r3, r4, r5]) +
      hV (keyT [0, 35, r2, r3, r4, r5]) - hV (keyB [0, 35, r2, r3, r4, r5]) + FzF zq [0, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_35 :
    ∀ r2, r2 < 64 → allowed (code3 0 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 35, r2, r3, r4, r5]) - hH (keyL [0, 35, r2, r3, r4, r5]) +
      hV (keyT [0, 35, r2, r3, r4, r5]) - hV (keyB [0, 35, r2, r3, r4, r5]) + FzF zq [0, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_35 = true := by decide +kernel
  simp only [chkB0_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 36, r2, r3, r4, r5]) - hH (keyL [0, 36, r2, r3, r4, r5]) +
      hV (keyT [0, 36, r2, r3, r4, r5]) - hV (keyB [0, 36, r2, r3, r4, r5]) + FzF zq [0, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_36 :
    ∀ r2, r2 < 64 → allowed (code3 0 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 36, r2, r3, r4, r5]) - hH (keyL [0, 36, r2, r3, r4, r5]) +
      hV (keyT [0, 36, r2, r3, r4, r5]) - hV (keyB [0, 36, r2, r3, r4, r5]) + FzF zq [0, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_36 = true := by decide +kernel
  simp only [chkB0_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 37, r2, r3, r4, r5]) - hH (keyL [0, 37, r2, r3, r4, r5]) +
      hV (keyT [0, 37, r2, r3, r4, r5]) - hV (keyB [0, 37, r2, r3, r4, r5]) + FzF zq [0, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_37 :
    ∀ r2, r2 < 64 → allowed (code3 0 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 37, r2, r3, r4, r5]) - hH (keyL [0, 37, r2, r3, r4, r5]) +
      hV (keyT [0, 37, r2, r3, r4, r5]) - hV (keyB [0, 37, r2, r3, r4, r5]) + FzF zq [0, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_37 = true := by decide +kernel
  simp only [chkB0_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 38, r2, r3, r4, r5]) - hH (keyL [0, 38, r2, r3, r4, r5]) +
      hV (keyT [0, 38, r2, r3, r4, r5]) - hV (keyB [0, 38, r2, r3, r4, r5]) + FzF zq [0, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_38 :
    ∀ r2, r2 < 64 → allowed (code3 0 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 38, r2, r3, r4, r5]) - hH (keyL [0, 38, r2, r3, r4, r5]) +
      hV (keyT [0, 38, r2, r3, r4, r5]) - hV (keyB [0, 38, r2, r3, r4, r5]) + FzF zq [0, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_38 = true := by decide +kernel
  simp only [chkB0_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 39, r2, r3, r4, r5]) - hH (keyL [0, 39, r2, r3, r4, r5]) +
      hV (keyT [0, 39, r2, r3, r4, r5]) - hV (keyB [0, 39, r2, r3, r4, r5]) + FzF zq [0, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_39 :
    ∀ r2, r2 < 64 → allowed (code3 0 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 39, r2, r3, r4, r5]) - hH (keyL [0, 39, r2, r3, r4, r5]) +
      hV (keyT [0, 39, r2, r3, r4, r5]) - hV (keyB [0, 39, r2, r3, r4, r5]) + FzF zq [0, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_39 = true := by decide +kernel
  simp only [chkB0_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 40, r2, r3, r4, r5]) - hH (keyL [0, 40, r2, r3, r4, r5]) +
      hV (keyT [0, 40, r2, r3, r4, r5]) - hV (keyB [0, 40, r2, r3, r4, r5]) + FzF zq [0, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_40 :
    ∀ r2, r2 < 64 → allowed (code3 0 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 40, r2, r3, r4, r5]) - hH (keyL [0, 40, r2, r3, r4, r5]) +
      hV (keyT [0, 40, r2, r3, r4, r5]) - hV (keyB [0, 40, r2, r3, r4, r5]) + FzF zq [0, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_40 = true := by decide +kernel
  simp only [chkB0_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 41, r2, r3, r4, r5]) - hH (keyL [0, 41, r2, r3, r4, r5]) +
      hV (keyT [0, 41, r2, r3, r4, r5]) - hV (keyB [0, 41, r2, r3, r4, r5]) + FzF zq [0, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_41 :
    ∀ r2, r2 < 64 → allowed (code3 0 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 41, r2, r3, r4, r5]) - hH (keyL [0, 41, r2, r3, r4, r5]) +
      hV (keyT [0, 41, r2, r3, r4, r5]) - hV (keyB [0, 41, r2, r3, r4, r5]) + FzF zq [0, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_41 = true := by decide +kernel
  simp only [chkB0_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 42, r2, r3, r4, r5]) - hH (keyL [0, 42, r2, r3, r4, r5]) +
      hV (keyT [0, 42, r2, r3, r4, r5]) - hV (keyB [0, 42, r2, r3, r4, r5]) + FzF zq [0, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_42 :
    ∀ r2, r2 < 64 → allowed (code3 0 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 42, r2, r3, r4, r5]) - hH (keyL [0, 42, r2, r3, r4, r5]) +
      hV (keyT [0, 42, r2, r3, r4, r5]) - hV (keyB [0, 42, r2, r3, r4, r5]) + FzF zq [0, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_42 = true := by decide +kernel
  simp only [chkB0_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 43, r2, r3, r4, r5]) - hH (keyL [0, 43, r2, r3, r4, r5]) +
      hV (keyT [0, 43, r2, r3, r4, r5]) - hV (keyB [0, 43, r2, r3, r4, r5]) + FzF zq [0, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_43 :
    ∀ r2, r2 < 64 → allowed (code3 0 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 43, r2, r3, r4, r5]) - hH (keyL [0, 43, r2, r3, r4, r5]) +
      hV (keyT [0, 43, r2, r3, r4, r5]) - hV (keyB [0, 43, r2, r3, r4, r5]) + FzF zq [0, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_43 = true := by decide +kernel
  simp only [chkB0_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 44, r2, r3, r4, r5]) - hH (keyL [0, 44, r2, r3, r4, r5]) +
      hV (keyT [0, 44, r2, r3, r4, r5]) - hV (keyB [0, 44, r2, r3, r4, r5]) + FzF zq [0, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_44 :
    ∀ r2, r2 < 64 → allowed (code3 0 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 44, r2, r3, r4, r5]) - hH (keyL [0, 44, r2, r3, r4, r5]) +
      hV (keyT [0, 44, r2, r3, r4, r5]) - hV (keyB [0, 44, r2, r3, r4, r5]) + FzF zq [0, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_44 = true := by decide +kernel
  simp only [chkB0_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 45, r2, r3, r4, r5]) - hH (keyL [0, 45, r2, r3, r4, r5]) +
      hV (keyT [0, 45, r2, r3, r4, r5]) - hV (keyB [0, 45, r2, r3, r4, r5]) + FzF zq [0, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_45 :
    ∀ r2, r2 < 64 → allowed (code3 0 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 45, r2, r3, r4, r5]) - hH (keyL [0, 45, r2, r3, r4, r5]) +
      hV (keyT [0, 45, r2, r3, r4, r5]) - hV (keyB [0, 45, r2, r3, r4, r5]) + FzF zq [0, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_45 = true := by decide +kernel
  simp only [chkB0_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 46, r2, r3, r4, r5]) - hH (keyL [0, 46, r2, r3, r4, r5]) +
      hV (keyT [0, 46, r2, r3, r4, r5]) - hV (keyB [0, 46, r2, r3, r4, r5]) + FzF zq [0, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_46 :
    ∀ r2, r2 < 64 → allowed (code3 0 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 46, r2, r3, r4, r5]) - hH (keyL [0, 46, r2, r3, r4, r5]) +
      hV (keyT [0, 46, r2, r3, r4, r5]) - hV (keyB [0, 46, r2, r3, r4, r5]) + FzF zq [0, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_46 = true := by decide +kernel
  simp only [chkB0_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 47, r2, r3, r4, r5]) - hH (keyL [0, 47, r2, r3, r4, r5]) +
      hV (keyT [0, 47, r2, r3, r4, r5]) - hV (keyB [0, 47, r2, r3, r4, r5]) + FzF zq [0, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_47 :
    ∀ r2, r2 < 64 → allowed (code3 0 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 47, r2, r3, r4, r5]) - hH (keyL [0, 47, r2, r3, r4, r5]) +
      hV (keyT [0, 47, r2, r3, r4, r5]) - hV (keyB [0, 47, r2, r3, r4, r5]) + FzF zq [0, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_47 = true := by decide +kernel
  simp only [chkB0_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 48, r2, r3, r4, r5]) - hH (keyL [0, 48, r2, r3, r4, r5]) +
      hV (keyT [0, 48, r2, r3, r4, r5]) - hV (keyB [0, 48, r2, r3, r4, r5]) + FzF zq [0, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_48 :
    ∀ r2, r2 < 64 → allowed (code3 0 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 48, r2, r3, r4, r5]) - hH (keyL [0, 48, r2, r3, r4, r5]) +
      hV (keyT [0, 48, r2, r3, r4, r5]) - hV (keyB [0, 48, r2, r3, r4, r5]) + FzF zq [0, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_48 = true := by decide +kernel
  simp only [chkB0_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 49, r2, r3, r4, r5]) - hH (keyL [0, 49, r2, r3, r4, r5]) +
      hV (keyT [0, 49, r2, r3, r4, r5]) - hV (keyB [0, 49, r2, r3, r4, r5]) + FzF zq [0, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_49 :
    ∀ r2, r2 < 64 → allowed (code3 0 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 49, r2, r3, r4, r5]) - hH (keyL [0, 49, r2, r3, r4, r5]) +
      hV (keyT [0, 49, r2, r3, r4, r5]) - hV (keyB [0, 49, r2, r3, r4, r5]) + FzF zq [0, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_49 = true := by decide +kernel
  simp only [chkB0_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 50, r2, r3, r4, r5]) - hH (keyL [0, 50, r2, r3, r4, r5]) +
      hV (keyT [0, 50, r2, r3, r4, r5]) - hV (keyB [0, 50, r2, r3, r4, r5]) + FzF zq [0, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_50 :
    ∀ r2, r2 < 64 → allowed (code3 0 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 50, r2, r3, r4, r5]) - hH (keyL [0, 50, r2, r3, r4, r5]) +
      hV (keyT [0, 50, r2, r3, r4, r5]) - hV (keyB [0, 50, r2, r3, r4, r5]) + FzF zq [0, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_50 = true := by decide +kernel
  simp only [chkB0_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 51, r2, r3, r4, r5]) - hH (keyL [0, 51, r2, r3, r4, r5]) +
      hV (keyT [0, 51, r2, r3, r4, r5]) - hV (keyB [0, 51, r2, r3, r4, r5]) + FzF zq [0, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_51 :
    ∀ r2, r2 < 64 → allowed (code3 0 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 51, r2, r3, r4, r5]) - hH (keyL [0, 51, r2, r3, r4, r5]) +
      hV (keyT [0, 51, r2, r3, r4, r5]) - hV (keyB [0, 51, r2, r3, r4, r5]) + FzF zq [0, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_51 = true := by decide +kernel
  simp only [chkB0_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 52, r2, r3, r4, r5]) - hH (keyL [0, 52, r2, r3, r4, r5]) +
      hV (keyT [0, 52, r2, r3, r4, r5]) - hV (keyB [0, 52, r2, r3, r4, r5]) + FzF zq [0, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_52 :
    ∀ r2, r2 < 64 → allowed (code3 0 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 52, r2, r3, r4, r5]) - hH (keyL [0, 52, r2, r3, r4, r5]) +
      hV (keyT [0, 52, r2, r3, r4, r5]) - hV (keyB [0, 52, r2, r3, r4, r5]) + FzF zq [0, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_52 = true := by decide +kernel
  simp only [chkB0_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 53, r2, r3, r4, r5]) - hH (keyL [0, 53, r2, r3, r4, r5]) +
      hV (keyT [0, 53, r2, r3, r4, r5]) - hV (keyB [0, 53, r2, r3, r4, r5]) + FzF zq [0, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_53 :
    ∀ r2, r2 < 64 → allowed (code3 0 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 53, r2, r3, r4, r5]) - hH (keyL [0, 53, r2, r3, r4, r5]) +
      hV (keyT [0, 53, r2, r3, r4, r5]) - hV (keyB [0, 53, r2, r3, r4, r5]) + FzF zq [0, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_53 = true := by decide +kernel
  simp only [chkB0_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 54, r2, r3, r4, r5]) - hH (keyL [0, 54, r2, r3, r4, r5]) +
      hV (keyT [0, 54, r2, r3, r4, r5]) - hV (keyB [0, 54, r2, r3, r4, r5]) + FzF zq [0, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_54 :
    ∀ r2, r2 < 64 → allowed (code3 0 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 54, r2, r3, r4, r5]) - hH (keyL [0, 54, r2, r3, r4, r5]) +
      hV (keyT [0, 54, r2, r3, r4, r5]) - hV (keyB [0, 54, r2, r3, r4, r5]) + FzF zq [0, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_54 = true := by decide +kernel
  simp only [chkB0_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 55, r2, r3, r4, r5]) - hH (keyL [0, 55, r2, r3, r4, r5]) +
      hV (keyT [0, 55, r2, r3, r4, r5]) - hV (keyB [0, 55, r2, r3, r4, r5]) + FzF zq [0, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_55 :
    ∀ r2, r2 < 64 → allowed (code3 0 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 55, r2, r3, r4, r5]) - hH (keyL [0, 55, r2, r3, r4, r5]) +
      hV (keyT [0, 55, r2, r3, r4, r5]) - hV (keyB [0, 55, r2, r3, r4, r5]) + FzF zq [0, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_55 = true := by decide +kernel
  simp only [chkB0_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 56, r2, r3, r4, r5]) - hH (keyL [0, 56, r2, r3, r4, r5]) +
      hV (keyT [0, 56, r2, r3, r4, r5]) - hV (keyB [0, 56, r2, r3, r4, r5]) + FzF zq [0, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_56 :
    ∀ r2, r2 < 64 → allowed (code3 0 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 56, r2, r3, r4, r5]) - hH (keyL [0, 56, r2, r3, r4, r5]) +
      hV (keyT [0, 56, r2, r3, r4, r5]) - hV (keyB [0, 56, r2, r3, r4, r5]) + FzF zq [0, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_56 = true := by decide +kernel
  simp only [chkB0_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 57, r2, r3, r4, r5]) - hH (keyL [0, 57, r2, r3, r4, r5]) +
      hV (keyT [0, 57, r2, r3, r4, r5]) - hV (keyB [0, 57, r2, r3, r4, r5]) + FzF zq [0, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_57 :
    ∀ r2, r2 < 64 → allowed (code3 0 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 57, r2, r3, r4, r5]) - hH (keyL [0, 57, r2, r3, r4, r5]) +
      hV (keyT [0, 57, r2, r3, r4, r5]) - hV (keyB [0, 57, r2, r3, r4, r5]) + FzF zq [0, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_57 = true := by decide +kernel
  simp only [chkB0_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 58, r2, r3, r4, r5]) - hH (keyL [0, 58, r2, r3, r4, r5]) +
      hV (keyT [0, 58, r2, r3, r4, r5]) - hV (keyB [0, 58, r2, r3, r4, r5]) + FzF zq [0, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_58 :
    ∀ r2, r2 < 64 → allowed (code3 0 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 58, r2, r3, r4, r5]) - hH (keyL [0, 58, r2, r3, r4, r5]) +
      hV (keyT [0, 58, r2, r3, r4, r5]) - hV (keyB [0, 58, r2, r3, r4, r5]) + FzF zq [0, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_58 = true := by decide +kernel
  simp only [chkB0_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 59, r2, r3, r4, r5]) - hH (keyL [0, 59, r2, r3, r4, r5]) +
      hV (keyT [0, 59, r2, r3, r4, r5]) - hV (keyB [0, 59, r2, r3, r4, r5]) + FzF zq [0, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_59 :
    ∀ r2, r2 < 64 → allowed (code3 0 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 59, r2, r3, r4, r5]) - hH (keyL [0, 59, r2, r3, r4, r5]) +
      hV (keyT [0, 59, r2, r3, r4, r5]) - hV (keyB [0, 59, r2, r3, r4, r5]) + FzF zq [0, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_59 = true := by decide +kernel
  simp only [chkB0_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 60, r2, r3, r4, r5]) - hH (keyL [0, 60, r2, r3, r4, r5]) +
      hV (keyT [0, 60, r2, r3, r4, r5]) - hV (keyB [0, 60, r2, r3, r4, r5]) + FzF zq [0, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_60 :
    ∀ r2, r2 < 64 → allowed (code3 0 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 60, r2, r3, r4, r5]) - hH (keyL [0, 60, r2, r3, r4, r5]) +
      hV (keyT [0, 60, r2, r3, r4, r5]) - hV (keyB [0, 60, r2, r3, r4, r5]) + FzF zq [0, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_60 = true := by decide +kernel
  simp only [chkB0_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 61, r2, r3, r4, r5]) - hH (keyL [0, 61, r2, r3, r4, r5]) +
      hV (keyT [0, 61, r2, r3, r4, r5]) - hV (keyB [0, 61, r2, r3, r4, r5]) + FzF zq [0, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_61 :
    ∀ r2, r2 < 64 → allowed (code3 0 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 61, r2, r3, r4, r5]) - hH (keyL [0, 61, r2, r3, r4, r5]) +
      hV (keyT [0, 61, r2, r3, r4, r5]) - hV (keyB [0, 61, r2, r3, r4, r5]) + FzF zq [0, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_61 = true := by decide +kernel
  simp only [chkB0_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 62, r2, r3, r4, r5]) - hH (keyL [0, 62, r2, r3, r4, r5]) +
      hV (keyT [0, 62, r2, r3, r4, r5]) - hV (keyB [0, 62, r2, r3, r4, r5]) + FzF zq [0, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_62 :
    ∀ r2, r2 < 64 → allowed (code3 0 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 62, r2, r3, r4, r5]) - hH (keyL [0, 62, r2, r3, r4, r5]) +
      hV (keyT [0, 62, r2, r3, r4, r5]) - hV (keyB [0, 62, r2, r3, r4, r5]) + FzF zq [0, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_62 = true := by decide +kernel
  simp only [chkB0_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB0_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 0 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [0, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 63, r2, r3, r4, r5]) - hH (keyL [0, 63, r2, r3, r4, r5]) +
      hV (keyT [0, 63, r2, r3, r4, r5]) - hV (keyB [0, 63, r2, r3, r4, r5]) + FzF zq [0, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk0_63 :
    ∀ r2, r2 < 64 → allowed (code3 0 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, 63, r2, r3, r4, r5]) - hH (keyL [0, 63, r2, r3, r4, r5]) +
      hV (keyT [0, 63, r2, r3, r4, r5]) - hV (keyB [0, 63, r2, r3, r4, r5]) + FzF zq [0, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB0_63 = true := by decide +kernel
  simp only [chkB0_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 0 satisfies the certificate inequality. -/
theorem chk0 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 0 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [0, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [0, r1, r2, r3, r4, r5]) - hH (keyL [0, r1, r2, r3, r4, r5]) +
      hV (keyT [0, r1, r2, r3, r4, r5]) - hV (keyB [0, r1, r2, r3, r4, r5]) + FzF zq [0, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk0_0
  · exact chk0_1
  · exact chk0_2
  · exact chk0_3
  · exact chk0_4
  · exact chk0_5
  · exact chk0_6
  · exact chk0_7
  · exact chk0_8
  · exact chk0_9
  · exact chk0_10
  · exact chk0_11
  · exact chk0_12
  · exact chk0_13
  · exact chk0_14
  · exact chk0_15
  · exact chk0_16
  · exact chk0_17
  · exact chk0_18
  · exact chk0_19
  · exact chk0_20
  · exact chk0_21
  · exact chk0_22
  · exact chk0_23
  · exact chk0_24
  · exact chk0_25
  · exact chk0_26
  · exact chk0_27
  · exact chk0_28
  · exact chk0_29
  · exact chk0_30
  · exact chk0_31
  · exact chk0_32
  · exact chk0_33
  · exact chk0_34
  · exact chk0_35
  · exact chk0_36
  · exact chk0_37
  · exact chk0_38
  · exact chk0_39
  · exact chk0_40
  · exact chk0_41
  · exact chk0_42
  · exact chk0_43
  · exact chk0_44
  · exact chk0_45
  · exact chk0_46
  · exact chk0_47
  · exact chk0_48
  · exact chk0_49
  · exact chk0_50
  · exact chk0_51
  · exact chk0_52
  · exact chk0_53
  · exact chk0_54
  · exact chk0_55
  · exact chk0_56
  · exact chk0_57
  · exact chk0_58
  · exact chk0_59
  · exact chk0_60
  · exact chk0_61
  · exact chk0_62
  · exact chk0_63

end ThinCoupled.Proto6
