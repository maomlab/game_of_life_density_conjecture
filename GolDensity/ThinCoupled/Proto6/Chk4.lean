import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB4_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 0, r2, r3, r4, r5]) - hH (keyL [4, 0, r2, r3, r4, r5]) +
      hV (keyT [4, 0, r2, r3, r4, r5]) - hV (keyB [4, 0, r2, r3, r4, r5]) + FzF zq [4, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_0 :
    ∀ r2, r2 < 64 → allowed (code3 4 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 0, r2, r3, r4, r5]) - hH (keyL [4, 0, r2, r3, r4, r5]) +
      hV (keyT [4, 0, r2, r3, r4, r5]) - hV (keyB [4, 0, r2, r3, r4, r5]) + FzF zq [4, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_0 = true := by decide +kernel
  simp only [chkB4_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 1, r2, r3, r4, r5]) - hH (keyL [4, 1, r2, r3, r4, r5]) +
      hV (keyT [4, 1, r2, r3, r4, r5]) - hV (keyB [4, 1, r2, r3, r4, r5]) + FzF zq [4, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_1 :
    ∀ r2, r2 < 64 → allowed (code3 4 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 1, r2, r3, r4, r5]) - hH (keyL [4, 1, r2, r3, r4, r5]) +
      hV (keyT [4, 1, r2, r3, r4, r5]) - hV (keyB [4, 1, r2, r3, r4, r5]) + FzF zq [4, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_1 = true := by decide +kernel
  simp only [chkB4_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 2, r2, r3, r4, r5]) - hH (keyL [4, 2, r2, r3, r4, r5]) +
      hV (keyT [4, 2, r2, r3, r4, r5]) - hV (keyB [4, 2, r2, r3, r4, r5]) + FzF zq [4, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_2 :
    ∀ r2, r2 < 64 → allowed (code3 4 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 2, r2, r3, r4, r5]) - hH (keyL [4, 2, r2, r3, r4, r5]) +
      hV (keyT [4, 2, r2, r3, r4, r5]) - hV (keyB [4, 2, r2, r3, r4, r5]) + FzF zq [4, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_2 = true := by decide +kernel
  simp only [chkB4_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 3, r2, r3, r4, r5]) - hH (keyL [4, 3, r2, r3, r4, r5]) +
      hV (keyT [4, 3, r2, r3, r4, r5]) - hV (keyB [4, 3, r2, r3, r4, r5]) + FzF zq [4, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_3 :
    ∀ r2, r2 < 64 → allowed (code3 4 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 3, r2, r3, r4, r5]) - hH (keyL [4, 3, r2, r3, r4, r5]) +
      hV (keyT [4, 3, r2, r3, r4, r5]) - hV (keyB [4, 3, r2, r3, r4, r5]) + FzF zq [4, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_3 = true := by decide +kernel
  simp only [chkB4_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 4, r2, r3, r4, r5]) - hH (keyL [4, 4, r2, r3, r4, r5]) +
      hV (keyT [4, 4, r2, r3, r4, r5]) - hV (keyB [4, 4, r2, r3, r4, r5]) + FzF zq [4, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_4 :
    ∀ r2, r2 < 64 → allowed (code3 4 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 4, r2, r3, r4, r5]) - hH (keyL [4, 4, r2, r3, r4, r5]) +
      hV (keyT [4, 4, r2, r3, r4, r5]) - hV (keyB [4, 4, r2, r3, r4, r5]) + FzF zq [4, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_4 = true := by decide +kernel
  simp only [chkB4_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 5, r2, r3, r4, r5]) - hH (keyL [4, 5, r2, r3, r4, r5]) +
      hV (keyT [4, 5, r2, r3, r4, r5]) - hV (keyB [4, 5, r2, r3, r4, r5]) + FzF zq [4, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_5 :
    ∀ r2, r2 < 64 → allowed (code3 4 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 5, r2, r3, r4, r5]) - hH (keyL [4, 5, r2, r3, r4, r5]) +
      hV (keyT [4, 5, r2, r3, r4, r5]) - hV (keyB [4, 5, r2, r3, r4, r5]) + FzF zq [4, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_5 = true := by decide +kernel
  simp only [chkB4_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 6, r2, r3, r4, r5]) - hH (keyL [4, 6, r2, r3, r4, r5]) +
      hV (keyT [4, 6, r2, r3, r4, r5]) - hV (keyB [4, 6, r2, r3, r4, r5]) + FzF zq [4, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_6 :
    ∀ r2, r2 < 64 → allowed (code3 4 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 6, r2, r3, r4, r5]) - hH (keyL [4, 6, r2, r3, r4, r5]) +
      hV (keyT [4, 6, r2, r3, r4, r5]) - hV (keyB [4, 6, r2, r3, r4, r5]) + FzF zq [4, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_6 = true := by decide +kernel
  simp only [chkB4_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 7, r2, r3, r4, r5]) - hH (keyL [4, 7, r2, r3, r4, r5]) +
      hV (keyT [4, 7, r2, r3, r4, r5]) - hV (keyB [4, 7, r2, r3, r4, r5]) + FzF zq [4, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_7 :
    ∀ r2, r2 < 64 → allowed (code3 4 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 7, r2, r3, r4, r5]) - hH (keyL [4, 7, r2, r3, r4, r5]) +
      hV (keyT [4, 7, r2, r3, r4, r5]) - hV (keyB [4, 7, r2, r3, r4, r5]) + FzF zq [4, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_7 = true := by decide +kernel
  simp only [chkB4_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 8, r2, r3, r4, r5]) - hH (keyL [4, 8, r2, r3, r4, r5]) +
      hV (keyT [4, 8, r2, r3, r4, r5]) - hV (keyB [4, 8, r2, r3, r4, r5]) + FzF zq [4, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_8 :
    ∀ r2, r2 < 64 → allowed (code3 4 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 8, r2, r3, r4, r5]) - hH (keyL [4, 8, r2, r3, r4, r5]) +
      hV (keyT [4, 8, r2, r3, r4, r5]) - hV (keyB [4, 8, r2, r3, r4, r5]) + FzF zq [4, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_8 = true := by decide +kernel
  simp only [chkB4_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 9, r2, r3, r4, r5]) - hH (keyL [4, 9, r2, r3, r4, r5]) +
      hV (keyT [4, 9, r2, r3, r4, r5]) - hV (keyB [4, 9, r2, r3, r4, r5]) + FzF zq [4, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_9 :
    ∀ r2, r2 < 64 → allowed (code3 4 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 9, r2, r3, r4, r5]) - hH (keyL [4, 9, r2, r3, r4, r5]) +
      hV (keyT [4, 9, r2, r3, r4, r5]) - hV (keyB [4, 9, r2, r3, r4, r5]) + FzF zq [4, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_9 = true := by decide +kernel
  simp only [chkB4_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 10, r2, r3, r4, r5]) - hH (keyL [4, 10, r2, r3, r4, r5]) +
      hV (keyT [4, 10, r2, r3, r4, r5]) - hV (keyB [4, 10, r2, r3, r4, r5]) + FzF zq [4, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_10 :
    ∀ r2, r2 < 64 → allowed (code3 4 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 10, r2, r3, r4, r5]) - hH (keyL [4, 10, r2, r3, r4, r5]) +
      hV (keyT [4, 10, r2, r3, r4, r5]) - hV (keyB [4, 10, r2, r3, r4, r5]) + FzF zq [4, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_10 = true := by decide +kernel
  simp only [chkB4_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 11, r2, r3, r4, r5]) - hH (keyL [4, 11, r2, r3, r4, r5]) +
      hV (keyT [4, 11, r2, r3, r4, r5]) - hV (keyB [4, 11, r2, r3, r4, r5]) + FzF zq [4, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_11 :
    ∀ r2, r2 < 64 → allowed (code3 4 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 11, r2, r3, r4, r5]) - hH (keyL [4, 11, r2, r3, r4, r5]) +
      hV (keyT [4, 11, r2, r3, r4, r5]) - hV (keyB [4, 11, r2, r3, r4, r5]) + FzF zq [4, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_11 = true := by decide +kernel
  simp only [chkB4_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 12, r2, r3, r4, r5]) - hH (keyL [4, 12, r2, r3, r4, r5]) +
      hV (keyT [4, 12, r2, r3, r4, r5]) - hV (keyB [4, 12, r2, r3, r4, r5]) + FzF zq [4, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_12 :
    ∀ r2, r2 < 64 → allowed (code3 4 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 12, r2, r3, r4, r5]) - hH (keyL [4, 12, r2, r3, r4, r5]) +
      hV (keyT [4, 12, r2, r3, r4, r5]) - hV (keyB [4, 12, r2, r3, r4, r5]) + FzF zq [4, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_12 = true := by decide +kernel
  simp only [chkB4_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 13, r2, r3, r4, r5]) - hH (keyL [4, 13, r2, r3, r4, r5]) +
      hV (keyT [4, 13, r2, r3, r4, r5]) - hV (keyB [4, 13, r2, r3, r4, r5]) + FzF zq [4, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_13 :
    ∀ r2, r2 < 64 → allowed (code3 4 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 13, r2, r3, r4, r5]) - hH (keyL [4, 13, r2, r3, r4, r5]) +
      hV (keyT [4, 13, r2, r3, r4, r5]) - hV (keyB [4, 13, r2, r3, r4, r5]) + FzF zq [4, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_13 = true := by decide +kernel
  simp only [chkB4_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 14, r2, r3, r4, r5]) - hH (keyL [4, 14, r2, r3, r4, r5]) +
      hV (keyT [4, 14, r2, r3, r4, r5]) - hV (keyB [4, 14, r2, r3, r4, r5]) + FzF zq [4, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_14 :
    ∀ r2, r2 < 64 → allowed (code3 4 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 14, r2, r3, r4, r5]) - hH (keyL [4, 14, r2, r3, r4, r5]) +
      hV (keyT [4, 14, r2, r3, r4, r5]) - hV (keyB [4, 14, r2, r3, r4, r5]) + FzF zq [4, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_14 = true := by decide +kernel
  simp only [chkB4_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 15, r2, r3, r4, r5]) - hH (keyL [4, 15, r2, r3, r4, r5]) +
      hV (keyT [4, 15, r2, r3, r4, r5]) - hV (keyB [4, 15, r2, r3, r4, r5]) + FzF zq [4, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_15 :
    ∀ r2, r2 < 64 → allowed (code3 4 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 15, r2, r3, r4, r5]) - hH (keyL [4, 15, r2, r3, r4, r5]) +
      hV (keyT [4, 15, r2, r3, r4, r5]) - hV (keyB [4, 15, r2, r3, r4, r5]) + FzF zq [4, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_15 = true := by decide +kernel
  simp only [chkB4_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 16, r2, r3, r4, r5]) - hH (keyL [4, 16, r2, r3, r4, r5]) +
      hV (keyT [4, 16, r2, r3, r4, r5]) - hV (keyB [4, 16, r2, r3, r4, r5]) + FzF zq [4, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_16 :
    ∀ r2, r2 < 64 → allowed (code3 4 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 16, r2, r3, r4, r5]) - hH (keyL [4, 16, r2, r3, r4, r5]) +
      hV (keyT [4, 16, r2, r3, r4, r5]) - hV (keyB [4, 16, r2, r3, r4, r5]) + FzF zq [4, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_16 = true := by decide +kernel
  simp only [chkB4_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 17, r2, r3, r4, r5]) - hH (keyL [4, 17, r2, r3, r4, r5]) +
      hV (keyT [4, 17, r2, r3, r4, r5]) - hV (keyB [4, 17, r2, r3, r4, r5]) + FzF zq [4, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_17 :
    ∀ r2, r2 < 64 → allowed (code3 4 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 17, r2, r3, r4, r5]) - hH (keyL [4, 17, r2, r3, r4, r5]) +
      hV (keyT [4, 17, r2, r3, r4, r5]) - hV (keyB [4, 17, r2, r3, r4, r5]) + FzF zq [4, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_17 = true := by decide +kernel
  simp only [chkB4_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 18, r2, r3, r4, r5]) - hH (keyL [4, 18, r2, r3, r4, r5]) +
      hV (keyT [4, 18, r2, r3, r4, r5]) - hV (keyB [4, 18, r2, r3, r4, r5]) + FzF zq [4, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_18 :
    ∀ r2, r2 < 64 → allowed (code3 4 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 18, r2, r3, r4, r5]) - hH (keyL [4, 18, r2, r3, r4, r5]) +
      hV (keyT [4, 18, r2, r3, r4, r5]) - hV (keyB [4, 18, r2, r3, r4, r5]) + FzF zq [4, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_18 = true := by decide +kernel
  simp only [chkB4_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 19, r2, r3, r4, r5]) - hH (keyL [4, 19, r2, r3, r4, r5]) +
      hV (keyT [4, 19, r2, r3, r4, r5]) - hV (keyB [4, 19, r2, r3, r4, r5]) + FzF zq [4, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_19 :
    ∀ r2, r2 < 64 → allowed (code3 4 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 19, r2, r3, r4, r5]) - hH (keyL [4, 19, r2, r3, r4, r5]) +
      hV (keyT [4, 19, r2, r3, r4, r5]) - hV (keyB [4, 19, r2, r3, r4, r5]) + FzF zq [4, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_19 = true := by decide +kernel
  simp only [chkB4_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 20, r2, r3, r4, r5]) - hH (keyL [4, 20, r2, r3, r4, r5]) +
      hV (keyT [4, 20, r2, r3, r4, r5]) - hV (keyB [4, 20, r2, r3, r4, r5]) + FzF zq [4, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_20 :
    ∀ r2, r2 < 64 → allowed (code3 4 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 20, r2, r3, r4, r5]) - hH (keyL [4, 20, r2, r3, r4, r5]) +
      hV (keyT [4, 20, r2, r3, r4, r5]) - hV (keyB [4, 20, r2, r3, r4, r5]) + FzF zq [4, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_20 = true := by decide +kernel
  simp only [chkB4_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 21, r2, r3, r4, r5]) - hH (keyL [4, 21, r2, r3, r4, r5]) +
      hV (keyT [4, 21, r2, r3, r4, r5]) - hV (keyB [4, 21, r2, r3, r4, r5]) + FzF zq [4, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_21 :
    ∀ r2, r2 < 64 → allowed (code3 4 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 21, r2, r3, r4, r5]) - hH (keyL [4, 21, r2, r3, r4, r5]) +
      hV (keyT [4, 21, r2, r3, r4, r5]) - hV (keyB [4, 21, r2, r3, r4, r5]) + FzF zq [4, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_21 = true := by decide +kernel
  simp only [chkB4_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 22, r2, r3, r4, r5]) - hH (keyL [4, 22, r2, r3, r4, r5]) +
      hV (keyT [4, 22, r2, r3, r4, r5]) - hV (keyB [4, 22, r2, r3, r4, r5]) + FzF zq [4, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_22 :
    ∀ r2, r2 < 64 → allowed (code3 4 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 22, r2, r3, r4, r5]) - hH (keyL [4, 22, r2, r3, r4, r5]) +
      hV (keyT [4, 22, r2, r3, r4, r5]) - hV (keyB [4, 22, r2, r3, r4, r5]) + FzF zq [4, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_22 = true := by decide +kernel
  simp only [chkB4_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 23, r2, r3, r4, r5]) - hH (keyL [4, 23, r2, r3, r4, r5]) +
      hV (keyT [4, 23, r2, r3, r4, r5]) - hV (keyB [4, 23, r2, r3, r4, r5]) + FzF zq [4, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_23 :
    ∀ r2, r2 < 64 → allowed (code3 4 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 23, r2, r3, r4, r5]) - hH (keyL [4, 23, r2, r3, r4, r5]) +
      hV (keyT [4, 23, r2, r3, r4, r5]) - hV (keyB [4, 23, r2, r3, r4, r5]) + FzF zq [4, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_23 = true := by decide +kernel
  simp only [chkB4_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 24, r2, r3, r4, r5]) - hH (keyL [4, 24, r2, r3, r4, r5]) +
      hV (keyT [4, 24, r2, r3, r4, r5]) - hV (keyB [4, 24, r2, r3, r4, r5]) + FzF zq [4, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_24 :
    ∀ r2, r2 < 64 → allowed (code3 4 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 24, r2, r3, r4, r5]) - hH (keyL [4, 24, r2, r3, r4, r5]) +
      hV (keyT [4, 24, r2, r3, r4, r5]) - hV (keyB [4, 24, r2, r3, r4, r5]) + FzF zq [4, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_24 = true := by decide +kernel
  simp only [chkB4_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 25, r2, r3, r4, r5]) - hH (keyL [4, 25, r2, r3, r4, r5]) +
      hV (keyT [4, 25, r2, r3, r4, r5]) - hV (keyB [4, 25, r2, r3, r4, r5]) + FzF zq [4, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_25 :
    ∀ r2, r2 < 64 → allowed (code3 4 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 25, r2, r3, r4, r5]) - hH (keyL [4, 25, r2, r3, r4, r5]) +
      hV (keyT [4, 25, r2, r3, r4, r5]) - hV (keyB [4, 25, r2, r3, r4, r5]) + FzF zq [4, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_25 = true := by decide +kernel
  simp only [chkB4_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 26, r2, r3, r4, r5]) - hH (keyL [4, 26, r2, r3, r4, r5]) +
      hV (keyT [4, 26, r2, r3, r4, r5]) - hV (keyB [4, 26, r2, r3, r4, r5]) + FzF zq [4, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_26 :
    ∀ r2, r2 < 64 → allowed (code3 4 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 26, r2, r3, r4, r5]) - hH (keyL [4, 26, r2, r3, r4, r5]) +
      hV (keyT [4, 26, r2, r3, r4, r5]) - hV (keyB [4, 26, r2, r3, r4, r5]) + FzF zq [4, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_26 = true := by decide +kernel
  simp only [chkB4_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 27, r2, r3, r4, r5]) - hH (keyL [4, 27, r2, r3, r4, r5]) +
      hV (keyT [4, 27, r2, r3, r4, r5]) - hV (keyB [4, 27, r2, r3, r4, r5]) + FzF zq [4, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_27 :
    ∀ r2, r2 < 64 → allowed (code3 4 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 27, r2, r3, r4, r5]) - hH (keyL [4, 27, r2, r3, r4, r5]) +
      hV (keyT [4, 27, r2, r3, r4, r5]) - hV (keyB [4, 27, r2, r3, r4, r5]) + FzF zq [4, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_27 = true := by decide +kernel
  simp only [chkB4_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 28, r2, r3, r4, r5]) - hH (keyL [4, 28, r2, r3, r4, r5]) +
      hV (keyT [4, 28, r2, r3, r4, r5]) - hV (keyB [4, 28, r2, r3, r4, r5]) + FzF zq [4, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_28 :
    ∀ r2, r2 < 64 → allowed (code3 4 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 28, r2, r3, r4, r5]) - hH (keyL [4, 28, r2, r3, r4, r5]) +
      hV (keyT [4, 28, r2, r3, r4, r5]) - hV (keyB [4, 28, r2, r3, r4, r5]) + FzF zq [4, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_28 = true := by decide +kernel
  simp only [chkB4_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 29, r2, r3, r4, r5]) - hH (keyL [4, 29, r2, r3, r4, r5]) +
      hV (keyT [4, 29, r2, r3, r4, r5]) - hV (keyB [4, 29, r2, r3, r4, r5]) + FzF zq [4, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_29 :
    ∀ r2, r2 < 64 → allowed (code3 4 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 29, r2, r3, r4, r5]) - hH (keyL [4, 29, r2, r3, r4, r5]) +
      hV (keyT [4, 29, r2, r3, r4, r5]) - hV (keyB [4, 29, r2, r3, r4, r5]) + FzF zq [4, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_29 = true := by decide +kernel
  simp only [chkB4_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 30, r2, r3, r4, r5]) - hH (keyL [4, 30, r2, r3, r4, r5]) +
      hV (keyT [4, 30, r2, r3, r4, r5]) - hV (keyB [4, 30, r2, r3, r4, r5]) + FzF zq [4, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_30 :
    ∀ r2, r2 < 64 → allowed (code3 4 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 30, r2, r3, r4, r5]) - hH (keyL [4, 30, r2, r3, r4, r5]) +
      hV (keyT [4, 30, r2, r3, r4, r5]) - hV (keyB [4, 30, r2, r3, r4, r5]) + FzF zq [4, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_30 = true := by decide +kernel
  simp only [chkB4_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 31, r2, r3, r4, r5]) - hH (keyL [4, 31, r2, r3, r4, r5]) +
      hV (keyT [4, 31, r2, r3, r4, r5]) - hV (keyB [4, 31, r2, r3, r4, r5]) + FzF zq [4, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_31 :
    ∀ r2, r2 < 64 → allowed (code3 4 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 31, r2, r3, r4, r5]) - hH (keyL [4, 31, r2, r3, r4, r5]) +
      hV (keyT [4, 31, r2, r3, r4, r5]) - hV (keyB [4, 31, r2, r3, r4, r5]) + FzF zq [4, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_31 = true := by decide +kernel
  simp only [chkB4_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 32, r2, r3, r4, r5]) - hH (keyL [4, 32, r2, r3, r4, r5]) +
      hV (keyT [4, 32, r2, r3, r4, r5]) - hV (keyB [4, 32, r2, r3, r4, r5]) + FzF zq [4, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_32 :
    ∀ r2, r2 < 64 → allowed (code3 4 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 32, r2, r3, r4, r5]) - hH (keyL [4, 32, r2, r3, r4, r5]) +
      hV (keyT [4, 32, r2, r3, r4, r5]) - hV (keyB [4, 32, r2, r3, r4, r5]) + FzF zq [4, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_32 = true := by decide +kernel
  simp only [chkB4_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 33, r2, r3, r4, r5]) - hH (keyL [4, 33, r2, r3, r4, r5]) +
      hV (keyT [4, 33, r2, r3, r4, r5]) - hV (keyB [4, 33, r2, r3, r4, r5]) + FzF zq [4, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_33 :
    ∀ r2, r2 < 64 → allowed (code3 4 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 33, r2, r3, r4, r5]) - hH (keyL [4, 33, r2, r3, r4, r5]) +
      hV (keyT [4, 33, r2, r3, r4, r5]) - hV (keyB [4, 33, r2, r3, r4, r5]) + FzF zq [4, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_33 = true := by decide +kernel
  simp only [chkB4_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 34, r2, r3, r4, r5]) - hH (keyL [4, 34, r2, r3, r4, r5]) +
      hV (keyT [4, 34, r2, r3, r4, r5]) - hV (keyB [4, 34, r2, r3, r4, r5]) + FzF zq [4, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_34 :
    ∀ r2, r2 < 64 → allowed (code3 4 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 34, r2, r3, r4, r5]) - hH (keyL [4, 34, r2, r3, r4, r5]) +
      hV (keyT [4, 34, r2, r3, r4, r5]) - hV (keyB [4, 34, r2, r3, r4, r5]) + FzF zq [4, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_34 = true := by decide +kernel
  simp only [chkB4_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 35, r2, r3, r4, r5]) - hH (keyL [4, 35, r2, r3, r4, r5]) +
      hV (keyT [4, 35, r2, r3, r4, r5]) - hV (keyB [4, 35, r2, r3, r4, r5]) + FzF zq [4, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_35 :
    ∀ r2, r2 < 64 → allowed (code3 4 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 35, r2, r3, r4, r5]) - hH (keyL [4, 35, r2, r3, r4, r5]) +
      hV (keyT [4, 35, r2, r3, r4, r5]) - hV (keyB [4, 35, r2, r3, r4, r5]) + FzF zq [4, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_35 = true := by decide +kernel
  simp only [chkB4_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 36, r2, r3, r4, r5]) - hH (keyL [4, 36, r2, r3, r4, r5]) +
      hV (keyT [4, 36, r2, r3, r4, r5]) - hV (keyB [4, 36, r2, r3, r4, r5]) + FzF zq [4, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_36 :
    ∀ r2, r2 < 64 → allowed (code3 4 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 36, r2, r3, r4, r5]) - hH (keyL [4, 36, r2, r3, r4, r5]) +
      hV (keyT [4, 36, r2, r3, r4, r5]) - hV (keyB [4, 36, r2, r3, r4, r5]) + FzF zq [4, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_36 = true := by decide +kernel
  simp only [chkB4_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 37, r2, r3, r4, r5]) - hH (keyL [4, 37, r2, r3, r4, r5]) +
      hV (keyT [4, 37, r2, r3, r4, r5]) - hV (keyB [4, 37, r2, r3, r4, r5]) + FzF zq [4, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_37 :
    ∀ r2, r2 < 64 → allowed (code3 4 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 37, r2, r3, r4, r5]) - hH (keyL [4, 37, r2, r3, r4, r5]) +
      hV (keyT [4, 37, r2, r3, r4, r5]) - hV (keyB [4, 37, r2, r3, r4, r5]) + FzF zq [4, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_37 = true := by decide +kernel
  simp only [chkB4_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 38, r2, r3, r4, r5]) - hH (keyL [4, 38, r2, r3, r4, r5]) +
      hV (keyT [4, 38, r2, r3, r4, r5]) - hV (keyB [4, 38, r2, r3, r4, r5]) + FzF zq [4, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_38 :
    ∀ r2, r2 < 64 → allowed (code3 4 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 38, r2, r3, r4, r5]) - hH (keyL [4, 38, r2, r3, r4, r5]) +
      hV (keyT [4, 38, r2, r3, r4, r5]) - hV (keyB [4, 38, r2, r3, r4, r5]) + FzF zq [4, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_38 = true := by decide +kernel
  simp only [chkB4_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 39, r2, r3, r4, r5]) - hH (keyL [4, 39, r2, r3, r4, r5]) +
      hV (keyT [4, 39, r2, r3, r4, r5]) - hV (keyB [4, 39, r2, r3, r4, r5]) + FzF zq [4, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_39 :
    ∀ r2, r2 < 64 → allowed (code3 4 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 39, r2, r3, r4, r5]) - hH (keyL [4, 39, r2, r3, r4, r5]) +
      hV (keyT [4, 39, r2, r3, r4, r5]) - hV (keyB [4, 39, r2, r3, r4, r5]) + FzF zq [4, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_39 = true := by decide +kernel
  simp only [chkB4_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 40, r2, r3, r4, r5]) - hH (keyL [4, 40, r2, r3, r4, r5]) +
      hV (keyT [4, 40, r2, r3, r4, r5]) - hV (keyB [4, 40, r2, r3, r4, r5]) + FzF zq [4, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_40 :
    ∀ r2, r2 < 64 → allowed (code3 4 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 40, r2, r3, r4, r5]) - hH (keyL [4, 40, r2, r3, r4, r5]) +
      hV (keyT [4, 40, r2, r3, r4, r5]) - hV (keyB [4, 40, r2, r3, r4, r5]) + FzF zq [4, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_40 = true := by decide +kernel
  simp only [chkB4_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 41, r2, r3, r4, r5]) - hH (keyL [4, 41, r2, r3, r4, r5]) +
      hV (keyT [4, 41, r2, r3, r4, r5]) - hV (keyB [4, 41, r2, r3, r4, r5]) + FzF zq [4, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_41 :
    ∀ r2, r2 < 64 → allowed (code3 4 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 41, r2, r3, r4, r5]) - hH (keyL [4, 41, r2, r3, r4, r5]) +
      hV (keyT [4, 41, r2, r3, r4, r5]) - hV (keyB [4, 41, r2, r3, r4, r5]) + FzF zq [4, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_41 = true := by decide +kernel
  simp only [chkB4_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 42, r2, r3, r4, r5]) - hH (keyL [4, 42, r2, r3, r4, r5]) +
      hV (keyT [4, 42, r2, r3, r4, r5]) - hV (keyB [4, 42, r2, r3, r4, r5]) + FzF zq [4, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_42 :
    ∀ r2, r2 < 64 → allowed (code3 4 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 42, r2, r3, r4, r5]) - hH (keyL [4, 42, r2, r3, r4, r5]) +
      hV (keyT [4, 42, r2, r3, r4, r5]) - hV (keyB [4, 42, r2, r3, r4, r5]) + FzF zq [4, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_42 = true := by decide +kernel
  simp only [chkB4_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 43, r2, r3, r4, r5]) - hH (keyL [4, 43, r2, r3, r4, r5]) +
      hV (keyT [4, 43, r2, r3, r4, r5]) - hV (keyB [4, 43, r2, r3, r4, r5]) + FzF zq [4, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_43 :
    ∀ r2, r2 < 64 → allowed (code3 4 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 43, r2, r3, r4, r5]) - hH (keyL [4, 43, r2, r3, r4, r5]) +
      hV (keyT [4, 43, r2, r3, r4, r5]) - hV (keyB [4, 43, r2, r3, r4, r5]) + FzF zq [4, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_43 = true := by decide +kernel
  simp only [chkB4_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 44, r2, r3, r4, r5]) - hH (keyL [4, 44, r2, r3, r4, r5]) +
      hV (keyT [4, 44, r2, r3, r4, r5]) - hV (keyB [4, 44, r2, r3, r4, r5]) + FzF zq [4, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_44 :
    ∀ r2, r2 < 64 → allowed (code3 4 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 44, r2, r3, r4, r5]) - hH (keyL [4, 44, r2, r3, r4, r5]) +
      hV (keyT [4, 44, r2, r3, r4, r5]) - hV (keyB [4, 44, r2, r3, r4, r5]) + FzF zq [4, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_44 = true := by decide +kernel
  simp only [chkB4_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 45, r2, r3, r4, r5]) - hH (keyL [4, 45, r2, r3, r4, r5]) +
      hV (keyT [4, 45, r2, r3, r4, r5]) - hV (keyB [4, 45, r2, r3, r4, r5]) + FzF zq [4, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_45 :
    ∀ r2, r2 < 64 → allowed (code3 4 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 45, r2, r3, r4, r5]) - hH (keyL [4, 45, r2, r3, r4, r5]) +
      hV (keyT [4, 45, r2, r3, r4, r5]) - hV (keyB [4, 45, r2, r3, r4, r5]) + FzF zq [4, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_45 = true := by decide +kernel
  simp only [chkB4_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 46, r2, r3, r4, r5]) - hH (keyL [4, 46, r2, r3, r4, r5]) +
      hV (keyT [4, 46, r2, r3, r4, r5]) - hV (keyB [4, 46, r2, r3, r4, r5]) + FzF zq [4, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_46 :
    ∀ r2, r2 < 64 → allowed (code3 4 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 46, r2, r3, r4, r5]) - hH (keyL [4, 46, r2, r3, r4, r5]) +
      hV (keyT [4, 46, r2, r3, r4, r5]) - hV (keyB [4, 46, r2, r3, r4, r5]) + FzF zq [4, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_46 = true := by decide +kernel
  simp only [chkB4_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 47, r2, r3, r4, r5]) - hH (keyL [4, 47, r2, r3, r4, r5]) +
      hV (keyT [4, 47, r2, r3, r4, r5]) - hV (keyB [4, 47, r2, r3, r4, r5]) + FzF zq [4, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_47 :
    ∀ r2, r2 < 64 → allowed (code3 4 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 47, r2, r3, r4, r5]) - hH (keyL [4, 47, r2, r3, r4, r5]) +
      hV (keyT [4, 47, r2, r3, r4, r5]) - hV (keyB [4, 47, r2, r3, r4, r5]) + FzF zq [4, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_47 = true := by decide +kernel
  simp only [chkB4_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 48, r2, r3, r4, r5]) - hH (keyL [4, 48, r2, r3, r4, r5]) +
      hV (keyT [4, 48, r2, r3, r4, r5]) - hV (keyB [4, 48, r2, r3, r4, r5]) + FzF zq [4, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_48 :
    ∀ r2, r2 < 64 → allowed (code3 4 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 48, r2, r3, r4, r5]) - hH (keyL [4, 48, r2, r3, r4, r5]) +
      hV (keyT [4, 48, r2, r3, r4, r5]) - hV (keyB [4, 48, r2, r3, r4, r5]) + FzF zq [4, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_48 = true := by decide +kernel
  simp only [chkB4_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 49, r2, r3, r4, r5]) - hH (keyL [4, 49, r2, r3, r4, r5]) +
      hV (keyT [4, 49, r2, r3, r4, r5]) - hV (keyB [4, 49, r2, r3, r4, r5]) + FzF zq [4, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_49 :
    ∀ r2, r2 < 64 → allowed (code3 4 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 49, r2, r3, r4, r5]) - hH (keyL [4, 49, r2, r3, r4, r5]) +
      hV (keyT [4, 49, r2, r3, r4, r5]) - hV (keyB [4, 49, r2, r3, r4, r5]) + FzF zq [4, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_49 = true := by decide +kernel
  simp only [chkB4_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 50, r2, r3, r4, r5]) - hH (keyL [4, 50, r2, r3, r4, r5]) +
      hV (keyT [4, 50, r2, r3, r4, r5]) - hV (keyB [4, 50, r2, r3, r4, r5]) + FzF zq [4, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_50 :
    ∀ r2, r2 < 64 → allowed (code3 4 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 50, r2, r3, r4, r5]) - hH (keyL [4, 50, r2, r3, r4, r5]) +
      hV (keyT [4, 50, r2, r3, r4, r5]) - hV (keyB [4, 50, r2, r3, r4, r5]) + FzF zq [4, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_50 = true := by decide +kernel
  simp only [chkB4_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 51, r2, r3, r4, r5]) - hH (keyL [4, 51, r2, r3, r4, r5]) +
      hV (keyT [4, 51, r2, r3, r4, r5]) - hV (keyB [4, 51, r2, r3, r4, r5]) + FzF zq [4, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_51 :
    ∀ r2, r2 < 64 → allowed (code3 4 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 51, r2, r3, r4, r5]) - hH (keyL [4, 51, r2, r3, r4, r5]) +
      hV (keyT [4, 51, r2, r3, r4, r5]) - hV (keyB [4, 51, r2, r3, r4, r5]) + FzF zq [4, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_51 = true := by decide +kernel
  simp only [chkB4_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 52, r2, r3, r4, r5]) - hH (keyL [4, 52, r2, r3, r4, r5]) +
      hV (keyT [4, 52, r2, r3, r4, r5]) - hV (keyB [4, 52, r2, r3, r4, r5]) + FzF zq [4, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_52 :
    ∀ r2, r2 < 64 → allowed (code3 4 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 52, r2, r3, r4, r5]) - hH (keyL [4, 52, r2, r3, r4, r5]) +
      hV (keyT [4, 52, r2, r3, r4, r5]) - hV (keyB [4, 52, r2, r3, r4, r5]) + FzF zq [4, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_52 = true := by decide +kernel
  simp only [chkB4_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 53, r2, r3, r4, r5]) - hH (keyL [4, 53, r2, r3, r4, r5]) +
      hV (keyT [4, 53, r2, r3, r4, r5]) - hV (keyB [4, 53, r2, r3, r4, r5]) + FzF zq [4, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_53 :
    ∀ r2, r2 < 64 → allowed (code3 4 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 53, r2, r3, r4, r5]) - hH (keyL [4, 53, r2, r3, r4, r5]) +
      hV (keyT [4, 53, r2, r3, r4, r5]) - hV (keyB [4, 53, r2, r3, r4, r5]) + FzF zq [4, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_53 = true := by decide +kernel
  simp only [chkB4_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 54, r2, r3, r4, r5]) - hH (keyL [4, 54, r2, r3, r4, r5]) +
      hV (keyT [4, 54, r2, r3, r4, r5]) - hV (keyB [4, 54, r2, r3, r4, r5]) + FzF zq [4, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_54 :
    ∀ r2, r2 < 64 → allowed (code3 4 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 54, r2, r3, r4, r5]) - hH (keyL [4, 54, r2, r3, r4, r5]) +
      hV (keyT [4, 54, r2, r3, r4, r5]) - hV (keyB [4, 54, r2, r3, r4, r5]) + FzF zq [4, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_54 = true := by decide +kernel
  simp only [chkB4_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 55, r2, r3, r4, r5]) - hH (keyL [4, 55, r2, r3, r4, r5]) +
      hV (keyT [4, 55, r2, r3, r4, r5]) - hV (keyB [4, 55, r2, r3, r4, r5]) + FzF zq [4, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_55 :
    ∀ r2, r2 < 64 → allowed (code3 4 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 55, r2, r3, r4, r5]) - hH (keyL [4, 55, r2, r3, r4, r5]) +
      hV (keyT [4, 55, r2, r3, r4, r5]) - hV (keyB [4, 55, r2, r3, r4, r5]) + FzF zq [4, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_55 = true := by decide +kernel
  simp only [chkB4_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 56, r2, r3, r4, r5]) - hH (keyL [4, 56, r2, r3, r4, r5]) +
      hV (keyT [4, 56, r2, r3, r4, r5]) - hV (keyB [4, 56, r2, r3, r4, r5]) + FzF zq [4, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_56 :
    ∀ r2, r2 < 64 → allowed (code3 4 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 56, r2, r3, r4, r5]) - hH (keyL [4, 56, r2, r3, r4, r5]) +
      hV (keyT [4, 56, r2, r3, r4, r5]) - hV (keyB [4, 56, r2, r3, r4, r5]) + FzF zq [4, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_56 = true := by decide +kernel
  simp only [chkB4_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 57, r2, r3, r4, r5]) - hH (keyL [4, 57, r2, r3, r4, r5]) +
      hV (keyT [4, 57, r2, r3, r4, r5]) - hV (keyB [4, 57, r2, r3, r4, r5]) + FzF zq [4, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_57 :
    ∀ r2, r2 < 64 → allowed (code3 4 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 57, r2, r3, r4, r5]) - hH (keyL [4, 57, r2, r3, r4, r5]) +
      hV (keyT [4, 57, r2, r3, r4, r5]) - hV (keyB [4, 57, r2, r3, r4, r5]) + FzF zq [4, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_57 = true := by decide +kernel
  simp only [chkB4_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 58, r2, r3, r4, r5]) - hH (keyL [4, 58, r2, r3, r4, r5]) +
      hV (keyT [4, 58, r2, r3, r4, r5]) - hV (keyB [4, 58, r2, r3, r4, r5]) + FzF zq [4, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_58 :
    ∀ r2, r2 < 64 → allowed (code3 4 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 58, r2, r3, r4, r5]) - hH (keyL [4, 58, r2, r3, r4, r5]) +
      hV (keyT [4, 58, r2, r3, r4, r5]) - hV (keyB [4, 58, r2, r3, r4, r5]) + FzF zq [4, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_58 = true := by decide +kernel
  simp only [chkB4_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 59, r2, r3, r4, r5]) - hH (keyL [4, 59, r2, r3, r4, r5]) +
      hV (keyT [4, 59, r2, r3, r4, r5]) - hV (keyB [4, 59, r2, r3, r4, r5]) + FzF zq [4, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_59 :
    ∀ r2, r2 < 64 → allowed (code3 4 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 59, r2, r3, r4, r5]) - hH (keyL [4, 59, r2, r3, r4, r5]) +
      hV (keyT [4, 59, r2, r3, r4, r5]) - hV (keyB [4, 59, r2, r3, r4, r5]) + FzF zq [4, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_59 = true := by decide +kernel
  simp only [chkB4_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 60, r2, r3, r4, r5]) - hH (keyL [4, 60, r2, r3, r4, r5]) +
      hV (keyT [4, 60, r2, r3, r4, r5]) - hV (keyB [4, 60, r2, r3, r4, r5]) + FzF zq [4, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_60 :
    ∀ r2, r2 < 64 → allowed (code3 4 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 60, r2, r3, r4, r5]) - hH (keyL [4, 60, r2, r3, r4, r5]) +
      hV (keyT [4, 60, r2, r3, r4, r5]) - hV (keyB [4, 60, r2, r3, r4, r5]) + FzF zq [4, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_60 = true := by decide +kernel
  simp only [chkB4_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 61, r2, r3, r4, r5]) - hH (keyL [4, 61, r2, r3, r4, r5]) +
      hV (keyT [4, 61, r2, r3, r4, r5]) - hV (keyB [4, 61, r2, r3, r4, r5]) + FzF zq [4, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_61 :
    ∀ r2, r2 < 64 → allowed (code3 4 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 61, r2, r3, r4, r5]) - hH (keyL [4, 61, r2, r3, r4, r5]) +
      hV (keyT [4, 61, r2, r3, r4, r5]) - hV (keyB [4, 61, r2, r3, r4, r5]) + FzF zq [4, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_61 = true := by decide +kernel
  simp only [chkB4_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 62, r2, r3, r4, r5]) - hH (keyL [4, 62, r2, r3, r4, r5]) +
      hV (keyT [4, 62, r2, r3, r4, r5]) - hV (keyB [4, 62, r2, r3, r4, r5]) + FzF zq [4, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_62 :
    ∀ r2, r2 < 64 → allowed (code3 4 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 62, r2, r3, r4, r5]) - hH (keyL [4, 62, r2, r3, r4, r5]) +
      hV (keyT [4, 62, r2, r3, r4, r5]) - hV (keyB [4, 62, r2, r3, r4, r5]) + FzF zq [4, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_62 = true := by decide +kernel
  simp only [chkB4_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB4_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 4 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [4, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 63, r2, r3, r4, r5]) - hH (keyL [4, 63, r2, r3, r4, r5]) +
      hV (keyT [4, 63, r2, r3, r4, r5]) - hV (keyB [4, 63, r2, r3, r4, r5]) + FzF zq [4, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk4_63 :
    ∀ r2, r2 < 64 → allowed (code3 4 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, 63, r2, r3, r4, r5]) - hH (keyL [4, 63, r2, r3, r4, r5]) +
      hV (keyT [4, 63, r2, r3, r4, r5]) - hV (keyB [4, 63, r2, r3, r4, r5]) + FzF zq [4, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB4_63 = true := by decide +kernel
  simp only [chkB4_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 4 satisfies the certificate inequality. -/
theorem chk4 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 4 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [4, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [4, r1, r2, r3, r4, r5]) - hH (keyL [4, r1, r2, r3, r4, r5]) +
      hV (keyT [4, r1, r2, r3, r4, r5]) - hV (keyB [4, r1, r2, r3, r4, r5]) + FzF zq [4, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk4_0
  · exact chk4_1
  · exact chk4_2
  · exact chk4_3
  · exact chk4_4
  · exact chk4_5
  · exact chk4_6
  · exact chk4_7
  · exact chk4_8
  · exact chk4_9
  · exact chk4_10
  · exact chk4_11
  · exact chk4_12
  · exact chk4_13
  · exact chk4_14
  · exact chk4_15
  · exact chk4_16
  · exact chk4_17
  · exact chk4_18
  · exact chk4_19
  · exact chk4_20
  · exact chk4_21
  · exact chk4_22
  · exact chk4_23
  · exact chk4_24
  · exact chk4_25
  · exact chk4_26
  · exact chk4_27
  · exact chk4_28
  · exact chk4_29
  · exact chk4_30
  · exact chk4_31
  · exact chk4_32
  · exact chk4_33
  · exact chk4_34
  · exact chk4_35
  · exact chk4_36
  · exact chk4_37
  · exact chk4_38
  · exact chk4_39
  · exact chk4_40
  · exact chk4_41
  · exact chk4_42
  · exact chk4_43
  · exact chk4_44
  · exact chk4_45
  · exact chk4_46
  · exact chk4_47
  · exact chk4_48
  · exact chk4_49
  · exact chk4_50
  · exact chk4_51
  · exact chk4_52
  · exact chk4_53
  · exact chk4_54
  · exact chk4_55
  · exact chk4_56
  · exact chk4_57
  · exact chk4_58
  · exact chk4_59
  · exact chk4_60
  · exact chk4_61
  · exact chk4_62
  · exact chk4_63

end ThinCoupled.Proto6
