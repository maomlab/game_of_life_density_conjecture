import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB28_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 0, r2, r3, r4, r5]) - hH (keyL [28, 0, r2, r3, r4, r5]) +
      hV (keyT [28, 0, r2, r3, r4, r5]) - hV (keyB [28, 0, r2, r3, r4, r5]) + FzF zq [28, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_0 :
    ∀ r2, r2 < 64 → allowed (code3 28 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 0, r2, r3, r4, r5]) - hH (keyL [28, 0, r2, r3, r4, r5]) +
      hV (keyT [28, 0, r2, r3, r4, r5]) - hV (keyB [28, 0, r2, r3, r4, r5]) + FzF zq [28, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_0 = true := by decide +kernel
  simp only [chkB28_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 1, r2, r3, r4, r5]) - hH (keyL [28, 1, r2, r3, r4, r5]) +
      hV (keyT [28, 1, r2, r3, r4, r5]) - hV (keyB [28, 1, r2, r3, r4, r5]) + FzF zq [28, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_1 :
    ∀ r2, r2 < 64 → allowed (code3 28 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 1, r2, r3, r4, r5]) - hH (keyL [28, 1, r2, r3, r4, r5]) +
      hV (keyT [28, 1, r2, r3, r4, r5]) - hV (keyB [28, 1, r2, r3, r4, r5]) + FzF zq [28, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_1 = true := by decide +kernel
  simp only [chkB28_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 2, r2, r3, r4, r5]) - hH (keyL [28, 2, r2, r3, r4, r5]) +
      hV (keyT [28, 2, r2, r3, r4, r5]) - hV (keyB [28, 2, r2, r3, r4, r5]) + FzF zq [28, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_2 :
    ∀ r2, r2 < 64 → allowed (code3 28 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 2, r2, r3, r4, r5]) - hH (keyL [28, 2, r2, r3, r4, r5]) +
      hV (keyT [28, 2, r2, r3, r4, r5]) - hV (keyB [28, 2, r2, r3, r4, r5]) + FzF zq [28, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_2 = true := by decide +kernel
  simp only [chkB28_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 3, r2, r3, r4, r5]) - hH (keyL [28, 3, r2, r3, r4, r5]) +
      hV (keyT [28, 3, r2, r3, r4, r5]) - hV (keyB [28, 3, r2, r3, r4, r5]) + FzF zq [28, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_3 :
    ∀ r2, r2 < 64 → allowed (code3 28 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 3, r2, r3, r4, r5]) - hH (keyL [28, 3, r2, r3, r4, r5]) +
      hV (keyT [28, 3, r2, r3, r4, r5]) - hV (keyB [28, 3, r2, r3, r4, r5]) + FzF zq [28, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_3 = true := by decide +kernel
  simp only [chkB28_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 4, r2, r3, r4, r5]) - hH (keyL [28, 4, r2, r3, r4, r5]) +
      hV (keyT [28, 4, r2, r3, r4, r5]) - hV (keyB [28, 4, r2, r3, r4, r5]) + FzF zq [28, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_4 :
    ∀ r2, r2 < 64 → allowed (code3 28 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 4, r2, r3, r4, r5]) - hH (keyL [28, 4, r2, r3, r4, r5]) +
      hV (keyT [28, 4, r2, r3, r4, r5]) - hV (keyB [28, 4, r2, r3, r4, r5]) + FzF zq [28, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_4 = true := by decide +kernel
  simp only [chkB28_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 5, r2, r3, r4, r5]) - hH (keyL [28, 5, r2, r3, r4, r5]) +
      hV (keyT [28, 5, r2, r3, r4, r5]) - hV (keyB [28, 5, r2, r3, r4, r5]) + FzF zq [28, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_5 :
    ∀ r2, r2 < 64 → allowed (code3 28 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 5, r2, r3, r4, r5]) - hH (keyL [28, 5, r2, r3, r4, r5]) +
      hV (keyT [28, 5, r2, r3, r4, r5]) - hV (keyB [28, 5, r2, r3, r4, r5]) + FzF zq [28, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_5 = true := by decide +kernel
  simp only [chkB28_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 6, r2, r3, r4, r5]) - hH (keyL [28, 6, r2, r3, r4, r5]) +
      hV (keyT [28, 6, r2, r3, r4, r5]) - hV (keyB [28, 6, r2, r3, r4, r5]) + FzF zq [28, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_6 :
    ∀ r2, r2 < 64 → allowed (code3 28 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 6, r2, r3, r4, r5]) - hH (keyL [28, 6, r2, r3, r4, r5]) +
      hV (keyT [28, 6, r2, r3, r4, r5]) - hV (keyB [28, 6, r2, r3, r4, r5]) + FzF zq [28, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_6 = true := by decide +kernel
  simp only [chkB28_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 7, r2, r3, r4, r5]) - hH (keyL [28, 7, r2, r3, r4, r5]) +
      hV (keyT [28, 7, r2, r3, r4, r5]) - hV (keyB [28, 7, r2, r3, r4, r5]) + FzF zq [28, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_7 :
    ∀ r2, r2 < 64 → allowed (code3 28 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 7, r2, r3, r4, r5]) - hH (keyL [28, 7, r2, r3, r4, r5]) +
      hV (keyT [28, 7, r2, r3, r4, r5]) - hV (keyB [28, 7, r2, r3, r4, r5]) + FzF zq [28, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_7 = true := by decide +kernel
  simp only [chkB28_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 8, r2, r3, r4, r5]) - hH (keyL [28, 8, r2, r3, r4, r5]) +
      hV (keyT [28, 8, r2, r3, r4, r5]) - hV (keyB [28, 8, r2, r3, r4, r5]) + FzF zq [28, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_8 :
    ∀ r2, r2 < 64 → allowed (code3 28 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 8, r2, r3, r4, r5]) - hH (keyL [28, 8, r2, r3, r4, r5]) +
      hV (keyT [28, 8, r2, r3, r4, r5]) - hV (keyB [28, 8, r2, r3, r4, r5]) + FzF zq [28, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_8 = true := by decide +kernel
  simp only [chkB28_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 9, r2, r3, r4, r5]) - hH (keyL [28, 9, r2, r3, r4, r5]) +
      hV (keyT [28, 9, r2, r3, r4, r5]) - hV (keyB [28, 9, r2, r3, r4, r5]) + FzF zq [28, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_9 :
    ∀ r2, r2 < 64 → allowed (code3 28 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 9, r2, r3, r4, r5]) - hH (keyL [28, 9, r2, r3, r4, r5]) +
      hV (keyT [28, 9, r2, r3, r4, r5]) - hV (keyB [28, 9, r2, r3, r4, r5]) + FzF zq [28, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_9 = true := by decide +kernel
  simp only [chkB28_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 10, r2, r3, r4, r5]) - hH (keyL [28, 10, r2, r3, r4, r5]) +
      hV (keyT [28, 10, r2, r3, r4, r5]) - hV (keyB [28, 10, r2, r3, r4, r5]) + FzF zq [28, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_10 :
    ∀ r2, r2 < 64 → allowed (code3 28 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 10, r2, r3, r4, r5]) - hH (keyL [28, 10, r2, r3, r4, r5]) +
      hV (keyT [28, 10, r2, r3, r4, r5]) - hV (keyB [28, 10, r2, r3, r4, r5]) + FzF zq [28, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_10 = true := by decide +kernel
  simp only [chkB28_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 11, r2, r3, r4, r5]) - hH (keyL [28, 11, r2, r3, r4, r5]) +
      hV (keyT [28, 11, r2, r3, r4, r5]) - hV (keyB [28, 11, r2, r3, r4, r5]) + FzF zq [28, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_11 :
    ∀ r2, r2 < 64 → allowed (code3 28 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 11, r2, r3, r4, r5]) - hH (keyL [28, 11, r2, r3, r4, r5]) +
      hV (keyT [28, 11, r2, r3, r4, r5]) - hV (keyB [28, 11, r2, r3, r4, r5]) + FzF zq [28, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_11 = true := by decide +kernel
  simp only [chkB28_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 12, r2, r3, r4, r5]) - hH (keyL [28, 12, r2, r3, r4, r5]) +
      hV (keyT [28, 12, r2, r3, r4, r5]) - hV (keyB [28, 12, r2, r3, r4, r5]) + FzF zq [28, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_12 :
    ∀ r2, r2 < 64 → allowed (code3 28 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 12, r2, r3, r4, r5]) - hH (keyL [28, 12, r2, r3, r4, r5]) +
      hV (keyT [28, 12, r2, r3, r4, r5]) - hV (keyB [28, 12, r2, r3, r4, r5]) + FzF zq [28, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_12 = true := by decide +kernel
  simp only [chkB28_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 13, r2, r3, r4, r5]) - hH (keyL [28, 13, r2, r3, r4, r5]) +
      hV (keyT [28, 13, r2, r3, r4, r5]) - hV (keyB [28, 13, r2, r3, r4, r5]) + FzF zq [28, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_13 :
    ∀ r2, r2 < 64 → allowed (code3 28 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 13, r2, r3, r4, r5]) - hH (keyL [28, 13, r2, r3, r4, r5]) +
      hV (keyT [28, 13, r2, r3, r4, r5]) - hV (keyB [28, 13, r2, r3, r4, r5]) + FzF zq [28, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_13 = true := by decide +kernel
  simp only [chkB28_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 14, r2, r3, r4, r5]) - hH (keyL [28, 14, r2, r3, r4, r5]) +
      hV (keyT [28, 14, r2, r3, r4, r5]) - hV (keyB [28, 14, r2, r3, r4, r5]) + FzF zq [28, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_14 :
    ∀ r2, r2 < 64 → allowed (code3 28 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 14, r2, r3, r4, r5]) - hH (keyL [28, 14, r2, r3, r4, r5]) +
      hV (keyT [28, 14, r2, r3, r4, r5]) - hV (keyB [28, 14, r2, r3, r4, r5]) + FzF zq [28, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_14 = true := by decide +kernel
  simp only [chkB28_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 15, r2, r3, r4, r5]) - hH (keyL [28, 15, r2, r3, r4, r5]) +
      hV (keyT [28, 15, r2, r3, r4, r5]) - hV (keyB [28, 15, r2, r3, r4, r5]) + FzF zq [28, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_15 :
    ∀ r2, r2 < 64 → allowed (code3 28 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 15, r2, r3, r4, r5]) - hH (keyL [28, 15, r2, r3, r4, r5]) +
      hV (keyT [28, 15, r2, r3, r4, r5]) - hV (keyB [28, 15, r2, r3, r4, r5]) + FzF zq [28, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_15 = true := by decide +kernel
  simp only [chkB28_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 16, r2, r3, r4, r5]) - hH (keyL [28, 16, r2, r3, r4, r5]) +
      hV (keyT [28, 16, r2, r3, r4, r5]) - hV (keyB [28, 16, r2, r3, r4, r5]) + FzF zq [28, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_16 :
    ∀ r2, r2 < 64 → allowed (code3 28 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 16, r2, r3, r4, r5]) - hH (keyL [28, 16, r2, r3, r4, r5]) +
      hV (keyT [28, 16, r2, r3, r4, r5]) - hV (keyB [28, 16, r2, r3, r4, r5]) + FzF zq [28, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_16 = true := by decide +kernel
  simp only [chkB28_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 17, r2, r3, r4, r5]) - hH (keyL [28, 17, r2, r3, r4, r5]) +
      hV (keyT [28, 17, r2, r3, r4, r5]) - hV (keyB [28, 17, r2, r3, r4, r5]) + FzF zq [28, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_17 :
    ∀ r2, r2 < 64 → allowed (code3 28 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 17, r2, r3, r4, r5]) - hH (keyL [28, 17, r2, r3, r4, r5]) +
      hV (keyT [28, 17, r2, r3, r4, r5]) - hV (keyB [28, 17, r2, r3, r4, r5]) + FzF zq [28, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_17 = true := by decide +kernel
  simp only [chkB28_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 18, r2, r3, r4, r5]) - hH (keyL [28, 18, r2, r3, r4, r5]) +
      hV (keyT [28, 18, r2, r3, r4, r5]) - hV (keyB [28, 18, r2, r3, r4, r5]) + FzF zq [28, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_18 :
    ∀ r2, r2 < 64 → allowed (code3 28 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 18, r2, r3, r4, r5]) - hH (keyL [28, 18, r2, r3, r4, r5]) +
      hV (keyT [28, 18, r2, r3, r4, r5]) - hV (keyB [28, 18, r2, r3, r4, r5]) + FzF zq [28, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_18 = true := by decide +kernel
  simp only [chkB28_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 19, r2, r3, r4, r5]) - hH (keyL [28, 19, r2, r3, r4, r5]) +
      hV (keyT [28, 19, r2, r3, r4, r5]) - hV (keyB [28, 19, r2, r3, r4, r5]) + FzF zq [28, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_19 :
    ∀ r2, r2 < 64 → allowed (code3 28 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 19, r2, r3, r4, r5]) - hH (keyL [28, 19, r2, r3, r4, r5]) +
      hV (keyT [28, 19, r2, r3, r4, r5]) - hV (keyB [28, 19, r2, r3, r4, r5]) + FzF zq [28, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_19 = true := by decide +kernel
  simp only [chkB28_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 20, r2, r3, r4, r5]) - hH (keyL [28, 20, r2, r3, r4, r5]) +
      hV (keyT [28, 20, r2, r3, r4, r5]) - hV (keyB [28, 20, r2, r3, r4, r5]) + FzF zq [28, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_20 :
    ∀ r2, r2 < 64 → allowed (code3 28 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 20, r2, r3, r4, r5]) - hH (keyL [28, 20, r2, r3, r4, r5]) +
      hV (keyT [28, 20, r2, r3, r4, r5]) - hV (keyB [28, 20, r2, r3, r4, r5]) + FzF zq [28, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_20 = true := by decide +kernel
  simp only [chkB28_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 21, r2, r3, r4, r5]) - hH (keyL [28, 21, r2, r3, r4, r5]) +
      hV (keyT [28, 21, r2, r3, r4, r5]) - hV (keyB [28, 21, r2, r3, r4, r5]) + FzF zq [28, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_21 :
    ∀ r2, r2 < 64 → allowed (code3 28 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 21, r2, r3, r4, r5]) - hH (keyL [28, 21, r2, r3, r4, r5]) +
      hV (keyT [28, 21, r2, r3, r4, r5]) - hV (keyB [28, 21, r2, r3, r4, r5]) + FzF zq [28, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_21 = true := by decide +kernel
  simp only [chkB28_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 22, r2, r3, r4, r5]) - hH (keyL [28, 22, r2, r3, r4, r5]) +
      hV (keyT [28, 22, r2, r3, r4, r5]) - hV (keyB [28, 22, r2, r3, r4, r5]) + FzF zq [28, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_22 :
    ∀ r2, r2 < 64 → allowed (code3 28 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 22, r2, r3, r4, r5]) - hH (keyL [28, 22, r2, r3, r4, r5]) +
      hV (keyT [28, 22, r2, r3, r4, r5]) - hV (keyB [28, 22, r2, r3, r4, r5]) + FzF zq [28, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_22 = true := by decide +kernel
  simp only [chkB28_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 23, r2, r3, r4, r5]) - hH (keyL [28, 23, r2, r3, r4, r5]) +
      hV (keyT [28, 23, r2, r3, r4, r5]) - hV (keyB [28, 23, r2, r3, r4, r5]) + FzF zq [28, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_23 :
    ∀ r2, r2 < 64 → allowed (code3 28 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 23, r2, r3, r4, r5]) - hH (keyL [28, 23, r2, r3, r4, r5]) +
      hV (keyT [28, 23, r2, r3, r4, r5]) - hV (keyB [28, 23, r2, r3, r4, r5]) + FzF zq [28, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_23 = true := by decide +kernel
  simp only [chkB28_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 24, r2, r3, r4, r5]) - hH (keyL [28, 24, r2, r3, r4, r5]) +
      hV (keyT [28, 24, r2, r3, r4, r5]) - hV (keyB [28, 24, r2, r3, r4, r5]) + FzF zq [28, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_24 :
    ∀ r2, r2 < 64 → allowed (code3 28 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 24, r2, r3, r4, r5]) - hH (keyL [28, 24, r2, r3, r4, r5]) +
      hV (keyT [28, 24, r2, r3, r4, r5]) - hV (keyB [28, 24, r2, r3, r4, r5]) + FzF zq [28, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_24 = true := by decide +kernel
  simp only [chkB28_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 25, r2, r3, r4, r5]) - hH (keyL [28, 25, r2, r3, r4, r5]) +
      hV (keyT [28, 25, r2, r3, r4, r5]) - hV (keyB [28, 25, r2, r3, r4, r5]) + FzF zq [28, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_25 :
    ∀ r2, r2 < 64 → allowed (code3 28 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 25, r2, r3, r4, r5]) - hH (keyL [28, 25, r2, r3, r4, r5]) +
      hV (keyT [28, 25, r2, r3, r4, r5]) - hV (keyB [28, 25, r2, r3, r4, r5]) + FzF zq [28, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_25 = true := by decide +kernel
  simp only [chkB28_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 26, r2, r3, r4, r5]) - hH (keyL [28, 26, r2, r3, r4, r5]) +
      hV (keyT [28, 26, r2, r3, r4, r5]) - hV (keyB [28, 26, r2, r3, r4, r5]) + FzF zq [28, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_26 :
    ∀ r2, r2 < 64 → allowed (code3 28 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 26, r2, r3, r4, r5]) - hH (keyL [28, 26, r2, r3, r4, r5]) +
      hV (keyT [28, 26, r2, r3, r4, r5]) - hV (keyB [28, 26, r2, r3, r4, r5]) + FzF zq [28, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_26 = true := by decide +kernel
  simp only [chkB28_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 27, r2, r3, r4, r5]) - hH (keyL [28, 27, r2, r3, r4, r5]) +
      hV (keyT [28, 27, r2, r3, r4, r5]) - hV (keyB [28, 27, r2, r3, r4, r5]) + FzF zq [28, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_27 :
    ∀ r2, r2 < 64 → allowed (code3 28 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 27, r2, r3, r4, r5]) - hH (keyL [28, 27, r2, r3, r4, r5]) +
      hV (keyT [28, 27, r2, r3, r4, r5]) - hV (keyB [28, 27, r2, r3, r4, r5]) + FzF zq [28, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_27 = true := by decide +kernel
  simp only [chkB28_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 28, r2, r3, r4, r5]) - hH (keyL [28, 28, r2, r3, r4, r5]) +
      hV (keyT [28, 28, r2, r3, r4, r5]) - hV (keyB [28, 28, r2, r3, r4, r5]) + FzF zq [28, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_28 :
    ∀ r2, r2 < 64 → allowed (code3 28 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 28, r2, r3, r4, r5]) - hH (keyL [28, 28, r2, r3, r4, r5]) +
      hV (keyT [28, 28, r2, r3, r4, r5]) - hV (keyB [28, 28, r2, r3, r4, r5]) + FzF zq [28, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_28 = true := by decide +kernel
  simp only [chkB28_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 29, r2, r3, r4, r5]) - hH (keyL [28, 29, r2, r3, r4, r5]) +
      hV (keyT [28, 29, r2, r3, r4, r5]) - hV (keyB [28, 29, r2, r3, r4, r5]) + FzF zq [28, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_29 :
    ∀ r2, r2 < 64 → allowed (code3 28 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 29, r2, r3, r4, r5]) - hH (keyL [28, 29, r2, r3, r4, r5]) +
      hV (keyT [28, 29, r2, r3, r4, r5]) - hV (keyB [28, 29, r2, r3, r4, r5]) + FzF zq [28, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_29 = true := by decide +kernel
  simp only [chkB28_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 30, r2, r3, r4, r5]) - hH (keyL [28, 30, r2, r3, r4, r5]) +
      hV (keyT [28, 30, r2, r3, r4, r5]) - hV (keyB [28, 30, r2, r3, r4, r5]) + FzF zq [28, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_30 :
    ∀ r2, r2 < 64 → allowed (code3 28 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 30, r2, r3, r4, r5]) - hH (keyL [28, 30, r2, r3, r4, r5]) +
      hV (keyT [28, 30, r2, r3, r4, r5]) - hV (keyB [28, 30, r2, r3, r4, r5]) + FzF zq [28, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_30 = true := by decide +kernel
  simp only [chkB28_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 31, r2, r3, r4, r5]) - hH (keyL [28, 31, r2, r3, r4, r5]) +
      hV (keyT [28, 31, r2, r3, r4, r5]) - hV (keyB [28, 31, r2, r3, r4, r5]) + FzF zq [28, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_31 :
    ∀ r2, r2 < 64 → allowed (code3 28 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 31, r2, r3, r4, r5]) - hH (keyL [28, 31, r2, r3, r4, r5]) +
      hV (keyT [28, 31, r2, r3, r4, r5]) - hV (keyB [28, 31, r2, r3, r4, r5]) + FzF zq [28, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_31 = true := by decide +kernel
  simp only [chkB28_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 32, r2, r3, r4, r5]) - hH (keyL [28, 32, r2, r3, r4, r5]) +
      hV (keyT [28, 32, r2, r3, r4, r5]) - hV (keyB [28, 32, r2, r3, r4, r5]) + FzF zq [28, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_32 :
    ∀ r2, r2 < 64 → allowed (code3 28 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 32, r2, r3, r4, r5]) - hH (keyL [28, 32, r2, r3, r4, r5]) +
      hV (keyT [28, 32, r2, r3, r4, r5]) - hV (keyB [28, 32, r2, r3, r4, r5]) + FzF zq [28, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_32 = true := by decide +kernel
  simp only [chkB28_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 33, r2, r3, r4, r5]) - hH (keyL [28, 33, r2, r3, r4, r5]) +
      hV (keyT [28, 33, r2, r3, r4, r5]) - hV (keyB [28, 33, r2, r3, r4, r5]) + FzF zq [28, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_33 :
    ∀ r2, r2 < 64 → allowed (code3 28 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 33, r2, r3, r4, r5]) - hH (keyL [28, 33, r2, r3, r4, r5]) +
      hV (keyT [28, 33, r2, r3, r4, r5]) - hV (keyB [28, 33, r2, r3, r4, r5]) + FzF zq [28, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_33 = true := by decide +kernel
  simp only [chkB28_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 34, r2, r3, r4, r5]) - hH (keyL [28, 34, r2, r3, r4, r5]) +
      hV (keyT [28, 34, r2, r3, r4, r5]) - hV (keyB [28, 34, r2, r3, r4, r5]) + FzF zq [28, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_34 :
    ∀ r2, r2 < 64 → allowed (code3 28 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 34, r2, r3, r4, r5]) - hH (keyL [28, 34, r2, r3, r4, r5]) +
      hV (keyT [28, 34, r2, r3, r4, r5]) - hV (keyB [28, 34, r2, r3, r4, r5]) + FzF zq [28, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_34 = true := by decide +kernel
  simp only [chkB28_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 35, r2, r3, r4, r5]) - hH (keyL [28, 35, r2, r3, r4, r5]) +
      hV (keyT [28, 35, r2, r3, r4, r5]) - hV (keyB [28, 35, r2, r3, r4, r5]) + FzF zq [28, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_35 :
    ∀ r2, r2 < 64 → allowed (code3 28 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 35, r2, r3, r4, r5]) - hH (keyL [28, 35, r2, r3, r4, r5]) +
      hV (keyT [28, 35, r2, r3, r4, r5]) - hV (keyB [28, 35, r2, r3, r4, r5]) + FzF zq [28, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_35 = true := by decide +kernel
  simp only [chkB28_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 36, r2, r3, r4, r5]) - hH (keyL [28, 36, r2, r3, r4, r5]) +
      hV (keyT [28, 36, r2, r3, r4, r5]) - hV (keyB [28, 36, r2, r3, r4, r5]) + FzF zq [28, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_36 :
    ∀ r2, r2 < 64 → allowed (code3 28 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 36, r2, r3, r4, r5]) - hH (keyL [28, 36, r2, r3, r4, r5]) +
      hV (keyT [28, 36, r2, r3, r4, r5]) - hV (keyB [28, 36, r2, r3, r4, r5]) + FzF zq [28, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_36 = true := by decide +kernel
  simp only [chkB28_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 37, r2, r3, r4, r5]) - hH (keyL [28, 37, r2, r3, r4, r5]) +
      hV (keyT [28, 37, r2, r3, r4, r5]) - hV (keyB [28, 37, r2, r3, r4, r5]) + FzF zq [28, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_37 :
    ∀ r2, r2 < 64 → allowed (code3 28 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 37, r2, r3, r4, r5]) - hH (keyL [28, 37, r2, r3, r4, r5]) +
      hV (keyT [28, 37, r2, r3, r4, r5]) - hV (keyB [28, 37, r2, r3, r4, r5]) + FzF zq [28, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_37 = true := by decide +kernel
  simp only [chkB28_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 38, r2, r3, r4, r5]) - hH (keyL [28, 38, r2, r3, r4, r5]) +
      hV (keyT [28, 38, r2, r3, r4, r5]) - hV (keyB [28, 38, r2, r3, r4, r5]) + FzF zq [28, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_38 :
    ∀ r2, r2 < 64 → allowed (code3 28 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 38, r2, r3, r4, r5]) - hH (keyL [28, 38, r2, r3, r4, r5]) +
      hV (keyT [28, 38, r2, r3, r4, r5]) - hV (keyB [28, 38, r2, r3, r4, r5]) + FzF zq [28, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_38 = true := by decide +kernel
  simp only [chkB28_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 39, r2, r3, r4, r5]) - hH (keyL [28, 39, r2, r3, r4, r5]) +
      hV (keyT [28, 39, r2, r3, r4, r5]) - hV (keyB [28, 39, r2, r3, r4, r5]) + FzF zq [28, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_39 :
    ∀ r2, r2 < 64 → allowed (code3 28 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 39, r2, r3, r4, r5]) - hH (keyL [28, 39, r2, r3, r4, r5]) +
      hV (keyT [28, 39, r2, r3, r4, r5]) - hV (keyB [28, 39, r2, r3, r4, r5]) + FzF zq [28, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_39 = true := by decide +kernel
  simp only [chkB28_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 40, r2, r3, r4, r5]) - hH (keyL [28, 40, r2, r3, r4, r5]) +
      hV (keyT [28, 40, r2, r3, r4, r5]) - hV (keyB [28, 40, r2, r3, r4, r5]) + FzF zq [28, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_40 :
    ∀ r2, r2 < 64 → allowed (code3 28 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 40, r2, r3, r4, r5]) - hH (keyL [28, 40, r2, r3, r4, r5]) +
      hV (keyT [28, 40, r2, r3, r4, r5]) - hV (keyB [28, 40, r2, r3, r4, r5]) + FzF zq [28, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_40 = true := by decide +kernel
  simp only [chkB28_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 41, r2, r3, r4, r5]) - hH (keyL [28, 41, r2, r3, r4, r5]) +
      hV (keyT [28, 41, r2, r3, r4, r5]) - hV (keyB [28, 41, r2, r3, r4, r5]) + FzF zq [28, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_41 :
    ∀ r2, r2 < 64 → allowed (code3 28 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 41, r2, r3, r4, r5]) - hH (keyL [28, 41, r2, r3, r4, r5]) +
      hV (keyT [28, 41, r2, r3, r4, r5]) - hV (keyB [28, 41, r2, r3, r4, r5]) + FzF zq [28, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_41 = true := by decide +kernel
  simp only [chkB28_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 42, r2, r3, r4, r5]) - hH (keyL [28, 42, r2, r3, r4, r5]) +
      hV (keyT [28, 42, r2, r3, r4, r5]) - hV (keyB [28, 42, r2, r3, r4, r5]) + FzF zq [28, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_42 :
    ∀ r2, r2 < 64 → allowed (code3 28 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 42, r2, r3, r4, r5]) - hH (keyL [28, 42, r2, r3, r4, r5]) +
      hV (keyT [28, 42, r2, r3, r4, r5]) - hV (keyB [28, 42, r2, r3, r4, r5]) + FzF zq [28, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_42 = true := by decide +kernel
  simp only [chkB28_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 43, r2, r3, r4, r5]) - hH (keyL [28, 43, r2, r3, r4, r5]) +
      hV (keyT [28, 43, r2, r3, r4, r5]) - hV (keyB [28, 43, r2, r3, r4, r5]) + FzF zq [28, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_43 :
    ∀ r2, r2 < 64 → allowed (code3 28 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 43, r2, r3, r4, r5]) - hH (keyL [28, 43, r2, r3, r4, r5]) +
      hV (keyT [28, 43, r2, r3, r4, r5]) - hV (keyB [28, 43, r2, r3, r4, r5]) + FzF zq [28, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_43 = true := by decide +kernel
  simp only [chkB28_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 44, r2, r3, r4, r5]) - hH (keyL [28, 44, r2, r3, r4, r5]) +
      hV (keyT [28, 44, r2, r3, r4, r5]) - hV (keyB [28, 44, r2, r3, r4, r5]) + FzF zq [28, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_44 :
    ∀ r2, r2 < 64 → allowed (code3 28 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 44, r2, r3, r4, r5]) - hH (keyL [28, 44, r2, r3, r4, r5]) +
      hV (keyT [28, 44, r2, r3, r4, r5]) - hV (keyB [28, 44, r2, r3, r4, r5]) + FzF zq [28, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_44 = true := by decide +kernel
  simp only [chkB28_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 45, r2, r3, r4, r5]) - hH (keyL [28, 45, r2, r3, r4, r5]) +
      hV (keyT [28, 45, r2, r3, r4, r5]) - hV (keyB [28, 45, r2, r3, r4, r5]) + FzF zq [28, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_45 :
    ∀ r2, r2 < 64 → allowed (code3 28 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 45, r2, r3, r4, r5]) - hH (keyL [28, 45, r2, r3, r4, r5]) +
      hV (keyT [28, 45, r2, r3, r4, r5]) - hV (keyB [28, 45, r2, r3, r4, r5]) + FzF zq [28, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_45 = true := by decide +kernel
  simp only [chkB28_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 46, r2, r3, r4, r5]) - hH (keyL [28, 46, r2, r3, r4, r5]) +
      hV (keyT [28, 46, r2, r3, r4, r5]) - hV (keyB [28, 46, r2, r3, r4, r5]) + FzF zq [28, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_46 :
    ∀ r2, r2 < 64 → allowed (code3 28 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 46, r2, r3, r4, r5]) - hH (keyL [28, 46, r2, r3, r4, r5]) +
      hV (keyT [28, 46, r2, r3, r4, r5]) - hV (keyB [28, 46, r2, r3, r4, r5]) + FzF zq [28, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_46 = true := by decide +kernel
  simp only [chkB28_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 47, r2, r3, r4, r5]) - hH (keyL [28, 47, r2, r3, r4, r5]) +
      hV (keyT [28, 47, r2, r3, r4, r5]) - hV (keyB [28, 47, r2, r3, r4, r5]) + FzF zq [28, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_47 :
    ∀ r2, r2 < 64 → allowed (code3 28 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 47, r2, r3, r4, r5]) - hH (keyL [28, 47, r2, r3, r4, r5]) +
      hV (keyT [28, 47, r2, r3, r4, r5]) - hV (keyB [28, 47, r2, r3, r4, r5]) + FzF zq [28, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_47 = true := by decide +kernel
  simp only [chkB28_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 48, r2, r3, r4, r5]) - hH (keyL [28, 48, r2, r3, r4, r5]) +
      hV (keyT [28, 48, r2, r3, r4, r5]) - hV (keyB [28, 48, r2, r3, r4, r5]) + FzF zq [28, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_48 :
    ∀ r2, r2 < 64 → allowed (code3 28 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 48, r2, r3, r4, r5]) - hH (keyL [28, 48, r2, r3, r4, r5]) +
      hV (keyT [28, 48, r2, r3, r4, r5]) - hV (keyB [28, 48, r2, r3, r4, r5]) + FzF zq [28, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_48 = true := by decide +kernel
  simp only [chkB28_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 49, r2, r3, r4, r5]) - hH (keyL [28, 49, r2, r3, r4, r5]) +
      hV (keyT [28, 49, r2, r3, r4, r5]) - hV (keyB [28, 49, r2, r3, r4, r5]) + FzF zq [28, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_49 :
    ∀ r2, r2 < 64 → allowed (code3 28 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 49, r2, r3, r4, r5]) - hH (keyL [28, 49, r2, r3, r4, r5]) +
      hV (keyT [28, 49, r2, r3, r4, r5]) - hV (keyB [28, 49, r2, r3, r4, r5]) + FzF zq [28, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_49 = true := by decide +kernel
  simp only [chkB28_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 50, r2, r3, r4, r5]) - hH (keyL [28, 50, r2, r3, r4, r5]) +
      hV (keyT [28, 50, r2, r3, r4, r5]) - hV (keyB [28, 50, r2, r3, r4, r5]) + FzF zq [28, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_50 :
    ∀ r2, r2 < 64 → allowed (code3 28 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 50, r2, r3, r4, r5]) - hH (keyL [28, 50, r2, r3, r4, r5]) +
      hV (keyT [28, 50, r2, r3, r4, r5]) - hV (keyB [28, 50, r2, r3, r4, r5]) + FzF zq [28, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_50 = true := by decide +kernel
  simp only [chkB28_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 51, r2, r3, r4, r5]) - hH (keyL [28, 51, r2, r3, r4, r5]) +
      hV (keyT [28, 51, r2, r3, r4, r5]) - hV (keyB [28, 51, r2, r3, r4, r5]) + FzF zq [28, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_51 :
    ∀ r2, r2 < 64 → allowed (code3 28 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 51, r2, r3, r4, r5]) - hH (keyL [28, 51, r2, r3, r4, r5]) +
      hV (keyT [28, 51, r2, r3, r4, r5]) - hV (keyB [28, 51, r2, r3, r4, r5]) + FzF zq [28, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_51 = true := by decide +kernel
  simp only [chkB28_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 52, r2, r3, r4, r5]) - hH (keyL [28, 52, r2, r3, r4, r5]) +
      hV (keyT [28, 52, r2, r3, r4, r5]) - hV (keyB [28, 52, r2, r3, r4, r5]) + FzF zq [28, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_52 :
    ∀ r2, r2 < 64 → allowed (code3 28 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 52, r2, r3, r4, r5]) - hH (keyL [28, 52, r2, r3, r4, r5]) +
      hV (keyT [28, 52, r2, r3, r4, r5]) - hV (keyB [28, 52, r2, r3, r4, r5]) + FzF zq [28, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_52 = true := by decide +kernel
  simp only [chkB28_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 53, r2, r3, r4, r5]) - hH (keyL [28, 53, r2, r3, r4, r5]) +
      hV (keyT [28, 53, r2, r3, r4, r5]) - hV (keyB [28, 53, r2, r3, r4, r5]) + FzF zq [28, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_53 :
    ∀ r2, r2 < 64 → allowed (code3 28 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 53, r2, r3, r4, r5]) - hH (keyL [28, 53, r2, r3, r4, r5]) +
      hV (keyT [28, 53, r2, r3, r4, r5]) - hV (keyB [28, 53, r2, r3, r4, r5]) + FzF zq [28, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_53 = true := by decide +kernel
  simp only [chkB28_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 54, r2, r3, r4, r5]) - hH (keyL [28, 54, r2, r3, r4, r5]) +
      hV (keyT [28, 54, r2, r3, r4, r5]) - hV (keyB [28, 54, r2, r3, r4, r5]) + FzF zq [28, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_54 :
    ∀ r2, r2 < 64 → allowed (code3 28 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 54, r2, r3, r4, r5]) - hH (keyL [28, 54, r2, r3, r4, r5]) +
      hV (keyT [28, 54, r2, r3, r4, r5]) - hV (keyB [28, 54, r2, r3, r4, r5]) + FzF zq [28, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_54 = true := by decide +kernel
  simp only [chkB28_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 55, r2, r3, r4, r5]) - hH (keyL [28, 55, r2, r3, r4, r5]) +
      hV (keyT [28, 55, r2, r3, r4, r5]) - hV (keyB [28, 55, r2, r3, r4, r5]) + FzF zq [28, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_55 :
    ∀ r2, r2 < 64 → allowed (code3 28 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 55, r2, r3, r4, r5]) - hH (keyL [28, 55, r2, r3, r4, r5]) +
      hV (keyT [28, 55, r2, r3, r4, r5]) - hV (keyB [28, 55, r2, r3, r4, r5]) + FzF zq [28, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_55 = true := by decide +kernel
  simp only [chkB28_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 56, r2, r3, r4, r5]) - hH (keyL [28, 56, r2, r3, r4, r5]) +
      hV (keyT [28, 56, r2, r3, r4, r5]) - hV (keyB [28, 56, r2, r3, r4, r5]) + FzF zq [28, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_56 :
    ∀ r2, r2 < 64 → allowed (code3 28 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 56, r2, r3, r4, r5]) - hH (keyL [28, 56, r2, r3, r4, r5]) +
      hV (keyT [28, 56, r2, r3, r4, r5]) - hV (keyB [28, 56, r2, r3, r4, r5]) + FzF zq [28, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_56 = true := by decide +kernel
  simp only [chkB28_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 57, r2, r3, r4, r5]) - hH (keyL [28, 57, r2, r3, r4, r5]) +
      hV (keyT [28, 57, r2, r3, r4, r5]) - hV (keyB [28, 57, r2, r3, r4, r5]) + FzF zq [28, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_57 :
    ∀ r2, r2 < 64 → allowed (code3 28 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 57, r2, r3, r4, r5]) - hH (keyL [28, 57, r2, r3, r4, r5]) +
      hV (keyT [28, 57, r2, r3, r4, r5]) - hV (keyB [28, 57, r2, r3, r4, r5]) + FzF zq [28, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_57 = true := by decide +kernel
  simp only [chkB28_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 58, r2, r3, r4, r5]) - hH (keyL [28, 58, r2, r3, r4, r5]) +
      hV (keyT [28, 58, r2, r3, r4, r5]) - hV (keyB [28, 58, r2, r3, r4, r5]) + FzF zq [28, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_58 :
    ∀ r2, r2 < 64 → allowed (code3 28 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 58, r2, r3, r4, r5]) - hH (keyL [28, 58, r2, r3, r4, r5]) +
      hV (keyT [28, 58, r2, r3, r4, r5]) - hV (keyB [28, 58, r2, r3, r4, r5]) + FzF zq [28, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_58 = true := by decide +kernel
  simp only [chkB28_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 59, r2, r3, r4, r5]) - hH (keyL [28, 59, r2, r3, r4, r5]) +
      hV (keyT [28, 59, r2, r3, r4, r5]) - hV (keyB [28, 59, r2, r3, r4, r5]) + FzF zq [28, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_59 :
    ∀ r2, r2 < 64 → allowed (code3 28 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 59, r2, r3, r4, r5]) - hH (keyL [28, 59, r2, r3, r4, r5]) +
      hV (keyT [28, 59, r2, r3, r4, r5]) - hV (keyB [28, 59, r2, r3, r4, r5]) + FzF zq [28, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_59 = true := by decide +kernel
  simp only [chkB28_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 60, r2, r3, r4, r5]) - hH (keyL [28, 60, r2, r3, r4, r5]) +
      hV (keyT [28, 60, r2, r3, r4, r5]) - hV (keyB [28, 60, r2, r3, r4, r5]) + FzF zq [28, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_60 :
    ∀ r2, r2 < 64 → allowed (code3 28 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 60, r2, r3, r4, r5]) - hH (keyL [28, 60, r2, r3, r4, r5]) +
      hV (keyT [28, 60, r2, r3, r4, r5]) - hV (keyB [28, 60, r2, r3, r4, r5]) + FzF zq [28, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_60 = true := by decide +kernel
  simp only [chkB28_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 61, r2, r3, r4, r5]) - hH (keyL [28, 61, r2, r3, r4, r5]) +
      hV (keyT [28, 61, r2, r3, r4, r5]) - hV (keyB [28, 61, r2, r3, r4, r5]) + FzF zq [28, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_61 :
    ∀ r2, r2 < 64 → allowed (code3 28 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 61, r2, r3, r4, r5]) - hH (keyL [28, 61, r2, r3, r4, r5]) +
      hV (keyT [28, 61, r2, r3, r4, r5]) - hV (keyB [28, 61, r2, r3, r4, r5]) + FzF zq [28, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_61 = true := by decide +kernel
  simp only [chkB28_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 62, r2, r3, r4, r5]) - hH (keyL [28, 62, r2, r3, r4, r5]) +
      hV (keyT [28, 62, r2, r3, r4, r5]) - hV (keyB [28, 62, r2, r3, r4, r5]) + FzF zq [28, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_62 :
    ∀ r2, r2 < 64 → allowed (code3 28 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 62, r2, r3, r4, r5]) - hH (keyL [28, 62, r2, r3, r4, r5]) +
      hV (keyT [28, 62, r2, r3, r4, r5]) - hV (keyB [28, 62, r2, r3, r4, r5]) + FzF zq [28, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_62 = true := by decide +kernel
  simp only [chkB28_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB28_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 28 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [28, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 63, r2, r3, r4, r5]) - hH (keyL [28, 63, r2, r3, r4, r5]) +
      hV (keyT [28, 63, r2, r3, r4, r5]) - hV (keyB [28, 63, r2, r3, r4, r5]) + FzF zq [28, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk28_63 :
    ∀ r2, r2 < 64 → allowed (code3 28 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, 63, r2, r3, r4, r5]) - hH (keyL [28, 63, r2, r3, r4, r5]) +
      hV (keyT [28, 63, r2, r3, r4, r5]) - hV (keyB [28, 63, r2, r3, r4, r5]) + FzF zq [28, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB28_63 = true := by decide +kernel
  simp only [chkB28_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 28 satisfies the certificate inequality. -/
theorem chk28 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 28 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [28, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [28, r1, r2, r3, r4, r5]) - hH (keyL [28, r1, r2, r3, r4, r5]) +
      hV (keyT [28, r1, r2, r3, r4, r5]) - hV (keyB [28, r1, r2, r3, r4, r5]) + FzF zq [28, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk28_0
  · exact chk28_1
  · exact chk28_2
  · exact chk28_3
  · exact chk28_4
  · exact chk28_5
  · exact chk28_6
  · exact chk28_7
  · exact chk28_8
  · exact chk28_9
  · exact chk28_10
  · exact chk28_11
  · exact chk28_12
  · exact chk28_13
  · exact chk28_14
  · exact chk28_15
  · exact chk28_16
  · exact chk28_17
  · exact chk28_18
  · exact chk28_19
  · exact chk28_20
  · exact chk28_21
  · exact chk28_22
  · exact chk28_23
  · exact chk28_24
  · exact chk28_25
  · exact chk28_26
  · exact chk28_27
  · exact chk28_28
  · exact chk28_29
  · exact chk28_30
  · exact chk28_31
  · exact chk28_32
  · exact chk28_33
  · exact chk28_34
  · exact chk28_35
  · exact chk28_36
  · exact chk28_37
  · exact chk28_38
  · exact chk28_39
  · exact chk28_40
  · exact chk28_41
  · exact chk28_42
  · exact chk28_43
  · exact chk28_44
  · exact chk28_45
  · exact chk28_46
  · exact chk28_47
  · exact chk28_48
  · exact chk28_49
  · exact chk28_50
  · exact chk28_51
  · exact chk28_52
  · exact chk28_53
  · exact chk28_54
  · exact chk28_55
  · exact chk28_56
  · exact chk28_57
  · exact chk28_58
  · exact chk28_59
  · exact chk28_60
  · exact chk28_61
  · exact chk28_62
  · exact chk28_63

end ThinCoupled.Proto6
