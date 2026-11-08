import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB10_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 0, r2, r3, r4, r5]) - hH (keyL [10, 0, r2, r3, r4, r5]) +
      hV (keyT [10, 0, r2, r3, r4, r5]) - hV (keyB [10, 0, r2, r3, r4, r5]) + FzF zq [10, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_0 :
    ∀ r2, r2 < 64 → allowed (code3 10 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 0, r2, r3, r4, r5]) - hH (keyL [10, 0, r2, r3, r4, r5]) +
      hV (keyT [10, 0, r2, r3, r4, r5]) - hV (keyB [10, 0, r2, r3, r4, r5]) + FzF zq [10, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_0 = true := by decide +kernel
  simp only [chkB10_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 1, r2, r3, r4, r5]) - hH (keyL [10, 1, r2, r3, r4, r5]) +
      hV (keyT [10, 1, r2, r3, r4, r5]) - hV (keyB [10, 1, r2, r3, r4, r5]) + FzF zq [10, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_1 :
    ∀ r2, r2 < 64 → allowed (code3 10 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 1, r2, r3, r4, r5]) - hH (keyL [10, 1, r2, r3, r4, r5]) +
      hV (keyT [10, 1, r2, r3, r4, r5]) - hV (keyB [10, 1, r2, r3, r4, r5]) + FzF zq [10, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_1 = true := by decide +kernel
  simp only [chkB10_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 2, r2, r3, r4, r5]) - hH (keyL [10, 2, r2, r3, r4, r5]) +
      hV (keyT [10, 2, r2, r3, r4, r5]) - hV (keyB [10, 2, r2, r3, r4, r5]) + FzF zq [10, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_2 :
    ∀ r2, r2 < 64 → allowed (code3 10 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 2, r2, r3, r4, r5]) - hH (keyL [10, 2, r2, r3, r4, r5]) +
      hV (keyT [10, 2, r2, r3, r4, r5]) - hV (keyB [10, 2, r2, r3, r4, r5]) + FzF zq [10, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_2 = true := by decide +kernel
  simp only [chkB10_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 3, r2, r3, r4, r5]) - hH (keyL [10, 3, r2, r3, r4, r5]) +
      hV (keyT [10, 3, r2, r3, r4, r5]) - hV (keyB [10, 3, r2, r3, r4, r5]) + FzF zq [10, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_3 :
    ∀ r2, r2 < 64 → allowed (code3 10 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 3, r2, r3, r4, r5]) - hH (keyL [10, 3, r2, r3, r4, r5]) +
      hV (keyT [10, 3, r2, r3, r4, r5]) - hV (keyB [10, 3, r2, r3, r4, r5]) + FzF zq [10, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_3 = true := by decide +kernel
  simp only [chkB10_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 4, r2, r3, r4, r5]) - hH (keyL [10, 4, r2, r3, r4, r5]) +
      hV (keyT [10, 4, r2, r3, r4, r5]) - hV (keyB [10, 4, r2, r3, r4, r5]) + FzF zq [10, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_4 :
    ∀ r2, r2 < 64 → allowed (code3 10 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 4, r2, r3, r4, r5]) - hH (keyL [10, 4, r2, r3, r4, r5]) +
      hV (keyT [10, 4, r2, r3, r4, r5]) - hV (keyB [10, 4, r2, r3, r4, r5]) + FzF zq [10, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_4 = true := by decide +kernel
  simp only [chkB10_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 5, r2, r3, r4, r5]) - hH (keyL [10, 5, r2, r3, r4, r5]) +
      hV (keyT [10, 5, r2, r3, r4, r5]) - hV (keyB [10, 5, r2, r3, r4, r5]) + FzF zq [10, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_5 :
    ∀ r2, r2 < 64 → allowed (code3 10 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 5, r2, r3, r4, r5]) - hH (keyL [10, 5, r2, r3, r4, r5]) +
      hV (keyT [10, 5, r2, r3, r4, r5]) - hV (keyB [10, 5, r2, r3, r4, r5]) + FzF zq [10, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_5 = true := by decide +kernel
  simp only [chkB10_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 6, r2, r3, r4, r5]) - hH (keyL [10, 6, r2, r3, r4, r5]) +
      hV (keyT [10, 6, r2, r3, r4, r5]) - hV (keyB [10, 6, r2, r3, r4, r5]) + FzF zq [10, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_6 :
    ∀ r2, r2 < 64 → allowed (code3 10 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 6, r2, r3, r4, r5]) - hH (keyL [10, 6, r2, r3, r4, r5]) +
      hV (keyT [10, 6, r2, r3, r4, r5]) - hV (keyB [10, 6, r2, r3, r4, r5]) + FzF zq [10, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_6 = true := by decide +kernel
  simp only [chkB10_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 7, r2, r3, r4, r5]) - hH (keyL [10, 7, r2, r3, r4, r5]) +
      hV (keyT [10, 7, r2, r3, r4, r5]) - hV (keyB [10, 7, r2, r3, r4, r5]) + FzF zq [10, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_7 :
    ∀ r2, r2 < 64 → allowed (code3 10 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 7, r2, r3, r4, r5]) - hH (keyL [10, 7, r2, r3, r4, r5]) +
      hV (keyT [10, 7, r2, r3, r4, r5]) - hV (keyB [10, 7, r2, r3, r4, r5]) + FzF zq [10, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_7 = true := by decide +kernel
  simp only [chkB10_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 8, r2, r3, r4, r5]) - hH (keyL [10, 8, r2, r3, r4, r5]) +
      hV (keyT [10, 8, r2, r3, r4, r5]) - hV (keyB [10, 8, r2, r3, r4, r5]) + FzF zq [10, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_8 :
    ∀ r2, r2 < 64 → allowed (code3 10 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 8, r2, r3, r4, r5]) - hH (keyL [10, 8, r2, r3, r4, r5]) +
      hV (keyT [10, 8, r2, r3, r4, r5]) - hV (keyB [10, 8, r2, r3, r4, r5]) + FzF zq [10, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_8 = true := by decide +kernel
  simp only [chkB10_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 9, r2, r3, r4, r5]) - hH (keyL [10, 9, r2, r3, r4, r5]) +
      hV (keyT [10, 9, r2, r3, r4, r5]) - hV (keyB [10, 9, r2, r3, r4, r5]) + FzF zq [10, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_9 :
    ∀ r2, r2 < 64 → allowed (code3 10 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 9, r2, r3, r4, r5]) - hH (keyL [10, 9, r2, r3, r4, r5]) +
      hV (keyT [10, 9, r2, r3, r4, r5]) - hV (keyB [10, 9, r2, r3, r4, r5]) + FzF zq [10, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_9 = true := by decide +kernel
  simp only [chkB10_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 10, r2, r3, r4, r5]) - hH (keyL [10, 10, r2, r3, r4, r5]) +
      hV (keyT [10, 10, r2, r3, r4, r5]) - hV (keyB [10, 10, r2, r3, r4, r5]) + FzF zq [10, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_10 :
    ∀ r2, r2 < 64 → allowed (code3 10 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 10, r2, r3, r4, r5]) - hH (keyL [10, 10, r2, r3, r4, r5]) +
      hV (keyT [10, 10, r2, r3, r4, r5]) - hV (keyB [10, 10, r2, r3, r4, r5]) + FzF zq [10, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_10 = true := by decide +kernel
  simp only [chkB10_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 11, r2, r3, r4, r5]) - hH (keyL [10, 11, r2, r3, r4, r5]) +
      hV (keyT [10, 11, r2, r3, r4, r5]) - hV (keyB [10, 11, r2, r3, r4, r5]) + FzF zq [10, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_11 :
    ∀ r2, r2 < 64 → allowed (code3 10 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 11, r2, r3, r4, r5]) - hH (keyL [10, 11, r2, r3, r4, r5]) +
      hV (keyT [10, 11, r2, r3, r4, r5]) - hV (keyB [10, 11, r2, r3, r4, r5]) + FzF zq [10, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_11 = true := by decide +kernel
  simp only [chkB10_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 12, r2, r3, r4, r5]) - hH (keyL [10, 12, r2, r3, r4, r5]) +
      hV (keyT [10, 12, r2, r3, r4, r5]) - hV (keyB [10, 12, r2, r3, r4, r5]) + FzF zq [10, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_12 :
    ∀ r2, r2 < 64 → allowed (code3 10 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 12, r2, r3, r4, r5]) - hH (keyL [10, 12, r2, r3, r4, r5]) +
      hV (keyT [10, 12, r2, r3, r4, r5]) - hV (keyB [10, 12, r2, r3, r4, r5]) + FzF zq [10, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_12 = true := by decide +kernel
  simp only [chkB10_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 13, r2, r3, r4, r5]) - hH (keyL [10, 13, r2, r3, r4, r5]) +
      hV (keyT [10, 13, r2, r3, r4, r5]) - hV (keyB [10, 13, r2, r3, r4, r5]) + FzF zq [10, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_13 :
    ∀ r2, r2 < 64 → allowed (code3 10 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 13, r2, r3, r4, r5]) - hH (keyL [10, 13, r2, r3, r4, r5]) +
      hV (keyT [10, 13, r2, r3, r4, r5]) - hV (keyB [10, 13, r2, r3, r4, r5]) + FzF zq [10, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_13 = true := by decide +kernel
  simp only [chkB10_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 14, r2, r3, r4, r5]) - hH (keyL [10, 14, r2, r3, r4, r5]) +
      hV (keyT [10, 14, r2, r3, r4, r5]) - hV (keyB [10, 14, r2, r3, r4, r5]) + FzF zq [10, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_14 :
    ∀ r2, r2 < 64 → allowed (code3 10 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 14, r2, r3, r4, r5]) - hH (keyL [10, 14, r2, r3, r4, r5]) +
      hV (keyT [10, 14, r2, r3, r4, r5]) - hV (keyB [10, 14, r2, r3, r4, r5]) + FzF zq [10, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_14 = true := by decide +kernel
  simp only [chkB10_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 15, r2, r3, r4, r5]) - hH (keyL [10, 15, r2, r3, r4, r5]) +
      hV (keyT [10, 15, r2, r3, r4, r5]) - hV (keyB [10, 15, r2, r3, r4, r5]) + FzF zq [10, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_15 :
    ∀ r2, r2 < 64 → allowed (code3 10 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 15, r2, r3, r4, r5]) - hH (keyL [10, 15, r2, r3, r4, r5]) +
      hV (keyT [10, 15, r2, r3, r4, r5]) - hV (keyB [10, 15, r2, r3, r4, r5]) + FzF zq [10, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_15 = true := by decide +kernel
  simp only [chkB10_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 16, r2, r3, r4, r5]) - hH (keyL [10, 16, r2, r3, r4, r5]) +
      hV (keyT [10, 16, r2, r3, r4, r5]) - hV (keyB [10, 16, r2, r3, r4, r5]) + FzF zq [10, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_16 :
    ∀ r2, r2 < 64 → allowed (code3 10 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 16, r2, r3, r4, r5]) - hH (keyL [10, 16, r2, r3, r4, r5]) +
      hV (keyT [10, 16, r2, r3, r4, r5]) - hV (keyB [10, 16, r2, r3, r4, r5]) + FzF zq [10, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_16 = true := by decide +kernel
  simp only [chkB10_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 17, r2, r3, r4, r5]) - hH (keyL [10, 17, r2, r3, r4, r5]) +
      hV (keyT [10, 17, r2, r3, r4, r5]) - hV (keyB [10, 17, r2, r3, r4, r5]) + FzF zq [10, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_17 :
    ∀ r2, r2 < 64 → allowed (code3 10 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 17, r2, r3, r4, r5]) - hH (keyL [10, 17, r2, r3, r4, r5]) +
      hV (keyT [10, 17, r2, r3, r4, r5]) - hV (keyB [10, 17, r2, r3, r4, r5]) + FzF zq [10, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_17 = true := by decide +kernel
  simp only [chkB10_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 18, r2, r3, r4, r5]) - hH (keyL [10, 18, r2, r3, r4, r5]) +
      hV (keyT [10, 18, r2, r3, r4, r5]) - hV (keyB [10, 18, r2, r3, r4, r5]) + FzF zq [10, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_18 :
    ∀ r2, r2 < 64 → allowed (code3 10 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 18, r2, r3, r4, r5]) - hH (keyL [10, 18, r2, r3, r4, r5]) +
      hV (keyT [10, 18, r2, r3, r4, r5]) - hV (keyB [10, 18, r2, r3, r4, r5]) + FzF zq [10, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_18 = true := by decide +kernel
  simp only [chkB10_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 19, r2, r3, r4, r5]) - hH (keyL [10, 19, r2, r3, r4, r5]) +
      hV (keyT [10, 19, r2, r3, r4, r5]) - hV (keyB [10, 19, r2, r3, r4, r5]) + FzF zq [10, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_19 :
    ∀ r2, r2 < 64 → allowed (code3 10 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 19, r2, r3, r4, r5]) - hH (keyL [10, 19, r2, r3, r4, r5]) +
      hV (keyT [10, 19, r2, r3, r4, r5]) - hV (keyB [10, 19, r2, r3, r4, r5]) + FzF zq [10, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_19 = true := by decide +kernel
  simp only [chkB10_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 20, r2, r3, r4, r5]) - hH (keyL [10, 20, r2, r3, r4, r5]) +
      hV (keyT [10, 20, r2, r3, r4, r5]) - hV (keyB [10, 20, r2, r3, r4, r5]) + FzF zq [10, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_20 :
    ∀ r2, r2 < 64 → allowed (code3 10 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 20, r2, r3, r4, r5]) - hH (keyL [10, 20, r2, r3, r4, r5]) +
      hV (keyT [10, 20, r2, r3, r4, r5]) - hV (keyB [10, 20, r2, r3, r4, r5]) + FzF zq [10, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_20 = true := by decide +kernel
  simp only [chkB10_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 21, r2, r3, r4, r5]) - hH (keyL [10, 21, r2, r3, r4, r5]) +
      hV (keyT [10, 21, r2, r3, r4, r5]) - hV (keyB [10, 21, r2, r3, r4, r5]) + FzF zq [10, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_21 :
    ∀ r2, r2 < 64 → allowed (code3 10 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 21, r2, r3, r4, r5]) - hH (keyL [10, 21, r2, r3, r4, r5]) +
      hV (keyT [10, 21, r2, r3, r4, r5]) - hV (keyB [10, 21, r2, r3, r4, r5]) + FzF zq [10, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_21 = true := by decide +kernel
  simp only [chkB10_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 22, r2, r3, r4, r5]) - hH (keyL [10, 22, r2, r3, r4, r5]) +
      hV (keyT [10, 22, r2, r3, r4, r5]) - hV (keyB [10, 22, r2, r3, r4, r5]) + FzF zq [10, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_22 :
    ∀ r2, r2 < 64 → allowed (code3 10 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 22, r2, r3, r4, r5]) - hH (keyL [10, 22, r2, r3, r4, r5]) +
      hV (keyT [10, 22, r2, r3, r4, r5]) - hV (keyB [10, 22, r2, r3, r4, r5]) + FzF zq [10, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_22 = true := by decide +kernel
  simp only [chkB10_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 23, r2, r3, r4, r5]) - hH (keyL [10, 23, r2, r3, r4, r5]) +
      hV (keyT [10, 23, r2, r3, r4, r5]) - hV (keyB [10, 23, r2, r3, r4, r5]) + FzF zq [10, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_23 :
    ∀ r2, r2 < 64 → allowed (code3 10 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 23, r2, r3, r4, r5]) - hH (keyL [10, 23, r2, r3, r4, r5]) +
      hV (keyT [10, 23, r2, r3, r4, r5]) - hV (keyB [10, 23, r2, r3, r4, r5]) + FzF zq [10, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_23 = true := by decide +kernel
  simp only [chkB10_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 24, r2, r3, r4, r5]) - hH (keyL [10, 24, r2, r3, r4, r5]) +
      hV (keyT [10, 24, r2, r3, r4, r5]) - hV (keyB [10, 24, r2, r3, r4, r5]) + FzF zq [10, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_24 :
    ∀ r2, r2 < 64 → allowed (code3 10 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 24, r2, r3, r4, r5]) - hH (keyL [10, 24, r2, r3, r4, r5]) +
      hV (keyT [10, 24, r2, r3, r4, r5]) - hV (keyB [10, 24, r2, r3, r4, r5]) + FzF zq [10, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_24 = true := by decide +kernel
  simp only [chkB10_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 25, r2, r3, r4, r5]) - hH (keyL [10, 25, r2, r3, r4, r5]) +
      hV (keyT [10, 25, r2, r3, r4, r5]) - hV (keyB [10, 25, r2, r3, r4, r5]) + FzF zq [10, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_25 :
    ∀ r2, r2 < 64 → allowed (code3 10 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 25, r2, r3, r4, r5]) - hH (keyL [10, 25, r2, r3, r4, r5]) +
      hV (keyT [10, 25, r2, r3, r4, r5]) - hV (keyB [10, 25, r2, r3, r4, r5]) + FzF zq [10, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_25 = true := by decide +kernel
  simp only [chkB10_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 26, r2, r3, r4, r5]) - hH (keyL [10, 26, r2, r3, r4, r5]) +
      hV (keyT [10, 26, r2, r3, r4, r5]) - hV (keyB [10, 26, r2, r3, r4, r5]) + FzF zq [10, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_26 :
    ∀ r2, r2 < 64 → allowed (code3 10 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 26, r2, r3, r4, r5]) - hH (keyL [10, 26, r2, r3, r4, r5]) +
      hV (keyT [10, 26, r2, r3, r4, r5]) - hV (keyB [10, 26, r2, r3, r4, r5]) + FzF zq [10, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_26 = true := by decide +kernel
  simp only [chkB10_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 27, r2, r3, r4, r5]) - hH (keyL [10, 27, r2, r3, r4, r5]) +
      hV (keyT [10, 27, r2, r3, r4, r5]) - hV (keyB [10, 27, r2, r3, r4, r5]) + FzF zq [10, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_27 :
    ∀ r2, r2 < 64 → allowed (code3 10 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 27, r2, r3, r4, r5]) - hH (keyL [10, 27, r2, r3, r4, r5]) +
      hV (keyT [10, 27, r2, r3, r4, r5]) - hV (keyB [10, 27, r2, r3, r4, r5]) + FzF zq [10, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_27 = true := by decide +kernel
  simp only [chkB10_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 28, r2, r3, r4, r5]) - hH (keyL [10, 28, r2, r3, r4, r5]) +
      hV (keyT [10, 28, r2, r3, r4, r5]) - hV (keyB [10, 28, r2, r3, r4, r5]) + FzF zq [10, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_28 :
    ∀ r2, r2 < 64 → allowed (code3 10 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 28, r2, r3, r4, r5]) - hH (keyL [10, 28, r2, r3, r4, r5]) +
      hV (keyT [10, 28, r2, r3, r4, r5]) - hV (keyB [10, 28, r2, r3, r4, r5]) + FzF zq [10, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_28 = true := by decide +kernel
  simp only [chkB10_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 29, r2, r3, r4, r5]) - hH (keyL [10, 29, r2, r3, r4, r5]) +
      hV (keyT [10, 29, r2, r3, r4, r5]) - hV (keyB [10, 29, r2, r3, r4, r5]) + FzF zq [10, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_29 :
    ∀ r2, r2 < 64 → allowed (code3 10 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 29, r2, r3, r4, r5]) - hH (keyL [10, 29, r2, r3, r4, r5]) +
      hV (keyT [10, 29, r2, r3, r4, r5]) - hV (keyB [10, 29, r2, r3, r4, r5]) + FzF zq [10, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_29 = true := by decide +kernel
  simp only [chkB10_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 30, r2, r3, r4, r5]) - hH (keyL [10, 30, r2, r3, r4, r5]) +
      hV (keyT [10, 30, r2, r3, r4, r5]) - hV (keyB [10, 30, r2, r3, r4, r5]) + FzF zq [10, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_30 :
    ∀ r2, r2 < 64 → allowed (code3 10 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 30, r2, r3, r4, r5]) - hH (keyL [10, 30, r2, r3, r4, r5]) +
      hV (keyT [10, 30, r2, r3, r4, r5]) - hV (keyB [10, 30, r2, r3, r4, r5]) + FzF zq [10, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_30 = true := by decide +kernel
  simp only [chkB10_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 31, r2, r3, r4, r5]) - hH (keyL [10, 31, r2, r3, r4, r5]) +
      hV (keyT [10, 31, r2, r3, r4, r5]) - hV (keyB [10, 31, r2, r3, r4, r5]) + FzF zq [10, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_31 :
    ∀ r2, r2 < 64 → allowed (code3 10 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 31, r2, r3, r4, r5]) - hH (keyL [10, 31, r2, r3, r4, r5]) +
      hV (keyT [10, 31, r2, r3, r4, r5]) - hV (keyB [10, 31, r2, r3, r4, r5]) + FzF zq [10, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_31 = true := by decide +kernel
  simp only [chkB10_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 32, r2, r3, r4, r5]) - hH (keyL [10, 32, r2, r3, r4, r5]) +
      hV (keyT [10, 32, r2, r3, r4, r5]) - hV (keyB [10, 32, r2, r3, r4, r5]) + FzF zq [10, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_32 :
    ∀ r2, r2 < 64 → allowed (code3 10 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 32, r2, r3, r4, r5]) - hH (keyL [10, 32, r2, r3, r4, r5]) +
      hV (keyT [10, 32, r2, r3, r4, r5]) - hV (keyB [10, 32, r2, r3, r4, r5]) + FzF zq [10, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_32 = true := by decide +kernel
  simp only [chkB10_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 33, r2, r3, r4, r5]) - hH (keyL [10, 33, r2, r3, r4, r5]) +
      hV (keyT [10, 33, r2, r3, r4, r5]) - hV (keyB [10, 33, r2, r3, r4, r5]) + FzF zq [10, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_33 :
    ∀ r2, r2 < 64 → allowed (code3 10 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 33, r2, r3, r4, r5]) - hH (keyL [10, 33, r2, r3, r4, r5]) +
      hV (keyT [10, 33, r2, r3, r4, r5]) - hV (keyB [10, 33, r2, r3, r4, r5]) + FzF zq [10, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_33 = true := by decide +kernel
  simp only [chkB10_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 34, r2, r3, r4, r5]) - hH (keyL [10, 34, r2, r3, r4, r5]) +
      hV (keyT [10, 34, r2, r3, r4, r5]) - hV (keyB [10, 34, r2, r3, r4, r5]) + FzF zq [10, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_34 :
    ∀ r2, r2 < 64 → allowed (code3 10 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 34, r2, r3, r4, r5]) - hH (keyL [10, 34, r2, r3, r4, r5]) +
      hV (keyT [10, 34, r2, r3, r4, r5]) - hV (keyB [10, 34, r2, r3, r4, r5]) + FzF zq [10, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_34 = true := by decide +kernel
  simp only [chkB10_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 35, r2, r3, r4, r5]) - hH (keyL [10, 35, r2, r3, r4, r5]) +
      hV (keyT [10, 35, r2, r3, r4, r5]) - hV (keyB [10, 35, r2, r3, r4, r5]) + FzF zq [10, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_35 :
    ∀ r2, r2 < 64 → allowed (code3 10 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 35, r2, r3, r4, r5]) - hH (keyL [10, 35, r2, r3, r4, r5]) +
      hV (keyT [10, 35, r2, r3, r4, r5]) - hV (keyB [10, 35, r2, r3, r4, r5]) + FzF zq [10, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_35 = true := by decide +kernel
  simp only [chkB10_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 36, r2, r3, r4, r5]) - hH (keyL [10, 36, r2, r3, r4, r5]) +
      hV (keyT [10, 36, r2, r3, r4, r5]) - hV (keyB [10, 36, r2, r3, r4, r5]) + FzF zq [10, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_36 :
    ∀ r2, r2 < 64 → allowed (code3 10 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 36, r2, r3, r4, r5]) - hH (keyL [10, 36, r2, r3, r4, r5]) +
      hV (keyT [10, 36, r2, r3, r4, r5]) - hV (keyB [10, 36, r2, r3, r4, r5]) + FzF zq [10, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_36 = true := by decide +kernel
  simp only [chkB10_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 37, r2, r3, r4, r5]) - hH (keyL [10, 37, r2, r3, r4, r5]) +
      hV (keyT [10, 37, r2, r3, r4, r5]) - hV (keyB [10, 37, r2, r3, r4, r5]) + FzF zq [10, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_37 :
    ∀ r2, r2 < 64 → allowed (code3 10 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 37, r2, r3, r4, r5]) - hH (keyL [10, 37, r2, r3, r4, r5]) +
      hV (keyT [10, 37, r2, r3, r4, r5]) - hV (keyB [10, 37, r2, r3, r4, r5]) + FzF zq [10, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_37 = true := by decide +kernel
  simp only [chkB10_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 38, r2, r3, r4, r5]) - hH (keyL [10, 38, r2, r3, r4, r5]) +
      hV (keyT [10, 38, r2, r3, r4, r5]) - hV (keyB [10, 38, r2, r3, r4, r5]) + FzF zq [10, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_38 :
    ∀ r2, r2 < 64 → allowed (code3 10 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 38, r2, r3, r4, r5]) - hH (keyL [10, 38, r2, r3, r4, r5]) +
      hV (keyT [10, 38, r2, r3, r4, r5]) - hV (keyB [10, 38, r2, r3, r4, r5]) + FzF zq [10, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_38 = true := by decide +kernel
  simp only [chkB10_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 39, r2, r3, r4, r5]) - hH (keyL [10, 39, r2, r3, r4, r5]) +
      hV (keyT [10, 39, r2, r3, r4, r5]) - hV (keyB [10, 39, r2, r3, r4, r5]) + FzF zq [10, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_39 :
    ∀ r2, r2 < 64 → allowed (code3 10 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 39, r2, r3, r4, r5]) - hH (keyL [10, 39, r2, r3, r4, r5]) +
      hV (keyT [10, 39, r2, r3, r4, r5]) - hV (keyB [10, 39, r2, r3, r4, r5]) + FzF zq [10, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_39 = true := by decide +kernel
  simp only [chkB10_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 40, r2, r3, r4, r5]) - hH (keyL [10, 40, r2, r3, r4, r5]) +
      hV (keyT [10, 40, r2, r3, r4, r5]) - hV (keyB [10, 40, r2, r3, r4, r5]) + FzF zq [10, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_40 :
    ∀ r2, r2 < 64 → allowed (code3 10 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 40, r2, r3, r4, r5]) - hH (keyL [10, 40, r2, r3, r4, r5]) +
      hV (keyT [10, 40, r2, r3, r4, r5]) - hV (keyB [10, 40, r2, r3, r4, r5]) + FzF zq [10, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_40 = true := by decide +kernel
  simp only [chkB10_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 41, r2, r3, r4, r5]) - hH (keyL [10, 41, r2, r3, r4, r5]) +
      hV (keyT [10, 41, r2, r3, r4, r5]) - hV (keyB [10, 41, r2, r3, r4, r5]) + FzF zq [10, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_41 :
    ∀ r2, r2 < 64 → allowed (code3 10 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 41, r2, r3, r4, r5]) - hH (keyL [10, 41, r2, r3, r4, r5]) +
      hV (keyT [10, 41, r2, r3, r4, r5]) - hV (keyB [10, 41, r2, r3, r4, r5]) + FzF zq [10, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_41 = true := by decide +kernel
  simp only [chkB10_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 42, r2, r3, r4, r5]) - hH (keyL [10, 42, r2, r3, r4, r5]) +
      hV (keyT [10, 42, r2, r3, r4, r5]) - hV (keyB [10, 42, r2, r3, r4, r5]) + FzF zq [10, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_42 :
    ∀ r2, r2 < 64 → allowed (code3 10 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 42, r2, r3, r4, r5]) - hH (keyL [10, 42, r2, r3, r4, r5]) +
      hV (keyT [10, 42, r2, r3, r4, r5]) - hV (keyB [10, 42, r2, r3, r4, r5]) + FzF zq [10, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_42 = true := by decide +kernel
  simp only [chkB10_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 43, r2, r3, r4, r5]) - hH (keyL [10, 43, r2, r3, r4, r5]) +
      hV (keyT [10, 43, r2, r3, r4, r5]) - hV (keyB [10, 43, r2, r3, r4, r5]) + FzF zq [10, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_43 :
    ∀ r2, r2 < 64 → allowed (code3 10 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 43, r2, r3, r4, r5]) - hH (keyL [10, 43, r2, r3, r4, r5]) +
      hV (keyT [10, 43, r2, r3, r4, r5]) - hV (keyB [10, 43, r2, r3, r4, r5]) + FzF zq [10, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_43 = true := by decide +kernel
  simp only [chkB10_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 44, r2, r3, r4, r5]) - hH (keyL [10, 44, r2, r3, r4, r5]) +
      hV (keyT [10, 44, r2, r3, r4, r5]) - hV (keyB [10, 44, r2, r3, r4, r5]) + FzF zq [10, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_44 :
    ∀ r2, r2 < 64 → allowed (code3 10 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 44, r2, r3, r4, r5]) - hH (keyL [10, 44, r2, r3, r4, r5]) +
      hV (keyT [10, 44, r2, r3, r4, r5]) - hV (keyB [10, 44, r2, r3, r4, r5]) + FzF zq [10, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_44 = true := by decide +kernel
  simp only [chkB10_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 45, r2, r3, r4, r5]) - hH (keyL [10, 45, r2, r3, r4, r5]) +
      hV (keyT [10, 45, r2, r3, r4, r5]) - hV (keyB [10, 45, r2, r3, r4, r5]) + FzF zq [10, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_45 :
    ∀ r2, r2 < 64 → allowed (code3 10 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 45, r2, r3, r4, r5]) - hH (keyL [10, 45, r2, r3, r4, r5]) +
      hV (keyT [10, 45, r2, r3, r4, r5]) - hV (keyB [10, 45, r2, r3, r4, r5]) + FzF zq [10, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_45 = true := by decide +kernel
  simp only [chkB10_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 46, r2, r3, r4, r5]) - hH (keyL [10, 46, r2, r3, r4, r5]) +
      hV (keyT [10, 46, r2, r3, r4, r5]) - hV (keyB [10, 46, r2, r3, r4, r5]) + FzF zq [10, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_46 :
    ∀ r2, r2 < 64 → allowed (code3 10 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 46, r2, r3, r4, r5]) - hH (keyL [10, 46, r2, r3, r4, r5]) +
      hV (keyT [10, 46, r2, r3, r4, r5]) - hV (keyB [10, 46, r2, r3, r4, r5]) + FzF zq [10, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_46 = true := by decide +kernel
  simp only [chkB10_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 47, r2, r3, r4, r5]) - hH (keyL [10, 47, r2, r3, r4, r5]) +
      hV (keyT [10, 47, r2, r3, r4, r5]) - hV (keyB [10, 47, r2, r3, r4, r5]) + FzF zq [10, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_47 :
    ∀ r2, r2 < 64 → allowed (code3 10 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 47, r2, r3, r4, r5]) - hH (keyL [10, 47, r2, r3, r4, r5]) +
      hV (keyT [10, 47, r2, r3, r4, r5]) - hV (keyB [10, 47, r2, r3, r4, r5]) + FzF zq [10, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_47 = true := by decide +kernel
  simp only [chkB10_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 48, r2, r3, r4, r5]) - hH (keyL [10, 48, r2, r3, r4, r5]) +
      hV (keyT [10, 48, r2, r3, r4, r5]) - hV (keyB [10, 48, r2, r3, r4, r5]) + FzF zq [10, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_48 :
    ∀ r2, r2 < 64 → allowed (code3 10 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 48, r2, r3, r4, r5]) - hH (keyL [10, 48, r2, r3, r4, r5]) +
      hV (keyT [10, 48, r2, r3, r4, r5]) - hV (keyB [10, 48, r2, r3, r4, r5]) + FzF zq [10, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_48 = true := by decide +kernel
  simp only [chkB10_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 49, r2, r3, r4, r5]) - hH (keyL [10, 49, r2, r3, r4, r5]) +
      hV (keyT [10, 49, r2, r3, r4, r5]) - hV (keyB [10, 49, r2, r3, r4, r5]) + FzF zq [10, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_49 :
    ∀ r2, r2 < 64 → allowed (code3 10 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 49, r2, r3, r4, r5]) - hH (keyL [10, 49, r2, r3, r4, r5]) +
      hV (keyT [10, 49, r2, r3, r4, r5]) - hV (keyB [10, 49, r2, r3, r4, r5]) + FzF zq [10, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_49 = true := by decide +kernel
  simp only [chkB10_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 50, r2, r3, r4, r5]) - hH (keyL [10, 50, r2, r3, r4, r5]) +
      hV (keyT [10, 50, r2, r3, r4, r5]) - hV (keyB [10, 50, r2, r3, r4, r5]) + FzF zq [10, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_50 :
    ∀ r2, r2 < 64 → allowed (code3 10 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 50, r2, r3, r4, r5]) - hH (keyL [10, 50, r2, r3, r4, r5]) +
      hV (keyT [10, 50, r2, r3, r4, r5]) - hV (keyB [10, 50, r2, r3, r4, r5]) + FzF zq [10, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_50 = true := by decide +kernel
  simp only [chkB10_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 51, r2, r3, r4, r5]) - hH (keyL [10, 51, r2, r3, r4, r5]) +
      hV (keyT [10, 51, r2, r3, r4, r5]) - hV (keyB [10, 51, r2, r3, r4, r5]) + FzF zq [10, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_51 :
    ∀ r2, r2 < 64 → allowed (code3 10 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 51, r2, r3, r4, r5]) - hH (keyL [10, 51, r2, r3, r4, r5]) +
      hV (keyT [10, 51, r2, r3, r4, r5]) - hV (keyB [10, 51, r2, r3, r4, r5]) + FzF zq [10, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_51 = true := by decide +kernel
  simp only [chkB10_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 52, r2, r3, r4, r5]) - hH (keyL [10, 52, r2, r3, r4, r5]) +
      hV (keyT [10, 52, r2, r3, r4, r5]) - hV (keyB [10, 52, r2, r3, r4, r5]) + FzF zq [10, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_52 :
    ∀ r2, r2 < 64 → allowed (code3 10 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 52, r2, r3, r4, r5]) - hH (keyL [10, 52, r2, r3, r4, r5]) +
      hV (keyT [10, 52, r2, r3, r4, r5]) - hV (keyB [10, 52, r2, r3, r4, r5]) + FzF zq [10, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_52 = true := by decide +kernel
  simp only [chkB10_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 53, r2, r3, r4, r5]) - hH (keyL [10, 53, r2, r3, r4, r5]) +
      hV (keyT [10, 53, r2, r3, r4, r5]) - hV (keyB [10, 53, r2, r3, r4, r5]) + FzF zq [10, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_53 :
    ∀ r2, r2 < 64 → allowed (code3 10 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 53, r2, r3, r4, r5]) - hH (keyL [10, 53, r2, r3, r4, r5]) +
      hV (keyT [10, 53, r2, r3, r4, r5]) - hV (keyB [10, 53, r2, r3, r4, r5]) + FzF zq [10, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_53 = true := by decide +kernel
  simp only [chkB10_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 54, r2, r3, r4, r5]) - hH (keyL [10, 54, r2, r3, r4, r5]) +
      hV (keyT [10, 54, r2, r3, r4, r5]) - hV (keyB [10, 54, r2, r3, r4, r5]) + FzF zq [10, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_54 :
    ∀ r2, r2 < 64 → allowed (code3 10 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 54, r2, r3, r4, r5]) - hH (keyL [10, 54, r2, r3, r4, r5]) +
      hV (keyT [10, 54, r2, r3, r4, r5]) - hV (keyB [10, 54, r2, r3, r4, r5]) + FzF zq [10, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_54 = true := by decide +kernel
  simp only [chkB10_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 55, r2, r3, r4, r5]) - hH (keyL [10, 55, r2, r3, r4, r5]) +
      hV (keyT [10, 55, r2, r3, r4, r5]) - hV (keyB [10, 55, r2, r3, r4, r5]) + FzF zq [10, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_55 :
    ∀ r2, r2 < 64 → allowed (code3 10 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 55, r2, r3, r4, r5]) - hH (keyL [10, 55, r2, r3, r4, r5]) +
      hV (keyT [10, 55, r2, r3, r4, r5]) - hV (keyB [10, 55, r2, r3, r4, r5]) + FzF zq [10, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_55 = true := by decide +kernel
  simp only [chkB10_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 56, r2, r3, r4, r5]) - hH (keyL [10, 56, r2, r3, r4, r5]) +
      hV (keyT [10, 56, r2, r3, r4, r5]) - hV (keyB [10, 56, r2, r3, r4, r5]) + FzF zq [10, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_56 :
    ∀ r2, r2 < 64 → allowed (code3 10 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 56, r2, r3, r4, r5]) - hH (keyL [10, 56, r2, r3, r4, r5]) +
      hV (keyT [10, 56, r2, r3, r4, r5]) - hV (keyB [10, 56, r2, r3, r4, r5]) + FzF zq [10, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_56 = true := by decide +kernel
  simp only [chkB10_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 57, r2, r3, r4, r5]) - hH (keyL [10, 57, r2, r3, r4, r5]) +
      hV (keyT [10, 57, r2, r3, r4, r5]) - hV (keyB [10, 57, r2, r3, r4, r5]) + FzF zq [10, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_57 :
    ∀ r2, r2 < 64 → allowed (code3 10 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 57, r2, r3, r4, r5]) - hH (keyL [10, 57, r2, r3, r4, r5]) +
      hV (keyT [10, 57, r2, r3, r4, r5]) - hV (keyB [10, 57, r2, r3, r4, r5]) + FzF zq [10, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_57 = true := by decide +kernel
  simp only [chkB10_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 58, r2, r3, r4, r5]) - hH (keyL [10, 58, r2, r3, r4, r5]) +
      hV (keyT [10, 58, r2, r3, r4, r5]) - hV (keyB [10, 58, r2, r3, r4, r5]) + FzF zq [10, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_58 :
    ∀ r2, r2 < 64 → allowed (code3 10 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 58, r2, r3, r4, r5]) - hH (keyL [10, 58, r2, r3, r4, r5]) +
      hV (keyT [10, 58, r2, r3, r4, r5]) - hV (keyB [10, 58, r2, r3, r4, r5]) + FzF zq [10, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_58 = true := by decide +kernel
  simp only [chkB10_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 59, r2, r3, r4, r5]) - hH (keyL [10, 59, r2, r3, r4, r5]) +
      hV (keyT [10, 59, r2, r3, r4, r5]) - hV (keyB [10, 59, r2, r3, r4, r5]) + FzF zq [10, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_59 :
    ∀ r2, r2 < 64 → allowed (code3 10 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 59, r2, r3, r4, r5]) - hH (keyL [10, 59, r2, r3, r4, r5]) +
      hV (keyT [10, 59, r2, r3, r4, r5]) - hV (keyB [10, 59, r2, r3, r4, r5]) + FzF zq [10, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_59 = true := by decide +kernel
  simp only [chkB10_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 60, r2, r3, r4, r5]) - hH (keyL [10, 60, r2, r3, r4, r5]) +
      hV (keyT [10, 60, r2, r3, r4, r5]) - hV (keyB [10, 60, r2, r3, r4, r5]) + FzF zq [10, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_60 :
    ∀ r2, r2 < 64 → allowed (code3 10 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 60, r2, r3, r4, r5]) - hH (keyL [10, 60, r2, r3, r4, r5]) +
      hV (keyT [10, 60, r2, r3, r4, r5]) - hV (keyB [10, 60, r2, r3, r4, r5]) + FzF zq [10, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_60 = true := by decide +kernel
  simp only [chkB10_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 61, r2, r3, r4, r5]) - hH (keyL [10, 61, r2, r3, r4, r5]) +
      hV (keyT [10, 61, r2, r3, r4, r5]) - hV (keyB [10, 61, r2, r3, r4, r5]) + FzF zq [10, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_61 :
    ∀ r2, r2 < 64 → allowed (code3 10 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 61, r2, r3, r4, r5]) - hH (keyL [10, 61, r2, r3, r4, r5]) +
      hV (keyT [10, 61, r2, r3, r4, r5]) - hV (keyB [10, 61, r2, r3, r4, r5]) + FzF zq [10, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_61 = true := by decide +kernel
  simp only [chkB10_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 62, r2, r3, r4, r5]) - hH (keyL [10, 62, r2, r3, r4, r5]) +
      hV (keyT [10, 62, r2, r3, r4, r5]) - hV (keyB [10, 62, r2, r3, r4, r5]) + FzF zq [10, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_62 :
    ∀ r2, r2 < 64 → allowed (code3 10 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 62, r2, r3, r4, r5]) - hH (keyL [10, 62, r2, r3, r4, r5]) +
      hV (keyT [10, 62, r2, r3, r4, r5]) - hV (keyB [10, 62, r2, r3, r4, r5]) + FzF zq [10, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_62 = true := by decide +kernel
  simp only [chkB10_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB10_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 10 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [10, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 63, r2, r3, r4, r5]) - hH (keyL [10, 63, r2, r3, r4, r5]) +
      hV (keyT [10, 63, r2, r3, r4, r5]) - hV (keyB [10, 63, r2, r3, r4, r5]) + FzF zq [10, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk10_63 :
    ∀ r2, r2 < 64 → allowed (code3 10 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, 63, r2, r3, r4, r5]) - hH (keyL [10, 63, r2, r3, r4, r5]) +
      hV (keyT [10, 63, r2, r3, r4, r5]) - hV (keyB [10, 63, r2, r3, r4, r5]) + FzF zq [10, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB10_63 = true := by decide +kernel
  simp only [chkB10_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 10 satisfies the certificate inequality. -/
theorem chk10 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 10 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [10, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [10, r1, r2, r3, r4, r5]) - hH (keyL [10, r1, r2, r3, r4, r5]) +
      hV (keyT [10, r1, r2, r3, r4, r5]) - hV (keyB [10, r1, r2, r3, r4, r5]) + FzF zq [10, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk10_0
  · exact chk10_1
  · exact chk10_2
  · exact chk10_3
  · exact chk10_4
  · exact chk10_5
  · exact chk10_6
  · exact chk10_7
  · exact chk10_8
  · exact chk10_9
  · exact chk10_10
  · exact chk10_11
  · exact chk10_12
  · exact chk10_13
  · exact chk10_14
  · exact chk10_15
  · exact chk10_16
  · exact chk10_17
  · exact chk10_18
  · exact chk10_19
  · exact chk10_20
  · exact chk10_21
  · exact chk10_22
  · exact chk10_23
  · exact chk10_24
  · exact chk10_25
  · exact chk10_26
  · exact chk10_27
  · exact chk10_28
  · exact chk10_29
  · exact chk10_30
  · exact chk10_31
  · exact chk10_32
  · exact chk10_33
  · exact chk10_34
  · exact chk10_35
  · exact chk10_36
  · exact chk10_37
  · exact chk10_38
  · exact chk10_39
  · exact chk10_40
  · exact chk10_41
  · exact chk10_42
  · exact chk10_43
  · exact chk10_44
  · exact chk10_45
  · exact chk10_46
  · exact chk10_47
  · exact chk10_48
  · exact chk10_49
  · exact chk10_50
  · exact chk10_51
  · exact chk10_52
  · exact chk10_53
  · exact chk10_54
  · exact chk10_55
  · exact chk10_56
  · exact chk10_57
  · exact chk10_58
  · exact chk10_59
  · exact chk10_60
  · exact chk10_61
  · exact chk10_62
  · exact chk10_63

end ThinCoupled.Proto6
