import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB40_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 0, r2, r3, r4, r5]) - hH (keyL [40, 0, r2, r3, r4, r5]) +
      hV (keyT [40, 0, r2, r3, r4, r5]) - hV (keyB [40, 0, r2, r3, r4, r5]) + FzF zq [40, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_0 :
    ∀ r2, r2 < 64 → allowed (code3 40 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 0, r2, r3, r4, r5]) - hH (keyL [40, 0, r2, r3, r4, r5]) +
      hV (keyT [40, 0, r2, r3, r4, r5]) - hV (keyB [40, 0, r2, r3, r4, r5]) + FzF zq [40, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_0 = true := by decide +kernel
  simp only [chkB40_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 1, r2, r3, r4, r5]) - hH (keyL [40, 1, r2, r3, r4, r5]) +
      hV (keyT [40, 1, r2, r3, r4, r5]) - hV (keyB [40, 1, r2, r3, r4, r5]) + FzF zq [40, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_1 :
    ∀ r2, r2 < 64 → allowed (code3 40 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 1, r2, r3, r4, r5]) - hH (keyL [40, 1, r2, r3, r4, r5]) +
      hV (keyT [40, 1, r2, r3, r4, r5]) - hV (keyB [40, 1, r2, r3, r4, r5]) + FzF zq [40, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_1 = true := by decide +kernel
  simp only [chkB40_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 2, r2, r3, r4, r5]) - hH (keyL [40, 2, r2, r3, r4, r5]) +
      hV (keyT [40, 2, r2, r3, r4, r5]) - hV (keyB [40, 2, r2, r3, r4, r5]) + FzF zq [40, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_2 :
    ∀ r2, r2 < 64 → allowed (code3 40 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 2, r2, r3, r4, r5]) - hH (keyL [40, 2, r2, r3, r4, r5]) +
      hV (keyT [40, 2, r2, r3, r4, r5]) - hV (keyB [40, 2, r2, r3, r4, r5]) + FzF zq [40, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_2 = true := by decide +kernel
  simp only [chkB40_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 3, r2, r3, r4, r5]) - hH (keyL [40, 3, r2, r3, r4, r5]) +
      hV (keyT [40, 3, r2, r3, r4, r5]) - hV (keyB [40, 3, r2, r3, r4, r5]) + FzF zq [40, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_3 :
    ∀ r2, r2 < 64 → allowed (code3 40 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 3, r2, r3, r4, r5]) - hH (keyL [40, 3, r2, r3, r4, r5]) +
      hV (keyT [40, 3, r2, r3, r4, r5]) - hV (keyB [40, 3, r2, r3, r4, r5]) + FzF zq [40, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_3 = true := by decide +kernel
  simp only [chkB40_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 4, r2, r3, r4, r5]) - hH (keyL [40, 4, r2, r3, r4, r5]) +
      hV (keyT [40, 4, r2, r3, r4, r5]) - hV (keyB [40, 4, r2, r3, r4, r5]) + FzF zq [40, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_4 :
    ∀ r2, r2 < 64 → allowed (code3 40 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 4, r2, r3, r4, r5]) - hH (keyL [40, 4, r2, r3, r4, r5]) +
      hV (keyT [40, 4, r2, r3, r4, r5]) - hV (keyB [40, 4, r2, r3, r4, r5]) + FzF zq [40, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_4 = true := by decide +kernel
  simp only [chkB40_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 5, r2, r3, r4, r5]) - hH (keyL [40, 5, r2, r3, r4, r5]) +
      hV (keyT [40, 5, r2, r3, r4, r5]) - hV (keyB [40, 5, r2, r3, r4, r5]) + FzF zq [40, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_5 :
    ∀ r2, r2 < 64 → allowed (code3 40 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 5, r2, r3, r4, r5]) - hH (keyL [40, 5, r2, r3, r4, r5]) +
      hV (keyT [40, 5, r2, r3, r4, r5]) - hV (keyB [40, 5, r2, r3, r4, r5]) + FzF zq [40, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_5 = true := by decide +kernel
  simp only [chkB40_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 6, r2, r3, r4, r5]) - hH (keyL [40, 6, r2, r3, r4, r5]) +
      hV (keyT [40, 6, r2, r3, r4, r5]) - hV (keyB [40, 6, r2, r3, r4, r5]) + FzF zq [40, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_6 :
    ∀ r2, r2 < 64 → allowed (code3 40 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 6, r2, r3, r4, r5]) - hH (keyL [40, 6, r2, r3, r4, r5]) +
      hV (keyT [40, 6, r2, r3, r4, r5]) - hV (keyB [40, 6, r2, r3, r4, r5]) + FzF zq [40, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_6 = true := by decide +kernel
  simp only [chkB40_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 7, r2, r3, r4, r5]) - hH (keyL [40, 7, r2, r3, r4, r5]) +
      hV (keyT [40, 7, r2, r3, r4, r5]) - hV (keyB [40, 7, r2, r3, r4, r5]) + FzF zq [40, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_7 :
    ∀ r2, r2 < 64 → allowed (code3 40 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 7, r2, r3, r4, r5]) - hH (keyL [40, 7, r2, r3, r4, r5]) +
      hV (keyT [40, 7, r2, r3, r4, r5]) - hV (keyB [40, 7, r2, r3, r4, r5]) + FzF zq [40, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_7 = true := by decide +kernel
  simp only [chkB40_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 8, r2, r3, r4, r5]) - hH (keyL [40, 8, r2, r3, r4, r5]) +
      hV (keyT [40, 8, r2, r3, r4, r5]) - hV (keyB [40, 8, r2, r3, r4, r5]) + FzF zq [40, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_8 :
    ∀ r2, r2 < 64 → allowed (code3 40 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 8, r2, r3, r4, r5]) - hH (keyL [40, 8, r2, r3, r4, r5]) +
      hV (keyT [40, 8, r2, r3, r4, r5]) - hV (keyB [40, 8, r2, r3, r4, r5]) + FzF zq [40, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_8 = true := by decide +kernel
  simp only [chkB40_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 9, r2, r3, r4, r5]) - hH (keyL [40, 9, r2, r3, r4, r5]) +
      hV (keyT [40, 9, r2, r3, r4, r5]) - hV (keyB [40, 9, r2, r3, r4, r5]) + FzF zq [40, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_9 :
    ∀ r2, r2 < 64 → allowed (code3 40 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 9, r2, r3, r4, r5]) - hH (keyL [40, 9, r2, r3, r4, r5]) +
      hV (keyT [40, 9, r2, r3, r4, r5]) - hV (keyB [40, 9, r2, r3, r4, r5]) + FzF zq [40, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_9 = true := by decide +kernel
  simp only [chkB40_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 10, r2, r3, r4, r5]) - hH (keyL [40, 10, r2, r3, r4, r5]) +
      hV (keyT [40, 10, r2, r3, r4, r5]) - hV (keyB [40, 10, r2, r3, r4, r5]) + FzF zq [40, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_10 :
    ∀ r2, r2 < 64 → allowed (code3 40 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 10, r2, r3, r4, r5]) - hH (keyL [40, 10, r2, r3, r4, r5]) +
      hV (keyT [40, 10, r2, r3, r4, r5]) - hV (keyB [40, 10, r2, r3, r4, r5]) + FzF zq [40, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_10 = true := by decide +kernel
  simp only [chkB40_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 11, r2, r3, r4, r5]) - hH (keyL [40, 11, r2, r3, r4, r5]) +
      hV (keyT [40, 11, r2, r3, r4, r5]) - hV (keyB [40, 11, r2, r3, r4, r5]) + FzF zq [40, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_11 :
    ∀ r2, r2 < 64 → allowed (code3 40 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 11, r2, r3, r4, r5]) - hH (keyL [40, 11, r2, r3, r4, r5]) +
      hV (keyT [40, 11, r2, r3, r4, r5]) - hV (keyB [40, 11, r2, r3, r4, r5]) + FzF zq [40, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_11 = true := by decide +kernel
  simp only [chkB40_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 12, r2, r3, r4, r5]) - hH (keyL [40, 12, r2, r3, r4, r5]) +
      hV (keyT [40, 12, r2, r3, r4, r5]) - hV (keyB [40, 12, r2, r3, r4, r5]) + FzF zq [40, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_12 :
    ∀ r2, r2 < 64 → allowed (code3 40 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 12, r2, r3, r4, r5]) - hH (keyL [40, 12, r2, r3, r4, r5]) +
      hV (keyT [40, 12, r2, r3, r4, r5]) - hV (keyB [40, 12, r2, r3, r4, r5]) + FzF zq [40, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_12 = true := by decide +kernel
  simp only [chkB40_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 13, r2, r3, r4, r5]) - hH (keyL [40, 13, r2, r3, r4, r5]) +
      hV (keyT [40, 13, r2, r3, r4, r5]) - hV (keyB [40, 13, r2, r3, r4, r5]) + FzF zq [40, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_13 :
    ∀ r2, r2 < 64 → allowed (code3 40 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 13, r2, r3, r4, r5]) - hH (keyL [40, 13, r2, r3, r4, r5]) +
      hV (keyT [40, 13, r2, r3, r4, r5]) - hV (keyB [40, 13, r2, r3, r4, r5]) + FzF zq [40, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_13 = true := by decide +kernel
  simp only [chkB40_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 14, r2, r3, r4, r5]) - hH (keyL [40, 14, r2, r3, r4, r5]) +
      hV (keyT [40, 14, r2, r3, r4, r5]) - hV (keyB [40, 14, r2, r3, r4, r5]) + FzF zq [40, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_14 :
    ∀ r2, r2 < 64 → allowed (code3 40 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 14, r2, r3, r4, r5]) - hH (keyL [40, 14, r2, r3, r4, r5]) +
      hV (keyT [40, 14, r2, r3, r4, r5]) - hV (keyB [40, 14, r2, r3, r4, r5]) + FzF zq [40, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_14 = true := by decide +kernel
  simp only [chkB40_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 15, r2, r3, r4, r5]) - hH (keyL [40, 15, r2, r3, r4, r5]) +
      hV (keyT [40, 15, r2, r3, r4, r5]) - hV (keyB [40, 15, r2, r3, r4, r5]) + FzF zq [40, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_15 :
    ∀ r2, r2 < 64 → allowed (code3 40 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 15, r2, r3, r4, r5]) - hH (keyL [40, 15, r2, r3, r4, r5]) +
      hV (keyT [40, 15, r2, r3, r4, r5]) - hV (keyB [40, 15, r2, r3, r4, r5]) + FzF zq [40, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_15 = true := by decide +kernel
  simp only [chkB40_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 16, r2, r3, r4, r5]) - hH (keyL [40, 16, r2, r3, r4, r5]) +
      hV (keyT [40, 16, r2, r3, r4, r5]) - hV (keyB [40, 16, r2, r3, r4, r5]) + FzF zq [40, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_16 :
    ∀ r2, r2 < 64 → allowed (code3 40 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 16, r2, r3, r4, r5]) - hH (keyL [40, 16, r2, r3, r4, r5]) +
      hV (keyT [40, 16, r2, r3, r4, r5]) - hV (keyB [40, 16, r2, r3, r4, r5]) + FzF zq [40, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_16 = true := by decide +kernel
  simp only [chkB40_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 17, r2, r3, r4, r5]) - hH (keyL [40, 17, r2, r3, r4, r5]) +
      hV (keyT [40, 17, r2, r3, r4, r5]) - hV (keyB [40, 17, r2, r3, r4, r5]) + FzF zq [40, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_17 :
    ∀ r2, r2 < 64 → allowed (code3 40 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 17, r2, r3, r4, r5]) - hH (keyL [40, 17, r2, r3, r4, r5]) +
      hV (keyT [40, 17, r2, r3, r4, r5]) - hV (keyB [40, 17, r2, r3, r4, r5]) + FzF zq [40, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_17 = true := by decide +kernel
  simp only [chkB40_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 18, r2, r3, r4, r5]) - hH (keyL [40, 18, r2, r3, r4, r5]) +
      hV (keyT [40, 18, r2, r3, r4, r5]) - hV (keyB [40, 18, r2, r3, r4, r5]) + FzF zq [40, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_18 :
    ∀ r2, r2 < 64 → allowed (code3 40 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 18, r2, r3, r4, r5]) - hH (keyL [40, 18, r2, r3, r4, r5]) +
      hV (keyT [40, 18, r2, r3, r4, r5]) - hV (keyB [40, 18, r2, r3, r4, r5]) + FzF zq [40, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_18 = true := by decide +kernel
  simp only [chkB40_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 19, r2, r3, r4, r5]) - hH (keyL [40, 19, r2, r3, r4, r5]) +
      hV (keyT [40, 19, r2, r3, r4, r5]) - hV (keyB [40, 19, r2, r3, r4, r5]) + FzF zq [40, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_19 :
    ∀ r2, r2 < 64 → allowed (code3 40 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 19, r2, r3, r4, r5]) - hH (keyL [40, 19, r2, r3, r4, r5]) +
      hV (keyT [40, 19, r2, r3, r4, r5]) - hV (keyB [40, 19, r2, r3, r4, r5]) + FzF zq [40, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_19 = true := by decide +kernel
  simp only [chkB40_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 20, r2, r3, r4, r5]) - hH (keyL [40, 20, r2, r3, r4, r5]) +
      hV (keyT [40, 20, r2, r3, r4, r5]) - hV (keyB [40, 20, r2, r3, r4, r5]) + FzF zq [40, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_20 :
    ∀ r2, r2 < 64 → allowed (code3 40 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 20, r2, r3, r4, r5]) - hH (keyL [40, 20, r2, r3, r4, r5]) +
      hV (keyT [40, 20, r2, r3, r4, r5]) - hV (keyB [40, 20, r2, r3, r4, r5]) + FzF zq [40, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_20 = true := by decide +kernel
  simp only [chkB40_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 21, r2, r3, r4, r5]) - hH (keyL [40, 21, r2, r3, r4, r5]) +
      hV (keyT [40, 21, r2, r3, r4, r5]) - hV (keyB [40, 21, r2, r3, r4, r5]) + FzF zq [40, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_21 :
    ∀ r2, r2 < 64 → allowed (code3 40 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 21, r2, r3, r4, r5]) - hH (keyL [40, 21, r2, r3, r4, r5]) +
      hV (keyT [40, 21, r2, r3, r4, r5]) - hV (keyB [40, 21, r2, r3, r4, r5]) + FzF zq [40, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_21 = true := by decide +kernel
  simp only [chkB40_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 22, r2, r3, r4, r5]) - hH (keyL [40, 22, r2, r3, r4, r5]) +
      hV (keyT [40, 22, r2, r3, r4, r5]) - hV (keyB [40, 22, r2, r3, r4, r5]) + FzF zq [40, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_22 :
    ∀ r2, r2 < 64 → allowed (code3 40 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 22, r2, r3, r4, r5]) - hH (keyL [40, 22, r2, r3, r4, r5]) +
      hV (keyT [40, 22, r2, r3, r4, r5]) - hV (keyB [40, 22, r2, r3, r4, r5]) + FzF zq [40, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_22 = true := by decide +kernel
  simp only [chkB40_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 23, r2, r3, r4, r5]) - hH (keyL [40, 23, r2, r3, r4, r5]) +
      hV (keyT [40, 23, r2, r3, r4, r5]) - hV (keyB [40, 23, r2, r3, r4, r5]) + FzF zq [40, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_23 :
    ∀ r2, r2 < 64 → allowed (code3 40 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 23, r2, r3, r4, r5]) - hH (keyL [40, 23, r2, r3, r4, r5]) +
      hV (keyT [40, 23, r2, r3, r4, r5]) - hV (keyB [40, 23, r2, r3, r4, r5]) + FzF zq [40, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_23 = true := by decide +kernel
  simp only [chkB40_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 24, r2, r3, r4, r5]) - hH (keyL [40, 24, r2, r3, r4, r5]) +
      hV (keyT [40, 24, r2, r3, r4, r5]) - hV (keyB [40, 24, r2, r3, r4, r5]) + FzF zq [40, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_24 :
    ∀ r2, r2 < 64 → allowed (code3 40 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 24, r2, r3, r4, r5]) - hH (keyL [40, 24, r2, r3, r4, r5]) +
      hV (keyT [40, 24, r2, r3, r4, r5]) - hV (keyB [40, 24, r2, r3, r4, r5]) + FzF zq [40, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_24 = true := by decide +kernel
  simp only [chkB40_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 25, r2, r3, r4, r5]) - hH (keyL [40, 25, r2, r3, r4, r5]) +
      hV (keyT [40, 25, r2, r3, r4, r5]) - hV (keyB [40, 25, r2, r3, r4, r5]) + FzF zq [40, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_25 :
    ∀ r2, r2 < 64 → allowed (code3 40 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 25, r2, r3, r4, r5]) - hH (keyL [40, 25, r2, r3, r4, r5]) +
      hV (keyT [40, 25, r2, r3, r4, r5]) - hV (keyB [40, 25, r2, r3, r4, r5]) + FzF zq [40, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_25 = true := by decide +kernel
  simp only [chkB40_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 26, r2, r3, r4, r5]) - hH (keyL [40, 26, r2, r3, r4, r5]) +
      hV (keyT [40, 26, r2, r3, r4, r5]) - hV (keyB [40, 26, r2, r3, r4, r5]) + FzF zq [40, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_26 :
    ∀ r2, r2 < 64 → allowed (code3 40 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 26, r2, r3, r4, r5]) - hH (keyL [40, 26, r2, r3, r4, r5]) +
      hV (keyT [40, 26, r2, r3, r4, r5]) - hV (keyB [40, 26, r2, r3, r4, r5]) + FzF zq [40, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_26 = true := by decide +kernel
  simp only [chkB40_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 27, r2, r3, r4, r5]) - hH (keyL [40, 27, r2, r3, r4, r5]) +
      hV (keyT [40, 27, r2, r3, r4, r5]) - hV (keyB [40, 27, r2, r3, r4, r5]) + FzF zq [40, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_27 :
    ∀ r2, r2 < 64 → allowed (code3 40 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 27, r2, r3, r4, r5]) - hH (keyL [40, 27, r2, r3, r4, r5]) +
      hV (keyT [40, 27, r2, r3, r4, r5]) - hV (keyB [40, 27, r2, r3, r4, r5]) + FzF zq [40, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_27 = true := by decide +kernel
  simp only [chkB40_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 28, r2, r3, r4, r5]) - hH (keyL [40, 28, r2, r3, r4, r5]) +
      hV (keyT [40, 28, r2, r3, r4, r5]) - hV (keyB [40, 28, r2, r3, r4, r5]) + FzF zq [40, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_28 :
    ∀ r2, r2 < 64 → allowed (code3 40 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 28, r2, r3, r4, r5]) - hH (keyL [40, 28, r2, r3, r4, r5]) +
      hV (keyT [40, 28, r2, r3, r4, r5]) - hV (keyB [40, 28, r2, r3, r4, r5]) + FzF zq [40, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_28 = true := by decide +kernel
  simp only [chkB40_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 29, r2, r3, r4, r5]) - hH (keyL [40, 29, r2, r3, r4, r5]) +
      hV (keyT [40, 29, r2, r3, r4, r5]) - hV (keyB [40, 29, r2, r3, r4, r5]) + FzF zq [40, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_29 :
    ∀ r2, r2 < 64 → allowed (code3 40 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 29, r2, r3, r4, r5]) - hH (keyL [40, 29, r2, r3, r4, r5]) +
      hV (keyT [40, 29, r2, r3, r4, r5]) - hV (keyB [40, 29, r2, r3, r4, r5]) + FzF zq [40, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_29 = true := by decide +kernel
  simp only [chkB40_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 30, r2, r3, r4, r5]) - hH (keyL [40, 30, r2, r3, r4, r5]) +
      hV (keyT [40, 30, r2, r3, r4, r5]) - hV (keyB [40, 30, r2, r3, r4, r5]) + FzF zq [40, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_30 :
    ∀ r2, r2 < 64 → allowed (code3 40 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 30, r2, r3, r4, r5]) - hH (keyL [40, 30, r2, r3, r4, r5]) +
      hV (keyT [40, 30, r2, r3, r4, r5]) - hV (keyB [40, 30, r2, r3, r4, r5]) + FzF zq [40, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_30 = true := by decide +kernel
  simp only [chkB40_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 31, r2, r3, r4, r5]) - hH (keyL [40, 31, r2, r3, r4, r5]) +
      hV (keyT [40, 31, r2, r3, r4, r5]) - hV (keyB [40, 31, r2, r3, r4, r5]) + FzF zq [40, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_31 :
    ∀ r2, r2 < 64 → allowed (code3 40 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 31, r2, r3, r4, r5]) - hH (keyL [40, 31, r2, r3, r4, r5]) +
      hV (keyT [40, 31, r2, r3, r4, r5]) - hV (keyB [40, 31, r2, r3, r4, r5]) + FzF zq [40, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_31 = true := by decide +kernel
  simp only [chkB40_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 32, r2, r3, r4, r5]) - hH (keyL [40, 32, r2, r3, r4, r5]) +
      hV (keyT [40, 32, r2, r3, r4, r5]) - hV (keyB [40, 32, r2, r3, r4, r5]) + FzF zq [40, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_32 :
    ∀ r2, r2 < 64 → allowed (code3 40 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 32, r2, r3, r4, r5]) - hH (keyL [40, 32, r2, r3, r4, r5]) +
      hV (keyT [40, 32, r2, r3, r4, r5]) - hV (keyB [40, 32, r2, r3, r4, r5]) + FzF zq [40, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_32 = true := by decide +kernel
  simp only [chkB40_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 33, r2, r3, r4, r5]) - hH (keyL [40, 33, r2, r3, r4, r5]) +
      hV (keyT [40, 33, r2, r3, r4, r5]) - hV (keyB [40, 33, r2, r3, r4, r5]) + FzF zq [40, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_33 :
    ∀ r2, r2 < 64 → allowed (code3 40 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 33, r2, r3, r4, r5]) - hH (keyL [40, 33, r2, r3, r4, r5]) +
      hV (keyT [40, 33, r2, r3, r4, r5]) - hV (keyB [40, 33, r2, r3, r4, r5]) + FzF zq [40, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_33 = true := by decide +kernel
  simp only [chkB40_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 34, r2, r3, r4, r5]) - hH (keyL [40, 34, r2, r3, r4, r5]) +
      hV (keyT [40, 34, r2, r3, r4, r5]) - hV (keyB [40, 34, r2, r3, r4, r5]) + FzF zq [40, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_34 :
    ∀ r2, r2 < 64 → allowed (code3 40 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 34, r2, r3, r4, r5]) - hH (keyL [40, 34, r2, r3, r4, r5]) +
      hV (keyT [40, 34, r2, r3, r4, r5]) - hV (keyB [40, 34, r2, r3, r4, r5]) + FzF zq [40, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_34 = true := by decide +kernel
  simp only [chkB40_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 35, r2, r3, r4, r5]) - hH (keyL [40, 35, r2, r3, r4, r5]) +
      hV (keyT [40, 35, r2, r3, r4, r5]) - hV (keyB [40, 35, r2, r3, r4, r5]) + FzF zq [40, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_35 :
    ∀ r2, r2 < 64 → allowed (code3 40 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 35, r2, r3, r4, r5]) - hH (keyL [40, 35, r2, r3, r4, r5]) +
      hV (keyT [40, 35, r2, r3, r4, r5]) - hV (keyB [40, 35, r2, r3, r4, r5]) + FzF zq [40, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_35 = true := by decide +kernel
  simp only [chkB40_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 36, r2, r3, r4, r5]) - hH (keyL [40, 36, r2, r3, r4, r5]) +
      hV (keyT [40, 36, r2, r3, r4, r5]) - hV (keyB [40, 36, r2, r3, r4, r5]) + FzF zq [40, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_36 :
    ∀ r2, r2 < 64 → allowed (code3 40 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 36, r2, r3, r4, r5]) - hH (keyL [40, 36, r2, r3, r4, r5]) +
      hV (keyT [40, 36, r2, r3, r4, r5]) - hV (keyB [40, 36, r2, r3, r4, r5]) + FzF zq [40, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_36 = true := by decide +kernel
  simp only [chkB40_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 37, r2, r3, r4, r5]) - hH (keyL [40, 37, r2, r3, r4, r5]) +
      hV (keyT [40, 37, r2, r3, r4, r5]) - hV (keyB [40, 37, r2, r3, r4, r5]) + FzF zq [40, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_37 :
    ∀ r2, r2 < 64 → allowed (code3 40 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 37, r2, r3, r4, r5]) - hH (keyL [40, 37, r2, r3, r4, r5]) +
      hV (keyT [40, 37, r2, r3, r4, r5]) - hV (keyB [40, 37, r2, r3, r4, r5]) + FzF zq [40, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_37 = true := by decide +kernel
  simp only [chkB40_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 38, r2, r3, r4, r5]) - hH (keyL [40, 38, r2, r3, r4, r5]) +
      hV (keyT [40, 38, r2, r3, r4, r5]) - hV (keyB [40, 38, r2, r3, r4, r5]) + FzF zq [40, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_38 :
    ∀ r2, r2 < 64 → allowed (code3 40 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 38, r2, r3, r4, r5]) - hH (keyL [40, 38, r2, r3, r4, r5]) +
      hV (keyT [40, 38, r2, r3, r4, r5]) - hV (keyB [40, 38, r2, r3, r4, r5]) + FzF zq [40, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_38 = true := by decide +kernel
  simp only [chkB40_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 39, r2, r3, r4, r5]) - hH (keyL [40, 39, r2, r3, r4, r5]) +
      hV (keyT [40, 39, r2, r3, r4, r5]) - hV (keyB [40, 39, r2, r3, r4, r5]) + FzF zq [40, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_39 :
    ∀ r2, r2 < 64 → allowed (code3 40 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 39, r2, r3, r4, r5]) - hH (keyL [40, 39, r2, r3, r4, r5]) +
      hV (keyT [40, 39, r2, r3, r4, r5]) - hV (keyB [40, 39, r2, r3, r4, r5]) + FzF zq [40, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_39 = true := by decide +kernel
  simp only [chkB40_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 40, r2, r3, r4, r5]) - hH (keyL [40, 40, r2, r3, r4, r5]) +
      hV (keyT [40, 40, r2, r3, r4, r5]) - hV (keyB [40, 40, r2, r3, r4, r5]) + FzF zq [40, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_40 :
    ∀ r2, r2 < 64 → allowed (code3 40 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 40, r2, r3, r4, r5]) - hH (keyL [40, 40, r2, r3, r4, r5]) +
      hV (keyT [40, 40, r2, r3, r4, r5]) - hV (keyB [40, 40, r2, r3, r4, r5]) + FzF zq [40, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_40 = true := by decide +kernel
  simp only [chkB40_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 41, r2, r3, r4, r5]) - hH (keyL [40, 41, r2, r3, r4, r5]) +
      hV (keyT [40, 41, r2, r3, r4, r5]) - hV (keyB [40, 41, r2, r3, r4, r5]) + FzF zq [40, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_41 :
    ∀ r2, r2 < 64 → allowed (code3 40 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 41, r2, r3, r4, r5]) - hH (keyL [40, 41, r2, r3, r4, r5]) +
      hV (keyT [40, 41, r2, r3, r4, r5]) - hV (keyB [40, 41, r2, r3, r4, r5]) + FzF zq [40, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_41 = true := by decide +kernel
  simp only [chkB40_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 42, r2, r3, r4, r5]) - hH (keyL [40, 42, r2, r3, r4, r5]) +
      hV (keyT [40, 42, r2, r3, r4, r5]) - hV (keyB [40, 42, r2, r3, r4, r5]) + FzF zq [40, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_42 :
    ∀ r2, r2 < 64 → allowed (code3 40 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 42, r2, r3, r4, r5]) - hH (keyL [40, 42, r2, r3, r4, r5]) +
      hV (keyT [40, 42, r2, r3, r4, r5]) - hV (keyB [40, 42, r2, r3, r4, r5]) + FzF zq [40, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_42 = true := by decide +kernel
  simp only [chkB40_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 43, r2, r3, r4, r5]) - hH (keyL [40, 43, r2, r3, r4, r5]) +
      hV (keyT [40, 43, r2, r3, r4, r5]) - hV (keyB [40, 43, r2, r3, r4, r5]) + FzF zq [40, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_43 :
    ∀ r2, r2 < 64 → allowed (code3 40 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 43, r2, r3, r4, r5]) - hH (keyL [40, 43, r2, r3, r4, r5]) +
      hV (keyT [40, 43, r2, r3, r4, r5]) - hV (keyB [40, 43, r2, r3, r4, r5]) + FzF zq [40, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_43 = true := by decide +kernel
  simp only [chkB40_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 44, r2, r3, r4, r5]) - hH (keyL [40, 44, r2, r3, r4, r5]) +
      hV (keyT [40, 44, r2, r3, r4, r5]) - hV (keyB [40, 44, r2, r3, r4, r5]) + FzF zq [40, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_44 :
    ∀ r2, r2 < 64 → allowed (code3 40 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 44, r2, r3, r4, r5]) - hH (keyL [40, 44, r2, r3, r4, r5]) +
      hV (keyT [40, 44, r2, r3, r4, r5]) - hV (keyB [40, 44, r2, r3, r4, r5]) + FzF zq [40, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_44 = true := by decide +kernel
  simp only [chkB40_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 45, r2, r3, r4, r5]) - hH (keyL [40, 45, r2, r3, r4, r5]) +
      hV (keyT [40, 45, r2, r3, r4, r5]) - hV (keyB [40, 45, r2, r3, r4, r5]) + FzF zq [40, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_45 :
    ∀ r2, r2 < 64 → allowed (code3 40 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 45, r2, r3, r4, r5]) - hH (keyL [40, 45, r2, r3, r4, r5]) +
      hV (keyT [40, 45, r2, r3, r4, r5]) - hV (keyB [40, 45, r2, r3, r4, r5]) + FzF zq [40, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_45 = true := by decide +kernel
  simp only [chkB40_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 46, r2, r3, r4, r5]) - hH (keyL [40, 46, r2, r3, r4, r5]) +
      hV (keyT [40, 46, r2, r3, r4, r5]) - hV (keyB [40, 46, r2, r3, r4, r5]) + FzF zq [40, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_46 :
    ∀ r2, r2 < 64 → allowed (code3 40 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 46, r2, r3, r4, r5]) - hH (keyL [40, 46, r2, r3, r4, r5]) +
      hV (keyT [40, 46, r2, r3, r4, r5]) - hV (keyB [40, 46, r2, r3, r4, r5]) + FzF zq [40, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_46 = true := by decide +kernel
  simp only [chkB40_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 47, r2, r3, r4, r5]) - hH (keyL [40, 47, r2, r3, r4, r5]) +
      hV (keyT [40, 47, r2, r3, r4, r5]) - hV (keyB [40, 47, r2, r3, r4, r5]) + FzF zq [40, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_47 :
    ∀ r2, r2 < 64 → allowed (code3 40 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 47, r2, r3, r4, r5]) - hH (keyL [40, 47, r2, r3, r4, r5]) +
      hV (keyT [40, 47, r2, r3, r4, r5]) - hV (keyB [40, 47, r2, r3, r4, r5]) + FzF zq [40, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_47 = true := by decide +kernel
  simp only [chkB40_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 48, r2, r3, r4, r5]) - hH (keyL [40, 48, r2, r3, r4, r5]) +
      hV (keyT [40, 48, r2, r3, r4, r5]) - hV (keyB [40, 48, r2, r3, r4, r5]) + FzF zq [40, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_48 :
    ∀ r2, r2 < 64 → allowed (code3 40 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 48, r2, r3, r4, r5]) - hH (keyL [40, 48, r2, r3, r4, r5]) +
      hV (keyT [40, 48, r2, r3, r4, r5]) - hV (keyB [40, 48, r2, r3, r4, r5]) + FzF zq [40, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_48 = true := by decide +kernel
  simp only [chkB40_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 49, r2, r3, r4, r5]) - hH (keyL [40, 49, r2, r3, r4, r5]) +
      hV (keyT [40, 49, r2, r3, r4, r5]) - hV (keyB [40, 49, r2, r3, r4, r5]) + FzF zq [40, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_49 :
    ∀ r2, r2 < 64 → allowed (code3 40 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 49, r2, r3, r4, r5]) - hH (keyL [40, 49, r2, r3, r4, r5]) +
      hV (keyT [40, 49, r2, r3, r4, r5]) - hV (keyB [40, 49, r2, r3, r4, r5]) + FzF zq [40, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_49 = true := by decide +kernel
  simp only [chkB40_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 50, r2, r3, r4, r5]) - hH (keyL [40, 50, r2, r3, r4, r5]) +
      hV (keyT [40, 50, r2, r3, r4, r5]) - hV (keyB [40, 50, r2, r3, r4, r5]) + FzF zq [40, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_50 :
    ∀ r2, r2 < 64 → allowed (code3 40 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 50, r2, r3, r4, r5]) - hH (keyL [40, 50, r2, r3, r4, r5]) +
      hV (keyT [40, 50, r2, r3, r4, r5]) - hV (keyB [40, 50, r2, r3, r4, r5]) + FzF zq [40, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_50 = true := by decide +kernel
  simp only [chkB40_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 51, r2, r3, r4, r5]) - hH (keyL [40, 51, r2, r3, r4, r5]) +
      hV (keyT [40, 51, r2, r3, r4, r5]) - hV (keyB [40, 51, r2, r3, r4, r5]) + FzF zq [40, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_51 :
    ∀ r2, r2 < 64 → allowed (code3 40 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 51, r2, r3, r4, r5]) - hH (keyL [40, 51, r2, r3, r4, r5]) +
      hV (keyT [40, 51, r2, r3, r4, r5]) - hV (keyB [40, 51, r2, r3, r4, r5]) + FzF zq [40, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_51 = true := by decide +kernel
  simp only [chkB40_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 52, r2, r3, r4, r5]) - hH (keyL [40, 52, r2, r3, r4, r5]) +
      hV (keyT [40, 52, r2, r3, r4, r5]) - hV (keyB [40, 52, r2, r3, r4, r5]) + FzF zq [40, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_52 :
    ∀ r2, r2 < 64 → allowed (code3 40 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 52, r2, r3, r4, r5]) - hH (keyL [40, 52, r2, r3, r4, r5]) +
      hV (keyT [40, 52, r2, r3, r4, r5]) - hV (keyB [40, 52, r2, r3, r4, r5]) + FzF zq [40, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_52 = true := by decide +kernel
  simp only [chkB40_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 53, r2, r3, r4, r5]) - hH (keyL [40, 53, r2, r3, r4, r5]) +
      hV (keyT [40, 53, r2, r3, r4, r5]) - hV (keyB [40, 53, r2, r3, r4, r5]) + FzF zq [40, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_53 :
    ∀ r2, r2 < 64 → allowed (code3 40 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 53, r2, r3, r4, r5]) - hH (keyL [40, 53, r2, r3, r4, r5]) +
      hV (keyT [40, 53, r2, r3, r4, r5]) - hV (keyB [40, 53, r2, r3, r4, r5]) + FzF zq [40, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_53 = true := by decide +kernel
  simp only [chkB40_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 54, r2, r3, r4, r5]) - hH (keyL [40, 54, r2, r3, r4, r5]) +
      hV (keyT [40, 54, r2, r3, r4, r5]) - hV (keyB [40, 54, r2, r3, r4, r5]) + FzF zq [40, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_54 :
    ∀ r2, r2 < 64 → allowed (code3 40 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 54, r2, r3, r4, r5]) - hH (keyL [40, 54, r2, r3, r4, r5]) +
      hV (keyT [40, 54, r2, r3, r4, r5]) - hV (keyB [40, 54, r2, r3, r4, r5]) + FzF zq [40, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_54 = true := by decide +kernel
  simp only [chkB40_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 55, r2, r3, r4, r5]) - hH (keyL [40, 55, r2, r3, r4, r5]) +
      hV (keyT [40, 55, r2, r3, r4, r5]) - hV (keyB [40, 55, r2, r3, r4, r5]) + FzF zq [40, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_55 :
    ∀ r2, r2 < 64 → allowed (code3 40 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 55, r2, r3, r4, r5]) - hH (keyL [40, 55, r2, r3, r4, r5]) +
      hV (keyT [40, 55, r2, r3, r4, r5]) - hV (keyB [40, 55, r2, r3, r4, r5]) + FzF zq [40, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_55 = true := by decide +kernel
  simp only [chkB40_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 56, r2, r3, r4, r5]) - hH (keyL [40, 56, r2, r3, r4, r5]) +
      hV (keyT [40, 56, r2, r3, r4, r5]) - hV (keyB [40, 56, r2, r3, r4, r5]) + FzF zq [40, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_56 :
    ∀ r2, r2 < 64 → allowed (code3 40 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 56, r2, r3, r4, r5]) - hH (keyL [40, 56, r2, r3, r4, r5]) +
      hV (keyT [40, 56, r2, r3, r4, r5]) - hV (keyB [40, 56, r2, r3, r4, r5]) + FzF zq [40, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_56 = true := by decide +kernel
  simp only [chkB40_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 57, r2, r3, r4, r5]) - hH (keyL [40, 57, r2, r3, r4, r5]) +
      hV (keyT [40, 57, r2, r3, r4, r5]) - hV (keyB [40, 57, r2, r3, r4, r5]) + FzF zq [40, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_57 :
    ∀ r2, r2 < 64 → allowed (code3 40 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 57, r2, r3, r4, r5]) - hH (keyL [40, 57, r2, r3, r4, r5]) +
      hV (keyT [40, 57, r2, r3, r4, r5]) - hV (keyB [40, 57, r2, r3, r4, r5]) + FzF zq [40, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_57 = true := by decide +kernel
  simp only [chkB40_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 58, r2, r3, r4, r5]) - hH (keyL [40, 58, r2, r3, r4, r5]) +
      hV (keyT [40, 58, r2, r3, r4, r5]) - hV (keyB [40, 58, r2, r3, r4, r5]) + FzF zq [40, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_58 :
    ∀ r2, r2 < 64 → allowed (code3 40 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 58, r2, r3, r4, r5]) - hH (keyL [40, 58, r2, r3, r4, r5]) +
      hV (keyT [40, 58, r2, r3, r4, r5]) - hV (keyB [40, 58, r2, r3, r4, r5]) + FzF zq [40, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_58 = true := by decide +kernel
  simp only [chkB40_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 59, r2, r3, r4, r5]) - hH (keyL [40, 59, r2, r3, r4, r5]) +
      hV (keyT [40, 59, r2, r3, r4, r5]) - hV (keyB [40, 59, r2, r3, r4, r5]) + FzF zq [40, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_59 :
    ∀ r2, r2 < 64 → allowed (code3 40 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 59, r2, r3, r4, r5]) - hH (keyL [40, 59, r2, r3, r4, r5]) +
      hV (keyT [40, 59, r2, r3, r4, r5]) - hV (keyB [40, 59, r2, r3, r4, r5]) + FzF zq [40, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_59 = true := by decide +kernel
  simp only [chkB40_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 60, r2, r3, r4, r5]) - hH (keyL [40, 60, r2, r3, r4, r5]) +
      hV (keyT [40, 60, r2, r3, r4, r5]) - hV (keyB [40, 60, r2, r3, r4, r5]) + FzF zq [40, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_60 :
    ∀ r2, r2 < 64 → allowed (code3 40 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 60, r2, r3, r4, r5]) - hH (keyL [40, 60, r2, r3, r4, r5]) +
      hV (keyT [40, 60, r2, r3, r4, r5]) - hV (keyB [40, 60, r2, r3, r4, r5]) + FzF zq [40, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_60 = true := by decide +kernel
  simp only [chkB40_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 61, r2, r3, r4, r5]) - hH (keyL [40, 61, r2, r3, r4, r5]) +
      hV (keyT [40, 61, r2, r3, r4, r5]) - hV (keyB [40, 61, r2, r3, r4, r5]) + FzF zq [40, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_61 :
    ∀ r2, r2 < 64 → allowed (code3 40 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 61, r2, r3, r4, r5]) - hH (keyL [40, 61, r2, r3, r4, r5]) +
      hV (keyT [40, 61, r2, r3, r4, r5]) - hV (keyB [40, 61, r2, r3, r4, r5]) + FzF zq [40, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_61 = true := by decide +kernel
  simp only [chkB40_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 62, r2, r3, r4, r5]) - hH (keyL [40, 62, r2, r3, r4, r5]) +
      hV (keyT [40, 62, r2, r3, r4, r5]) - hV (keyB [40, 62, r2, r3, r4, r5]) + FzF zq [40, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_62 :
    ∀ r2, r2 < 64 → allowed (code3 40 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 62, r2, r3, r4, r5]) - hH (keyL [40, 62, r2, r3, r4, r5]) +
      hV (keyT [40, 62, r2, r3, r4, r5]) - hV (keyB [40, 62, r2, r3, r4, r5]) + FzF zq [40, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_62 = true := by decide +kernel
  simp only [chkB40_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB40_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 40 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [40, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 63, r2, r3, r4, r5]) - hH (keyL [40, 63, r2, r3, r4, r5]) +
      hV (keyT [40, 63, r2, r3, r4, r5]) - hV (keyB [40, 63, r2, r3, r4, r5]) + FzF zq [40, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk40_63 :
    ∀ r2, r2 < 64 → allowed (code3 40 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, 63, r2, r3, r4, r5]) - hH (keyL [40, 63, r2, r3, r4, r5]) +
      hV (keyT [40, 63, r2, r3, r4, r5]) - hV (keyB [40, 63, r2, r3, r4, r5]) + FzF zq [40, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB40_63 = true := by decide +kernel
  simp only [chkB40_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 40 satisfies the certificate inequality. -/
theorem chk40 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 40 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [40, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [40, r1, r2, r3, r4, r5]) - hH (keyL [40, r1, r2, r3, r4, r5]) +
      hV (keyT [40, r1, r2, r3, r4, r5]) - hV (keyB [40, r1, r2, r3, r4, r5]) + FzF zq [40, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk40_0
  · exact chk40_1
  · exact chk40_2
  · exact chk40_3
  · exact chk40_4
  · exact chk40_5
  · exact chk40_6
  · exact chk40_7
  · exact chk40_8
  · exact chk40_9
  · exact chk40_10
  · exact chk40_11
  · exact chk40_12
  · exact chk40_13
  · exact chk40_14
  · exact chk40_15
  · exact chk40_16
  · exact chk40_17
  · exact chk40_18
  · exact chk40_19
  · exact chk40_20
  · exact chk40_21
  · exact chk40_22
  · exact chk40_23
  · exact chk40_24
  · exact chk40_25
  · exact chk40_26
  · exact chk40_27
  · exact chk40_28
  · exact chk40_29
  · exact chk40_30
  · exact chk40_31
  · exact chk40_32
  · exact chk40_33
  · exact chk40_34
  · exact chk40_35
  · exact chk40_36
  · exact chk40_37
  · exact chk40_38
  · exact chk40_39
  · exact chk40_40
  · exact chk40_41
  · exact chk40_42
  · exact chk40_43
  · exact chk40_44
  · exact chk40_45
  · exact chk40_46
  · exact chk40_47
  · exact chk40_48
  · exact chk40_49
  · exact chk40_50
  · exact chk40_51
  · exact chk40_52
  · exact chk40_53
  · exact chk40_54
  · exact chk40_55
  · exact chk40_56
  · exact chk40_57
  · exact chk40_58
  · exact chk40_59
  · exact chk40_60
  · exact chk40_61
  · exact chk40_62
  · exact chk40_63

end ThinCoupled.Proto6
