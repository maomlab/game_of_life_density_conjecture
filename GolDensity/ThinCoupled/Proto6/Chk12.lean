import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB12_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 0, r2, r3, r4, r5]) - hH (keyL [12, 0, r2, r3, r4, r5]) +
      hV (keyT [12, 0, r2, r3, r4, r5]) - hV (keyB [12, 0, r2, r3, r4, r5]) + FzF zq [12, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_0 :
    ∀ r2, r2 < 64 → allowed (code3 12 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 0, r2, r3, r4, r5]) - hH (keyL [12, 0, r2, r3, r4, r5]) +
      hV (keyT [12, 0, r2, r3, r4, r5]) - hV (keyB [12, 0, r2, r3, r4, r5]) + FzF zq [12, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_0 = true := by decide +kernel
  simp only [chkB12_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 1, r2, r3, r4, r5]) - hH (keyL [12, 1, r2, r3, r4, r5]) +
      hV (keyT [12, 1, r2, r3, r4, r5]) - hV (keyB [12, 1, r2, r3, r4, r5]) + FzF zq [12, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_1 :
    ∀ r2, r2 < 64 → allowed (code3 12 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 1, r2, r3, r4, r5]) - hH (keyL [12, 1, r2, r3, r4, r5]) +
      hV (keyT [12, 1, r2, r3, r4, r5]) - hV (keyB [12, 1, r2, r3, r4, r5]) + FzF zq [12, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_1 = true := by decide +kernel
  simp only [chkB12_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 2, r2, r3, r4, r5]) - hH (keyL [12, 2, r2, r3, r4, r5]) +
      hV (keyT [12, 2, r2, r3, r4, r5]) - hV (keyB [12, 2, r2, r3, r4, r5]) + FzF zq [12, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_2 :
    ∀ r2, r2 < 64 → allowed (code3 12 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 2, r2, r3, r4, r5]) - hH (keyL [12, 2, r2, r3, r4, r5]) +
      hV (keyT [12, 2, r2, r3, r4, r5]) - hV (keyB [12, 2, r2, r3, r4, r5]) + FzF zq [12, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_2 = true := by decide +kernel
  simp only [chkB12_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 3, r2, r3, r4, r5]) - hH (keyL [12, 3, r2, r3, r4, r5]) +
      hV (keyT [12, 3, r2, r3, r4, r5]) - hV (keyB [12, 3, r2, r3, r4, r5]) + FzF zq [12, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_3 :
    ∀ r2, r2 < 64 → allowed (code3 12 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 3, r2, r3, r4, r5]) - hH (keyL [12, 3, r2, r3, r4, r5]) +
      hV (keyT [12, 3, r2, r3, r4, r5]) - hV (keyB [12, 3, r2, r3, r4, r5]) + FzF zq [12, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_3 = true := by decide +kernel
  simp only [chkB12_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 4, r2, r3, r4, r5]) - hH (keyL [12, 4, r2, r3, r4, r5]) +
      hV (keyT [12, 4, r2, r3, r4, r5]) - hV (keyB [12, 4, r2, r3, r4, r5]) + FzF zq [12, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_4 :
    ∀ r2, r2 < 64 → allowed (code3 12 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 4, r2, r3, r4, r5]) - hH (keyL [12, 4, r2, r3, r4, r5]) +
      hV (keyT [12, 4, r2, r3, r4, r5]) - hV (keyB [12, 4, r2, r3, r4, r5]) + FzF zq [12, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_4 = true := by decide +kernel
  simp only [chkB12_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 5, r2, r3, r4, r5]) - hH (keyL [12, 5, r2, r3, r4, r5]) +
      hV (keyT [12, 5, r2, r3, r4, r5]) - hV (keyB [12, 5, r2, r3, r4, r5]) + FzF zq [12, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_5 :
    ∀ r2, r2 < 64 → allowed (code3 12 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 5, r2, r3, r4, r5]) - hH (keyL [12, 5, r2, r3, r4, r5]) +
      hV (keyT [12, 5, r2, r3, r4, r5]) - hV (keyB [12, 5, r2, r3, r4, r5]) + FzF zq [12, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_5 = true := by decide +kernel
  simp only [chkB12_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 6, r2, r3, r4, r5]) - hH (keyL [12, 6, r2, r3, r4, r5]) +
      hV (keyT [12, 6, r2, r3, r4, r5]) - hV (keyB [12, 6, r2, r3, r4, r5]) + FzF zq [12, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_6 :
    ∀ r2, r2 < 64 → allowed (code3 12 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 6, r2, r3, r4, r5]) - hH (keyL [12, 6, r2, r3, r4, r5]) +
      hV (keyT [12, 6, r2, r3, r4, r5]) - hV (keyB [12, 6, r2, r3, r4, r5]) + FzF zq [12, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_6 = true := by decide +kernel
  simp only [chkB12_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 7, r2, r3, r4, r5]) - hH (keyL [12, 7, r2, r3, r4, r5]) +
      hV (keyT [12, 7, r2, r3, r4, r5]) - hV (keyB [12, 7, r2, r3, r4, r5]) + FzF zq [12, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_7 :
    ∀ r2, r2 < 64 → allowed (code3 12 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 7, r2, r3, r4, r5]) - hH (keyL [12, 7, r2, r3, r4, r5]) +
      hV (keyT [12, 7, r2, r3, r4, r5]) - hV (keyB [12, 7, r2, r3, r4, r5]) + FzF zq [12, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_7 = true := by decide +kernel
  simp only [chkB12_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 8, r2, r3, r4, r5]) - hH (keyL [12, 8, r2, r3, r4, r5]) +
      hV (keyT [12, 8, r2, r3, r4, r5]) - hV (keyB [12, 8, r2, r3, r4, r5]) + FzF zq [12, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_8 :
    ∀ r2, r2 < 64 → allowed (code3 12 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 8, r2, r3, r4, r5]) - hH (keyL [12, 8, r2, r3, r4, r5]) +
      hV (keyT [12, 8, r2, r3, r4, r5]) - hV (keyB [12, 8, r2, r3, r4, r5]) + FzF zq [12, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_8 = true := by decide +kernel
  simp only [chkB12_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 9, r2, r3, r4, r5]) - hH (keyL [12, 9, r2, r3, r4, r5]) +
      hV (keyT [12, 9, r2, r3, r4, r5]) - hV (keyB [12, 9, r2, r3, r4, r5]) + FzF zq [12, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_9 :
    ∀ r2, r2 < 64 → allowed (code3 12 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 9, r2, r3, r4, r5]) - hH (keyL [12, 9, r2, r3, r4, r5]) +
      hV (keyT [12, 9, r2, r3, r4, r5]) - hV (keyB [12, 9, r2, r3, r4, r5]) + FzF zq [12, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_9 = true := by decide +kernel
  simp only [chkB12_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 10, r2, r3, r4, r5]) - hH (keyL [12, 10, r2, r3, r4, r5]) +
      hV (keyT [12, 10, r2, r3, r4, r5]) - hV (keyB [12, 10, r2, r3, r4, r5]) + FzF zq [12, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_10 :
    ∀ r2, r2 < 64 → allowed (code3 12 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 10, r2, r3, r4, r5]) - hH (keyL [12, 10, r2, r3, r4, r5]) +
      hV (keyT [12, 10, r2, r3, r4, r5]) - hV (keyB [12, 10, r2, r3, r4, r5]) + FzF zq [12, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_10 = true := by decide +kernel
  simp only [chkB12_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 11, r2, r3, r4, r5]) - hH (keyL [12, 11, r2, r3, r4, r5]) +
      hV (keyT [12, 11, r2, r3, r4, r5]) - hV (keyB [12, 11, r2, r3, r4, r5]) + FzF zq [12, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_11 :
    ∀ r2, r2 < 64 → allowed (code3 12 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 11, r2, r3, r4, r5]) - hH (keyL [12, 11, r2, r3, r4, r5]) +
      hV (keyT [12, 11, r2, r3, r4, r5]) - hV (keyB [12, 11, r2, r3, r4, r5]) + FzF zq [12, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_11 = true := by decide +kernel
  simp only [chkB12_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 12, r2, r3, r4, r5]) - hH (keyL [12, 12, r2, r3, r4, r5]) +
      hV (keyT [12, 12, r2, r3, r4, r5]) - hV (keyB [12, 12, r2, r3, r4, r5]) + FzF zq [12, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_12 :
    ∀ r2, r2 < 64 → allowed (code3 12 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 12, r2, r3, r4, r5]) - hH (keyL [12, 12, r2, r3, r4, r5]) +
      hV (keyT [12, 12, r2, r3, r4, r5]) - hV (keyB [12, 12, r2, r3, r4, r5]) + FzF zq [12, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_12 = true := by decide +kernel
  simp only [chkB12_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 13, r2, r3, r4, r5]) - hH (keyL [12, 13, r2, r3, r4, r5]) +
      hV (keyT [12, 13, r2, r3, r4, r5]) - hV (keyB [12, 13, r2, r3, r4, r5]) + FzF zq [12, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_13 :
    ∀ r2, r2 < 64 → allowed (code3 12 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 13, r2, r3, r4, r5]) - hH (keyL [12, 13, r2, r3, r4, r5]) +
      hV (keyT [12, 13, r2, r3, r4, r5]) - hV (keyB [12, 13, r2, r3, r4, r5]) + FzF zq [12, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_13 = true := by decide +kernel
  simp only [chkB12_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 14, r2, r3, r4, r5]) - hH (keyL [12, 14, r2, r3, r4, r5]) +
      hV (keyT [12, 14, r2, r3, r4, r5]) - hV (keyB [12, 14, r2, r3, r4, r5]) + FzF zq [12, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_14 :
    ∀ r2, r2 < 64 → allowed (code3 12 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 14, r2, r3, r4, r5]) - hH (keyL [12, 14, r2, r3, r4, r5]) +
      hV (keyT [12, 14, r2, r3, r4, r5]) - hV (keyB [12, 14, r2, r3, r4, r5]) + FzF zq [12, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_14 = true := by decide +kernel
  simp only [chkB12_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 15, r2, r3, r4, r5]) - hH (keyL [12, 15, r2, r3, r4, r5]) +
      hV (keyT [12, 15, r2, r3, r4, r5]) - hV (keyB [12, 15, r2, r3, r4, r5]) + FzF zq [12, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_15 :
    ∀ r2, r2 < 64 → allowed (code3 12 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 15, r2, r3, r4, r5]) - hH (keyL [12, 15, r2, r3, r4, r5]) +
      hV (keyT [12, 15, r2, r3, r4, r5]) - hV (keyB [12, 15, r2, r3, r4, r5]) + FzF zq [12, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_15 = true := by decide +kernel
  simp only [chkB12_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 16, r2, r3, r4, r5]) - hH (keyL [12, 16, r2, r3, r4, r5]) +
      hV (keyT [12, 16, r2, r3, r4, r5]) - hV (keyB [12, 16, r2, r3, r4, r5]) + FzF zq [12, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_16 :
    ∀ r2, r2 < 64 → allowed (code3 12 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 16, r2, r3, r4, r5]) - hH (keyL [12, 16, r2, r3, r4, r5]) +
      hV (keyT [12, 16, r2, r3, r4, r5]) - hV (keyB [12, 16, r2, r3, r4, r5]) + FzF zq [12, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_16 = true := by decide +kernel
  simp only [chkB12_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 17, r2, r3, r4, r5]) - hH (keyL [12, 17, r2, r3, r4, r5]) +
      hV (keyT [12, 17, r2, r3, r4, r5]) - hV (keyB [12, 17, r2, r3, r4, r5]) + FzF zq [12, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_17 :
    ∀ r2, r2 < 64 → allowed (code3 12 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 17, r2, r3, r4, r5]) - hH (keyL [12, 17, r2, r3, r4, r5]) +
      hV (keyT [12, 17, r2, r3, r4, r5]) - hV (keyB [12, 17, r2, r3, r4, r5]) + FzF zq [12, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_17 = true := by decide +kernel
  simp only [chkB12_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 18, r2, r3, r4, r5]) - hH (keyL [12, 18, r2, r3, r4, r5]) +
      hV (keyT [12, 18, r2, r3, r4, r5]) - hV (keyB [12, 18, r2, r3, r4, r5]) + FzF zq [12, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_18 :
    ∀ r2, r2 < 64 → allowed (code3 12 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 18, r2, r3, r4, r5]) - hH (keyL [12, 18, r2, r3, r4, r5]) +
      hV (keyT [12, 18, r2, r3, r4, r5]) - hV (keyB [12, 18, r2, r3, r4, r5]) + FzF zq [12, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_18 = true := by decide +kernel
  simp only [chkB12_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 19, r2, r3, r4, r5]) - hH (keyL [12, 19, r2, r3, r4, r5]) +
      hV (keyT [12, 19, r2, r3, r4, r5]) - hV (keyB [12, 19, r2, r3, r4, r5]) + FzF zq [12, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_19 :
    ∀ r2, r2 < 64 → allowed (code3 12 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 19, r2, r3, r4, r5]) - hH (keyL [12, 19, r2, r3, r4, r5]) +
      hV (keyT [12, 19, r2, r3, r4, r5]) - hV (keyB [12, 19, r2, r3, r4, r5]) + FzF zq [12, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_19 = true := by decide +kernel
  simp only [chkB12_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 20, r2, r3, r4, r5]) - hH (keyL [12, 20, r2, r3, r4, r5]) +
      hV (keyT [12, 20, r2, r3, r4, r5]) - hV (keyB [12, 20, r2, r3, r4, r5]) + FzF zq [12, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_20 :
    ∀ r2, r2 < 64 → allowed (code3 12 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 20, r2, r3, r4, r5]) - hH (keyL [12, 20, r2, r3, r4, r5]) +
      hV (keyT [12, 20, r2, r3, r4, r5]) - hV (keyB [12, 20, r2, r3, r4, r5]) + FzF zq [12, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_20 = true := by decide +kernel
  simp only [chkB12_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 21, r2, r3, r4, r5]) - hH (keyL [12, 21, r2, r3, r4, r5]) +
      hV (keyT [12, 21, r2, r3, r4, r5]) - hV (keyB [12, 21, r2, r3, r4, r5]) + FzF zq [12, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_21 :
    ∀ r2, r2 < 64 → allowed (code3 12 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 21, r2, r3, r4, r5]) - hH (keyL [12, 21, r2, r3, r4, r5]) +
      hV (keyT [12, 21, r2, r3, r4, r5]) - hV (keyB [12, 21, r2, r3, r4, r5]) + FzF zq [12, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_21 = true := by decide +kernel
  simp only [chkB12_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 22, r2, r3, r4, r5]) - hH (keyL [12, 22, r2, r3, r4, r5]) +
      hV (keyT [12, 22, r2, r3, r4, r5]) - hV (keyB [12, 22, r2, r3, r4, r5]) + FzF zq [12, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_22 :
    ∀ r2, r2 < 64 → allowed (code3 12 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 22, r2, r3, r4, r5]) - hH (keyL [12, 22, r2, r3, r4, r5]) +
      hV (keyT [12, 22, r2, r3, r4, r5]) - hV (keyB [12, 22, r2, r3, r4, r5]) + FzF zq [12, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_22 = true := by decide +kernel
  simp only [chkB12_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 23, r2, r3, r4, r5]) - hH (keyL [12, 23, r2, r3, r4, r5]) +
      hV (keyT [12, 23, r2, r3, r4, r5]) - hV (keyB [12, 23, r2, r3, r4, r5]) + FzF zq [12, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_23 :
    ∀ r2, r2 < 64 → allowed (code3 12 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 23, r2, r3, r4, r5]) - hH (keyL [12, 23, r2, r3, r4, r5]) +
      hV (keyT [12, 23, r2, r3, r4, r5]) - hV (keyB [12, 23, r2, r3, r4, r5]) + FzF zq [12, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_23 = true := by decide +kernel
  simp only [chkB12_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 24, r2, r3, r4, r5]) - hH (keyL [12, 24, r2, r3, r4, r5]) +
      hV (keyT [12, 24, r2, r3, r4, r5]) - hV (keyB [12, 24, r2, r3, r4, r5]) + FzF zq [12, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_24 :
    ∀ r2, r2 < 64 → allowed (code3 12 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 24, r2, r3, r4, r5]) - hH (keyL [12, 24, r2, r3, r4, r5]) +
      hV (keyT [12, 24, r2, r3, r4, r5]) - hV (keyB [12, 24, r2, r3, r4, r5]) + FzF zq [12, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_24 = true := by decide +kernel
  simp only [chkB12_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 25, r2, r3, r4, r5]) - hH (keyL [12, 25, r2, r3, r4, r5]) +
      hV (keyT [12, 25, r2, r3, r4, r5]) - hV (keyB [12, 25, r2, r3, r4, r5]) + FzF zq [12, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_25 :
    ∀ r2, r2 < 64 → allowed (code3 12 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 25, r2, r3, r4, r5]) - hH (keyL [12, 25, r2, r3, r4, r5]) +
      hV (keyT [12, 25, r2, r3, r4, r5]) - hV (keyB [12, 25, r2, r3, r4, r5]) + FzF zq [12, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_25 = true := by decide +kernel
  simp only [chkB12_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 26, r2, r3, r4, r5]) - hH (keyL [12, 26, r2, r3, r4, r5]) +
      hV (keyT [12, 26, r2, r3, r4, r5]) - hV (keyB [12, 26, r2, r3, r4, r5]) + FzF zq [12, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_26 :
    ∀ r2, r2 < 64 → allowed (code3 12 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 26, r2, r3, r4, r5]) - hH (keyL [12, 26, r2, r3, r4, r5]) +
      hV (keyT [12, 26, r2, r3, r4, r5]) - hV (keyB [12, 26, r2, r3, r4, r5]) + FzF zq [12, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_26 = true := by decide +kernel
  simp only [chkB12_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 27, r2, r3, r4, r5]) - hH (keyL [12, 27, r2, r3, r4, r5]) +
      hV (keyT [12, 27, r2, r3, r4, r5]) - hV (keyB [12, 27, r2, r3, r4, r5]) + FzF zq [12, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_27 :
    ∀ r2, r2 < 64 → allowed (code3 12 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 27, r2, r3, r4, r5]) - hH (keyL [12, 27, r2, r3, r4, r5]) +
      hV (keyT [12, 27, r2, r3, r4, r5]) - hV (keyB [12, 27, r2, r3, r4, r5]) + FzF zq [12, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_27 = true := by decide +kernel
  simp only [chkB12_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 28, r2, r3, r4, r5]) - hH (keyL [12, 28, r2, r3, r4, r5]) +
      hV (keyT [12, 28, r2, r3, r4, r5]) - hV (keyB [12, 28, r2, r3, r4, r5]) + FzF zq [12, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_28 :
    ∀ r2, r2 < 64 → allowed (code3 12 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 28, r2, r3, r4, r5]) - hH (keyL [12, 28, r2, r3, r4, r5]) +
      hV (keyT [12, 28, r2, r3, r4, r5]) - hV (keyB [12, 28, r2, r3, r4, r5]) + FzF zq [12, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_28 = true := by decide +kernel
  simp only [chkB12_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 29, r2, r3, r4, r5]) - hH (keyL [12, 29, r2, r3, r4, r5]) +
      hV (keyT [12, 29, r2, r3, r4, r5]) - hV (keyB [12, 29, r2, r3, r4, r5]) + FzF zq [12, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_29 :
    ∀ r2, r2 < 64 → allowed (code3 12 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 29, r2, r3, r4, r5]) - hH (keyL [12, 29, r2, r3, r4, r5]) +
      hV (keyT [12, 29, r2, r3, r4, r5]) - hV (keyB [12, 29, r2, r3, r4, r5]) + FzF zq [12, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_29 = true := by decide +kernel
  simp only [chkB12_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 30, r2, r3, r4, r5]) - hH (keyL [12, 30, r2, r3, r4, r5]) +
      hV (keyT [12, 30, r2, r3, r4, r5]) - hV (keyB [12, 30, r2, r3, r4, r5]) + FzF zq [12, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_30 :
    ∀ r2, r2 < 64 → allowed (code3 12 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 30, r2, r3, r4, r5]) - hH (keyL [12, 30, r2, r3, r4, r5]) +
      hV (keyT [12, 30, r2, r3, r4, r5]) - hV (keyB [12, 30, r2, r3, r4, r5]) + FzF zq [12, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_30 = true := by decide +kernel
  simp only [chkB12_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 31, r2, r3, r4, r5]) - hH (keyL [12, 31, r2, r3, r4, r5]) +
      hV (keyT [12, 31, r2, r3, r4, r5]) - hV (keyB [12, 31, r2, r3, r4, r5]) + FzF zq [12, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_31 :
    ∀ r2, r2 < 64 → allowed (code3 12 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 31, r2, r3, r4, r5]) - hH (keyL [12, 31, r2, r3, r4, r5]) +
      hV (keyT [12, 31, r2, r3, r4, r5]) - hV (keyB [12, 31, r2, r3, r4, r5]) + FzF zq [12, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_31 = true := by decide +kernel
  simp only [chkB12_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 32, r2, r3, r4, r5]) - hH (keyL [12, 32, r2, r3, r4, r5]) +
      hV (keyT [12, 32, r2, r3, r4, r5]) - hV (keyB [12, 32, r2, r3, r4, r5]) + FzF zq [12, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_32 :
    ∀ r2, r2 < 64 → allowed (code3 12 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 32, r2, r3, r4, r5]) - hH (keyL [12, 32, r2, r3, r4, r5]) +
      hV (keyT [12, 32, r2, r3, r4, r5]) - hV (keyB [12, 32, r2, r3, r4, r5]) + FzF zq [12, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_32 = true := by decide +kernel
  simp only [chkB12_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 33, r2, r3, r4, r5]) - hH (keyL [12, 33, r2, r3, r4, r5]) +
      hV (keyT [12, 33, r2, r3, r4, r5]) - hV (keyB [12, 33, r2, r3, r4, r5]) + FzF zq [12, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_33 :
    ∀ r2, r2 < 64 → allowed (code3 12 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 33, r2, r3, r4, r5]) - hH (keyL [12, 33, r2, r3, r4, r5]) +
      hV (keyT [12, 33, r2, r3, r4, r5]) - hV (keyB [12, 33, r2, r3, r4, r5]) + FzF zq [12, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_33 = true := by decide +kernel
  simp only [chkB12_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 34, r2, r3, r4, r5]) - hH (keyL [12, 34, r2, r3, r4, r5]) +
      hV (keyT [12, 34, r2, r3, r4, r5]) - hV (keyB [12, 34, r2, r3, r4, r5]) + FzF zq [12, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_34 :
    ∀ r2, r2 < 64 → allowed (code3 12 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 34, r2, r3, r4, r5]) - hH (keyL [12, 34, r2, r3, r4, r5]) +
      hV (keyT [12, 34, r2, r3, r4, r5]) - hV (keyB [12, 34, r2, r3, r4, r5]) + FzF zq [12, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_34 = true := by decide +kernel
  simp only [chkB12_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 35, r2, r3, r4, r5]) - hH (keyL [12, 35, r2, r3, r4, r5]) +
      hV (keyT [12, 35, r2, r3, r4, r5]) - hV (keyB [12, 35, r2, r3, r4, r5]) + FzF zq [12, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_35 :
    ∀ r2, r2 < 64 → allowed (code3 12 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 35, r2, r3, r4, r5]) - hH (keyL [12, 35, r2, r3, r4, r5]) +
      hV (keyT [12, 35, r2, r3, r4, r5]) - hV (keyB [12, 35, r2, r3, r4, r5]) + FzF zq [12, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_35 = true := by decide +kernel
  simp only [chkB12_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 36, r2, r3, r4, r5]) - hH (keyL [12, 36, r2, r3, r4, r5]) +
      hV (keyT [12, 36, r2, r3, r4, r5]) - hV (keyB [12, 36, r2, r3, r4, r5]) + FzF zq [12, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_36 :
    ∀ r2, r2 < 64 → allowed (code3 12 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 36, r2, r3, r4, r5]) - hH (keyL [12, 36, r2, r3, r4, r5]) +
      hV (keyT [12, 36, r2, r3, r4, r5]) - hV (keyB [12, 36, r2, r3, r4, r5]) + FzF zq [12, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_36 = true := by decide +kernel
  simp only [chkB12_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 37, r2, r3, r4, r5]) - hH (keyL [12, 37, r2, r3, r4, r5]) +
      hV (keyT [12, 37, r2, r3, r4, r5]) - hV (keyB [12, 37, r2, r3, r4, r5]) + FzF zq [12, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_37 :
    ∀ r2, r2 < 64 → allowed (code3 12 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 37, r2, r3, r4, r5]) - hH (keyL [12, 37, r2, r3, r4, r5]) +
      hV (keyT [12, 37, r2, r3, r4, r5]) - hV (keyB [12, 37, r2, r3, r4, r5]) + FzF zq [12, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_37 = true := by decide +kernel
  simp only [chkB12_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 38, r2, r3, r4, r5]) - hH (keyL [12, 38, r2, r3, r4, r5]) +
      hV (keyT [12, 38, r2, r3, r4, r5]) - hV (keyB [12, 38, r2, r3, r4, r5]) + FzF zq [12, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_38 :
    ∀ r2, r2 < 64 → allowed (code3 12 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 38, r2, r3, r4, r5]) - hH (keyL [12, 38, r2, r3, r4, r5]) +
      hV (keyT [12, 38, r2, r3, r4, r5]) - hV (keyB [12, 38, r2, r3, r4, r5]) + FzF zq [12, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_38 = true := by decide +kernel
  simp only [chkB12_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 39, r2, r3, r4, r5]) - hH (keyL [12, 39, r2, r3, r4, r5]) +
      hV (keyT [12, 39, r2, r3, r4, r5]) - hV (keyB [12, 39, r2, r3, r4, r5]) + FzF zq [12, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_39 :
    ∀ r2, r2 < 64 → allowed (code3 12 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 39, r2, r3, r4, r5]) - hH (keyL [12, 39, r2, r3, r4, r5]) +
      hV (keyT [12, 39, r2, r3, r4, r5]) - hV (keyB [12, 39, r2, r3, r4, r5]) + FzF zq [12, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_39 = true := by decide +kernel
  simp only [chkB12_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 40, r2, r3, r4, r5]) - hH (keyL [12, 40, r2, r3, r4, r5]) +
      hV (keyT [12, 40, r2, r3, r4, r5]) - hV (keyB [12, 40, r2, r3, r4, r5]) + FzF zq [12, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_40 :
    ∀ r2, r2 < 64 → allowed (code3 12 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 40, r2, r3, r4, r5]) - hH (keyL [12, 40, r2, r3, r4, r5]) +
      hV (keyT [12, 40, r2, r3, r4, r5]) - hV (keyB [12, 40, r2, r3, r4, r5]) + FzF zq [12, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_40 = true := by decide +kernel
  simp only [chkB12_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 41, r2, r3, r4, r5]) - hH (keyL [12, 41, r2, r3, r4, r5]) +
      hV (keyT [12, 41, r2, r3, r4, r5]) - hV (keyB [12, 41, r2, r3, r4, r5]) + FzF zq [12, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_41 :
    ∀ r2, r2 < 64 → allowed (code3 12 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 41, r2, r3, r4, r5]) - hH (keyL [12, 41, r2, r3, r4, r5]) +
      hV (keyT [12, 41, r2, r3, r4, r5]) - hV (keyB [12, 41, r2, r3, r4, r5]) + FzF zq [12, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_41 = true := by decide +kernel
  simp only [chkB12_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 42, r2, r3, r4, r5]) - hH (keyL [12, 42, r2, r3, r4, r5]) +
      hV (keyT [12, 42, r2, r3, r4, r5]) - hV (keyB [12, 42, r2, r3, r4, r5]) + FzF zq [12, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_42 :
    ∀ r2, r2 < 64 → allowed (code3 12 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 42, r2, r3, r4, r5]) - hH (keyL [12, 42, r2, r3, r4, r5]) +
      hV (keyT [12, 42, r2, r3, r4, r5]) - hV (keyB [12, 42, r2, r3, r4, r5]) + FzF zq [12, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_42 = true := by decide +kernel
  simp only [chkB12_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 43, r2, r3, r4, r5]) - hH (keyL [12, 43, r2, r3, r4, r5]) +
      hV (keyT [12, 43, r2, r3, r4, r5]) - hV (keyB [12, 43, r2, r3, r4, r5]) + FzF zq [12, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_43 :
    ∀ r2, r2 < 64 → allowed (code3 12 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 43, r2, r3, r4, r5]) - hH (keyL [12, 43, r2, r3, r4, r5]) +
      hV (keyT [12, 43, r2, r3, r4, r5]) - hV (keyB [12, 43, r2, r3, r4, r5]) + FzF zq [12, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_43 = true := by decide +kernel
  simp only [chkB12_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 44, r2, r3, r4, r5]) - hH (keyL [12, 44, r2, r3, r4, r5]) +
      hV (keyT [12, 44, r2, r3, r4, r5]) - hV (keyB [12, 44, r2, r3, r4, r5]) + FzF zq [12, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_44 :
    ∀ r2, r2 < 64 → allowed (code3 12 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 44, r2, r3, r4, r5]) - hH (keyL [12, 44, r2, r3, r4, r5]) +
      hV (keyT [12, 44, r2, r3, r4, r5]) - hV (keyB [12, 44, r2, r3, r4, r5]) + FzF zq [12, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_44 = true := by decide +kernel
  simp only [chkB12_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 45, r2, r3, r4, r5]) - hH (keyL [12, 45, r2, r3, r4, r5]) +
      hV (keyT [12, 45, r2, r3, r4, r5]) - hV (keyB [12, 45, r2, r3, r4, r5]) + FzF zq [12, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_45 :
    ∀ r2, r2 < 64 → allowed (code3 12 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 45, r2, r3, r4, r5]) - hH (keyL [12, 45, r2, r3, r4, r5]) +
      hV (keyT [12, 45, r2, r3, r4, r5]) - hV (keyB [12, 45, r2, r3, r4, r5]) + FzF zq [12, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_45 = true := by decide +kernel
  simp only [chkB12_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 46, r2, r3, r4, r5]) - hH (keyL [12, 46, r2, r3, r4, r5]) +
      hV (keyT [12, 46, r2, r3, r4, r5]) - hV (keyB [12, 46, r2, r3, r4, r5]) + FzF zq [12, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_46 :
    ∀ r2, r2 < 64 → allowed (code3 12 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 46, r2, r3, r4, r5]) - hH (keyL [12, 46, r2, r3, r4, r5]) +
      hV (keyT [12, 46, r2, r3, r4, r5]) - hV (keyB [12, 46, r2, r3, r4, r5]) + FzF zq [12, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_46 = true := by decide +kernel
  simp only [chkB12_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 47, r2, r3, r4, r5]) - hH (keyL [12, 47, r2, r3, r4, r5]) +
      hV (keyT [12, 47, r2, r3, r4, r5]) - hV (keyB [12, 47, r2, r3, r4, r5]) + FzF zq [12, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_47 :
    ∀ r2, r2 < 64 → allowed (code3 12 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 47, r2, r3, r4, r5]) - hH (keyL [12, 47, r2, r3, r4, r5]) +
      hV (keyT [12, 47, r2, r3, r4, r5]) - hV (keyB [12, 47, r2, r3, r4, r5]) + FzF zq [12, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_47 = true := by decide +kernel
  simp only [chkB12_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 48, r2, r3, r4, r5]) - hH (keyL [12, 48, r2, r3, r4, r5]) +
      hV (keyT [12, 48, r2, r3, r4, r5]) - hV (keyB [12, 48, r2, r3, r4, r5]) + FzF zq [12, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_48 :
    ∀ r2, r2 < 64 → allowed (code3 12 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 48, r2, r3, r4, r5]) - hH (keyL [12, 48, r2, r3, r4, r5]) +
      hV (keyT [12, 48, r2, r3, r4, r5]) - hV (keyB [12, 48, r2, r3, r4, r5]) + FzF zq [12, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_48 = true := by decide +kernel
  simp only [chkB12_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 49, r2, r3, r4, r5]) - hH (keyL [12, 49, r2, r3, r4, r5]) +
      hV (keyT [12, 49, r2, r3, r4, r5]) - hV (keyB [12, 49, r2, r3, r4, r5]) + FzF zq [12, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_49 :
    ∀ r2, r2 < 64 → allowed (code3 12 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 49, r2, r3, r4, r5]) - hH (keyL [12, 49, r2, r3, r4, r5]) +
      hV (keyT [12, 49, r2, r3, r4, r5]) - hV (keyB [12, 49, r2, r3, r4, r5]) + FzF zq [12, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_49 = true := by decide +kernel
  simp only [chkB12_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 50, r2, r3, r4, r5]) - hH (keyL [12, 50, r2, r3, r4, r5]) +
      hV (keyT [12, 50, r2, r3, r4, r5]) - hV (keyB [12, 50, r2, r3, r4, r5]) + FzF zq [12, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_50 :
    ∀ r2, r2 < 64 → allowed (code3 12 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 50, r2, r3, r4, r5]) - hH (keyL [12, 50, r2, r3, r4, r5]) +
      hV (keyT [12, 50, r2, r3, r4, r5]) - hV (keyB [12, 50, r2, r3, r4, r5]) + FzF zq [12, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_50 = true := by decide +kernel
  simp only [chkB12_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 51, r2, r3, r4, r5]) - hH (keyL [12, 51, r2, r3, r4, r5]) +
      hV (keyT [12, 51, r2, r3, r4, r5]) - hV (keyB [12, 51, r2, r3, r4, r5]) + FzF zq [12, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_51 :
    ∀ r2, r2 < 64 → allowed (code3 12 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 51, r2, r3, r4, r5]) - hH (keyL [12, 51, r2, r3, r4, r5]) +
      hV (keyT [12, 51, r2, r3, r4, r5]) - hV (keyB [12, 51, r2, r3, r4, r5]) + FzF zq [12, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_51 = true := by decide +kernel
  simp only [chkB12_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 52, r2, r3, r4, r5]) - hH (keyL [12, 52, r2, r3, r4, r5]) +
      hV (keyT [12, 52, r2, r3, r4, r5]) - hV (keyB [12, 52, r2, r3, r4, r5]) + FzF zq [12, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_52 :
    ∀ r2, r2 < 64 → allowed (code3 12 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 52, r2, r3, r4, r5]) - hH (keyL [12, 52, r2, r3, r4, r5]) +
      hV (keyT [12, 52, r2, r3, r4, r5]) - hV (keyB [12, 52, r2, r3, r4, r5]) + FzF zq [12, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_52 = true := by decide +kernel
  simp only [chkB12_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 53, r2, r3, r4, r5]) - hH (keyL [12, 53, r2, r3, r4, r5]) +
      hV (keyT [12, 53, r2, r3, r4, r5]) - hV (keyB [12, 53, r2, r3, r4, r5]) + FzF zq [12, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_53 :
    ∀ r2, r2 < 64 → allowed (code3 12 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 53, r2, r3, r4, r5]) - hH (keyL [12, 53, r2, r3, r4, r5]) +
      hV (keyT [12, 53, r2, r3, r4, r5]) - hV (keyB [12, 53, r2, r3, r4, r5]) + FzF zq [12, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_53 = true := by decide +kernel
  simp only [chkB12_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 54, r2, r3, r4, r5]) - hH (keyL [12, 54, r2, r3, r4, r5]) +
      hV (keyT [12, 54, r2, r3, r4, r5]) - hV (keyB [12, 54, r2, r3, r4, r5]) + FzF zq [12, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_54 :
    ∀ r2, r2 < 64 → allowed (code3 12 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 54, r2, r3, r4, r5]) - hH (keyL [12, 54, r2, r3, r4, r5]) +
      hV (keyT [12, 54, r2, r3, r4, r5]) - hV (keyB [12, 54, r2, r3, r4, r5]) + FzF zq [12, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_54 = true := by decide +kernel
  simp only [chkB12_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 55, r2, r3, r4, r5]) - hH (keyL [12, 55, r2, r3, r4, r5]) +
      hV (keyT [12, 55, r2, r3, r4, r5]) - hV (keyB [12, 55, r2, r3, r4, r5]) + FzF zq [12, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_55 :
    ∀ r2, r2 < 64 → allowed (code3 12 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 55, r2, r3, r4, r5]) - hH (keyL [12, 55, r2, r3, r4, r5]) +
      hV (keyT [12, 55, r2, r3, r4, r5]) - hV (keyB [12, 55, r2, r3, r4, r5]) + FzF zq [12, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_55 = true := by decide +kernel
  simp only [chkB12_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 56, r2, r3, r4, r5]) - hH (keyL [12, 56, r2, r3, r4, r5]) +
      hV (keyT [12, 56, r2, r3, r4, r5]) - hV (keyB [12, 56, r2, r3, r4, r5]) + FzF zq [12, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_56 :
    ∀ r2, r2 < 64 → allowed (code3 12 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 56, r2, r3, r4, r5]) - hH (keyL [12, 56, r2, r3, r4, r5]) +
      hV (keyT [12, 56, r2, r3, r4, r5]) - hV (keyB [12, 56, r2, r3, r4, r5]) + FzF zq [12, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_56 = true := by decide +kernel
  simp only [chkB12_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 57, r2, r3, r4, r5]) - hH (keyL [12, 57, r2, r3, r4, r5]) +
      hV (keyT [12, 57, r2, r3, r4, r5]) - hV (keyB [12, 57, r2, r3, r4, r5]) + FzF zq [12, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_57 :
    ∀ r2, r2 < 64 → allowed (code3 12 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 57, r2, r3, r4, r5]) - hH (keyL [12, 57, r2, r3, r4, r5]) +
      hV (keyT [12, 57, r2, r3, r4, r5]) - hV (keyB [12, 57, r2, r3, r4, r5]) + FzF zq [12, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_57 = true := by decide +kernel
  simp only [chkB12_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 58, r2, r3, r4, r5]) - hH (keyL [12, 58, r2, r3, r4, r5]) +
      hV (keyT [12, 58, r2, r3, r4, r5]) - hV (keyB [12, 58, r2, r3, r4, r5]) + FzF zq [12, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_58 :
    ∀ r2, r2 < 64 → allowed (code3 12 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 58, r2, r3, r4, r5]) - hH (keyL [12, 58, r2, r3, r4, r5]) +
      hV (keyT [12, 58, r2, r3, r4, r5]) - hV (keyB [12, 58, r2, r3, r4, r5]) + FzF zq [12, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_58 = true := by decide +kernel
  simp only [chkB12_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 59, r2, r3, r4, r5]) - hH (keyL [12, 59, r2, r3, r4, r5]) +
      hV (keyT [12, 59, r2, r3, r4, r5]) - hV (keyB [12, 59, r2, r3, r4, r5]) + FzF zq [12, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_59 :
    ∀ r2, r2 < 64 → allowed (code3 12 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 59, r2, r3, r4, r5]) - hH (keyL [12, 59, r2, r3, r4, r5]) +
      hV (keyT [12, 59, r2, r3, r4, r5]) - hV (keyB [12, 59, r2, r3, r4, r5]) + FzF zq [12, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_59 = true := by decide +kernel
  simp only [chkB12_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 60, r2, r3, r4, r5]) - hH (keyL [12, 60, r2, r3, r4, r5]) +
      hV (keyT [12, 60, r2, r3, r4, r5]) - hV (keyB [12, 60, r2, r3, r4, r5]) + FzF zq [12, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_60 :
    ∀ r2, r2 < 64 → allowed (code3 12 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 60, r2, r3, r4, r5]) - hH (keyL [12, 60, r2, r3, r4, r5]) +
      hV (keyT [12, 60, r2, r3, r4, r5]) - hV (keyB [12, 60, r2, r3, r4, r5]) + FzF zq [12, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_60 = true := by decide +kernel
  simp only [chkB12_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 61, r2, r3, r4, r5]) - hH (keyL [12, 61, r2, r3, r4, r5]) +
      hV (keyT [12, 61, r2, r3, r4, r5]) - hV (keyB [12, 61, r2, r3, r4, r5]) + FzF zq [12, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_61 :
    ∀ r2, r2 < 64 → allowed (code3 12 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 61, r2, r3, r4, r5]) - hH (keyL [12, 61, r2, r3, r4, r5]) +
      hV (keyT [12, 61, r2, r3, r4, r5]) - hV (keyB [12, 61, r2, r3, r4, r5]) + FzF zq [12, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_61 = true := by decide +kernel
  simp only [chkB12_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 62, r2, r3, r4, r5]) - hH (keyL [12, 62, r2, r3, r4, r5]) +
      hV (keyT [12, 62, r2, r3, r4, r5]) - hV (keyB [12, 62, r2, r3, r4, r5]) + FzF zq [12, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_62 :
    ∀ r2, r2 < 64 → allowed (code3 12 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 62, r2, r3, r4, r5]) - hH (keyL [12, 62, r2, r3, r4, r5]) +
      hV (keyT [12, 62, r2, r3, r4, r5]) - hV (keyB [12, 62, r2, r3, r4, r5]) + FzF zq [12, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_62 = true := by decide +kernel
  simp only [chkB12_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB12_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 12 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [12, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 63, r2, r3, r4, r5]) - hH (keyL [12, 63, r2, r3, r4, r5]) +
      hV (keyT [12, 63, r2, r3, r4, r5]) - hV (keyB [12, 63, r2, r3, r4, r5]) + FzF zq [12, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk12_63 :
    ∀ r2, r2 < 64 → allowed (code3 12 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, 63, r2, r3, r4, r5]) - hH (keyL [12, 63, r2, r3, r4, r5]) +
      hV (keyT [12, 63, r2, r3, r4, r5]) - hV (keyB [12, 63, r2, r3, r4, r5]) + FzF zq [12, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB12_63 = true := by decide +kernel
  simp only [chkB12_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 12 satisfies the certificate inequality. -/
theorem chk12 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 12 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [12, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [12, r1, r2, r3, r4, r5]) - hH (keyL [12, r1, r2, r3, r4, r5]) +
      hV (keyT [12, r1, r2, r3, r4, r5]) - hV (keyB [12, r1, r2, r3, r4, r5]) + FzF zq [12, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk12_0
  · exact chk12_1
  · exact chk12_2
  · exact chk12_3
  · exact chk12_4
  · exact chk12_5
  · exact chk12_6
  · exact chk12_7
  · exact chk12_8
  · exact chk12_9
  · exact chk12_10
  · exact chk12_11
  · exact chk12_12
  · exact chk12_13
  · exact chk12_14
  · exact chk12_15
  · exact chk12_16
  · exact chk12_17
  · exact chk12_18
  · exact chk12_19
  · exact chk12_20
  · exact chk12_21
  · exact chk12_22
  · exact chk12_23
  · exact chk12_24
  · exact chk12_25
  · exact chk12_26
  · exact chk12_27
  · exact chk12_28
  · exact chk12_29
  · exact chk12_30
  · exact chk12_31
  · exact chk12_32
  · exact chk12_33
  · exact chk12_34
  · exact chk12_35
  · exact chk12_36
  · exact chk12_37
  · exact chk12_38
  · exact chk12_39
  · exact chk12_40
  · exact chk12_41
  · exact chk12_42
  · exact chk12_43
  · exact chk12_44
  · exact chk12_45
  · exact chk12_46
  · exact chk12_47
  · exact chk12_48
  · exact chk12_49
  · exact chk12_50
  · exact chk12_51
  · exact chk12_52
  · exact chk12_53
  · exact chk12_54
  · exact chk12_55
  · exact chk12_56
  · exact chk12_57
  · exact chk12_58
  · exact chk12_59
  · exact chk12_60
  · exact chk12_61
  · exact chk12_62
  · exact chk12_63

end ThinCoupled.Proto6
