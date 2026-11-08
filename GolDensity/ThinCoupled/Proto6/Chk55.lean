import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB55_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 0, r2, r3, r4, r5]) - hH (keyL [55, 0, r2, r3, r4, r5]) +
      hV (keyT [55, 0, r2, r3, r4, r5]) - hV (keyB [55, 0, r2, r3, r4, r5]) + FzF zq [55, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_0 :
    ∀ r2, r2 < 64 → allowed (code3 55 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 0, r2, r3, r4, r5]) - hH (keyL [55, 0, r2, r3, r4, r5]) +
      hV (keyT [55, 0, r2, r3, r4, r5]) - hV (keyB [55, 0, r2, r3, r4, r5]) + FzF zq [55, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_0 = true := by decide +kernel
  simp only [chkB55_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 1, r2, r3, r4, r5]) - hH (keyL [55, 1, r2, r3, r4, r5]) +
      hV (keyT [55, 1, r2, r3, r4, r5]) - hV (keyB [55, 1, r2, r3, r4, r5]) + FzF zq [55, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_1 :
    ∀ r2, r2 < 64 → allowed (code3 55 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 1, r2, r3, r4, r5]) - hH (keyL [55, 1, r2, r3, r4, r5]) +
      hV (keyT [55, 1, r2, r3, r4, r5]) - hV (keyB [55, 1, r2, r3, r4, r5]) + FzF zq [55, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_1 = true := by decide +kernel
  simp only [chkB55_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 2, r2, r3, r4, r5]) - hH (keyL [55, 2, r2, r3, r4, r5]) +
      hV (keyT [55, 2, r2, r3, r4, r5]) - hV (keyB [55, 2, r2, r3, r4, r5]) + FzF zq [55, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_2 :
    ∀ r2, r2 < 64 → allowed (code3 55 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 2, r2, r3, r4, r5]) - hH (keyL [55, 2, r2, r3, r4, r5]) +
      hV (keyT [55, 2, r2, r3, r4, r5]) - hV (keyB [55, 2, r2, r3, r4, r5]) + FzF zq [55, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_2 = true := by decide +kernel
  simp only [chkB55_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 3, r2, r3, r4, r5]) - hH (keyL [55, 3, r2, r3, r4, r5]) +
      hV (keyT [55, 3, r2, r3, r4, r5]) - hV (keyB [55, 3, r2, r3, r4, r5]) + FzF zq [55, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_3 :
    ∀ r2, r2 < 64 → allowed (code3 55 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 3, r2, r3, r4, r5]) - hH (keyL [55, 3, r2, r3, r4, r5]) +
      hV (keyT [55, 3, r2, r3, r4, r5]) - hV (keyB [55, 3, r2, r3, r4, r5]) + FzF zq [55, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_3 = true := by decide +kernel
  simp only [chkB55_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 4, r2, r3, r4, r5]) - hH (keyL [55, 4, r2, r3, r4, r5]) +
      hV (keyT [55, 4, r2, r3, r4, r5]) - hV (keyB [55, 4, r2, r3, r4, r5]) + FzF zq [55, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_4 :
    ∀ r2, r2 < 64 → allowed (code3 55 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 4, r2, r3, r4, r5]) - hH (keyL [55, 4, r2, r3, r4, r5]) +
      hV (keyT [55, 4, r2, r3, r4, r5]) - hV (keyB [55, 4, r2, r3, r4, r5]) + FzF zq [55, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_4 = true := by decide +kernel
  simp only [chkB55_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 5, r2, r3, r4, r5]) - hH (keyL [55, 5, r2, r3, r4, r5]) +
      hV (keyT [55, 5, r2, r3, r4, r5]) - hV (keyB [55, 5, r2, r3, r4, r5]) + FzF zq [55, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_5 :
    ∀ r2, r2 < 64 → allowed (code3 55 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 5, r2, r3, r4, r5]) - hH (keyL [55, 5, r2, r3, r4, r5]) +
      hV (keyT [55, 5, r2, r3, r4, r5]) - hV (keyB [55, 5, r2, r3, r4, r5]) + FzF zq [55, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_5 = true := by decide +kernel
  simp only [chkB55_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 6, r2, r3, r4, r5]) - hH (keyL [55, 6, r2, r3, r4, r5]) +
      hV (keyT [55, 6, r2, r3, r4, r5]) - hV (keyB [55, 6, r2, r3, r4, r5]) + FzF zq [55, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_6 :
    ∀ r2, r2 < 64 → allowed (code3 55 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 6, r2, r3, r4, r5]) - hH (keyL [55, 6, r2, r3, r4, r5]) +
      hV (keyT [55, 6, r2, r3, r4, r5]) - hV (keyB [55, 6, r2, r3, r4, r5]) + FzF zq [55, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_6 = true := by decide +kernel
  simp only [chkB55_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 7, r2, r3, r4, r5]) - hH (keyL [55, 7, r2, r3, r4, r5]) +
      hV (keyT [55, 7, r2, r3, r4, r5]) - hV (keyB [55, 7, r2, r3, r4, r5]) + FzF zq [55, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_7 :
    ∀ r2, r2 < 64 → allowed (code3 55 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 7, r2, r3, r4, r5]) - hH (keyL [55, 7, r2, r3, r4, r5]) +
      hV (keyT [55, 7, r2, r3, r4, r5]) - hV (keyB [55, 7, r2, r3, r4, r5]) + FzF zq [55, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_7 = true := by decide +kernel
  simp only [chkB55_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 8, r2, r3, r4, r5]) - hH (keyL [55, 8, r2, r3, r4, r5]) +
      hV (keyT [55, 8, r2, r3, r4, r5]) - hV (keyB [55, 8, r2, r3, r4, r5]) + FzF zq [55, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_8 :
    ∀ r2, r2 < 64 → allowed (code3 55 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 8, r2, r3, r4, r5]) - hH (keyL [55, 8, r2, r3, r4, r5]) +
      hV (keyT [55, 8, r2, r3, r4, r5]) - hV (keyB [55, 8, r2, r3, r4, r5]) + FzF zq [55, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_8 = true := by decide +kernel
  simp only [chkB55_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 9, r2, r3, r4, r5]) - hH (keyL [55, 9, r2, r3, r4, r5]) +
      hV (keyT [55, 9, r2, r3, r4, r5]) - hV (keyB [55, 9, r2, r3, r4, r5]) + FzF zq [55, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_9 :
    ∀ r2, r2 < 64 → allowed (code3 55 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 9, r2, r3, r4, r5]) - hH (keyL [55, 9, r2, r3, r4, r5]) +
      hV (keyT [55, 9, r2, r3, r4, r5]) - hV (keyB [55, 9, r2, r3, r4, r5]) + FzF zq [55, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_9 = true := by decide +kernel
  simp only [chkB55_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 10, r2, r3, r4, r5]) - hH (keyL [55, 10, r2, r3, r4, r5]) +
      hV (keyT [55, 10, r2, r3, r4, r5]) - hV (keyB [55, 10, r2, r3, r4, r5]) + FzF zq [55, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_10 :
    ∀ r2, r2 < 64 → allowed (code3 55 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 10, r2, r3, r4, r5]) - hH (keyL [55, 10, r2, r3, r4, r5]) +
      hV (keyT [55, 10, r2, r3, r4, r5]) - hV (keyB [55, 10, r2, r3, r4, r5]) + FzF zq [55, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_10 = true := by decide +kernel
  simp only [chkB55_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 11, r2, r3, r4, r5]) - hH (keyL [55, 11, r2, r3, r4, r5]) +
      hV (keyT [55, 11, r2, r3, r4, r5]) - hV (keyB [55, 11, r2, r3, r4, r5]) + FzF zq [55, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_11 :
    ∀ r2, r2 < 64 → allowed (code3 55 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 11, r2, r3, r4, r5]) - hH (keyL [55, 11, r2, r3, r4, r5]) +
      hV (keyT [55, 11, r2, r3, r4, r5]) - hV (keyB [55, 11, r2, r3, r4, r5]) + FzF zq [55, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_11 = true := by decide +kernel
  simp only [chkB55_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 12, r2, r3, r4, r5]) - hH (keyL [55, 12, r2, r3, r4, r5]) +
      hV (keyT [55, 12, r2, r3, r4, r5]) - hV (keyB [55, 12, r2, r3, r4, r5]) + FzF zq [55, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_12 :
    ∀ r2, r2 < 64 → allowed (code3 55 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 12, r2, r3, r4, r5]) - hH (keyL [55, 12, r2, r3, r4, r5]) +
      hV (keyT [55, 12, r2, r3, r4, r5]) - hV (keyB [55, 12, r2, r3, r4, r5]) + FzF zq [55, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_12 = true := by decide +kernel
  simp only [chkB55_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 13, r2, r3, r4, r5]) - hH (keyL [55, 13, r2, r3, r4, r5]) +
      hV (keyT [55, 13, r2, r3, r4, r5]) - hV (keyB [55, 13, r2, r3, r4, r5]) + FzF zq [55, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_13 :
    ∀ r2, r2 < 64 → allowed (code3 55 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 13, r2, r3, r4, r5]) - hH (keyL [55, 13, r2, r3, r4, r5]) +
      hV (keyT [55, 13, r2, r3, r4, r5]) - hV (keyB [55, 13, r2, r3, r4, r5]) + FzF zq [55, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_13 = true := by decide +kernel
  simp only [chkB55_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 14, r2, r3, r4, r5]) - hH (keyL [55, 14, r2, r3, r4, r5]) +
      hV (keyT [55, 14, r2, r3, r4, r5]) - hV (keyB [55, 14, r2, r3, r4, r5]) + FzF zq [55, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_14 :
    ∀ r2, r2 < 64 → allowed (code3 55 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 14, r2, r3, r4, r5]) - hH (keyL [55, 14, r2, r3, r4, r5]) +
      hV (keyT [55, 14, r2, r3, r4, r5]) - hV (keyB [55, 14, r2, r3, r4, r5]) + FzF zq [55, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_14 = true := by decide +kernel
  simp only [chkB55_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 15, r2, r3, r4, r5]) - hH (keyL [55, 15, r2, r3, r4, r5]) +
      hV (keyT [55, 15, r2, r3, r4, r5]) - hV (keyB [55, 15, r2, r3, r4, r5]) + FzF zq [55, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_15 :
    ∀ r2, r2 < 64 → allowed (code3 55 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 15, r2, r3, r4, r5]) - hH (keyL [55, 15, r2, r3, r4, r5]) +
      hV (keyT [55, 15, r2, r3, r4, r5]) - hV (keyB [55, 15, r2, r3, r4, r5]) + FzF zq [55, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_15 = true := by decide +kernel
  simp only [chkB55_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 16, r2, r3, r4, r5]) - hH (keyL [55, 16, r2, r3, r4, r5]) +
      hV (keyT [55, 16, r2, r3, r4, r5]) - hV (keyB [55, 16, r2, r3, r4, r5]) + FzF zq [55, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_16 :
    ∀ r2, r2 < 64 → allowed (code3 55 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 16, r2, r3, r4, r5]) - hH (keyL [55, 16, r2, r3, r4, r5]) +
      hV (keyT [55, 16, r2, r3, r4, r5]) - hV (keyB [55, 16, r2, r3, r4, r5]) + FzF zq [55, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_16 = true := by decide +kernel
  simp only [chkB55_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 17, r2, r3, r4, r5]) - hH (keyL [55, 17, r2, r3, r4, r5]) +
      hV (keyT [55, 17, r2, r3, r4, r5]) - hV (keyB [55, 17, r2, r3, r4, r5]) + FzF zq [55, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_17 :
    ∀ r2, r2 < 64 → allowed (code3 55 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 17, r2, r3, r4, r5]) - hH (keyL [55, 17, r2, r3, r4, r5]) +
      hV (keyT [55, 17, r2, r3, r4, r5]) - hV (keyB [55, 17, r2, r3, r4, r5]) + FzF zq [55, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_17 = true := by decide +kernel
  simp only [chkB55_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 18, r2, r3, r4, r5]) - hH (keyL [55, 18, r2, r3, r4, r5]) +
      hV (keyT [55, 18, r2, r3, r4, r5]) - hV (keyB [55, 18, r2, r3, r4, r5]) + FzF zq [55, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_18 :
    ∀ r2, r2 < 64 → allowed (code3 55 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 18, r2, r3, r4, r5]) - hH (keyL [55, 18, r2, r3, r4, r5]) +
      hV (keyT [55, 18, r2, r3, r4, r5]) - hV (keyB [55, 18, r2, r3, r4, r5]) + FzF zq [55, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_18 = true := by decide +kernel
  simp only [chkB55_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 19, r2, r3, r4, r5]) - hH (keyL [55, 19, r2, r3, r4, r5]) +
      hV (keyT [55, 19, r2, r3, r4, r5]) - hV (keyB [55, 19, r2, r3, r4, r5]) + FzF zq [55, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_19 :
    ∀ r2, r2 < 64 → allowed (code3 55 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 19, r2, r3, r4, r5]) - hH (keyL [55, 19, r2, r3, r4, r5]) +
      hV (keyT [55, 19, r2, r3, r4, r5]) - hV (keyB [55, 19, r2, r3, r4, r5]) + FzF zq [55, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_19 = true := by decide +kernel
  simp only [chkB55_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 20, r2, r3, r4, r5]) - hH (keyL [55, 20, r2, r3, r4, r5]) +
      hV (keyT [55, 20, r2, r3, r4, r5]) - hV (keyB [55, 20, r2, r3, r4, r5]) + FzF zq [55, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_20 :
    ∀ r2, r2 < 64 → allowed (code3 55 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 20, r2, r3, r4, r5]) - hH (keyL [55, 20, r2, r3, r4, r5]) +
      hV (keyT [55, 20, r2, r3, r4, r5]) - hV (keyB [55, 20, r2, r3, r4, r5]) + FzF zq [55, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_20 = true := by decide +kernel
  simp only [chkB55_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 21, r2, r3, r4, r5]) - hH (keyL [55, 21, r2, r3, r4, r5]) +
      hV (keyT [55, 21, r2, r3, r4, r5]) - hV (keyB [55, 21, r2, r3, r4, r5]) + FzF zq [55, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_21 :
    ∀ r2, r2 < 64 → allowed (code3 55 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 21, r2, r3, r4, r5]) - hH (keyL [55, 21, r2, r3, r4, r5]) +
      hV (keyT [55, 21, r2, r3, r4, r5]) - hV (keyB [55, 21, r2, r3, r4, r5]) + FzF zq [55, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_21 = true := by decide +kernel
  simp only [chkB55_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 22, r2, r3, r4, r5]) - hH (keyL [55, 22, r2, r3, r4, r5]) +
      hV (keyT [55, 22, r2, r3, r4, r5]) - hV (keyB [55, 22, r2, r3, r4, r5]) + FzF zq [55, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_22 :
    ∀ r2, r2 < 64 → allowed (code3 55 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 22, r2, r3, r4, r5]) - hH (keyL [55, 22, r2, r3, r4, r5]) +
      hV (keyT [55, 22, r2, r3, r4, r5]) - hV (keyB [55, 22, r2, r3, r4, r5]) + FzF zq [55, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_22 = true := by decide +kernel
  simp only [chkB55_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 23, r2, r3, r4, r5]) - hH (keyL [55, 23, r2, r3, r4, r5]) +
      hV (keyT [55, 23, r2, r3, r4, r5]) - hV (keyB [55, 23, r2, r3, r4, r5]) + FzF zq [55, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_23 :
    ∀ r2, r2 < 64 → allowed (code3 55 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 23, r2, r3, r4, r5]) - hH (keyL [55, 23, r2, r3, r4, r5]) +
      hV (keyT [55, 23, r2, r3, r4, r5]) - hV (keyB [55, 23, r2, r3, r4, r5]) + FzF zq [55, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_23 = true := by decide +kernel
  simp only [chkB55_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 24, r2, r3, r4, r5]) - hH (keyL [55, 24, r2, r3, r4, r5]) +
      hV (keyT [55, 24, r2, r3, r4, r5]) - hV (keyB [55, 24, r2, r3, r4, r5]) + FzF zq [55, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_24 :
    ∀ r2, r2 < 64 → allowed (code3 55 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 24, r2, r3, r4, r5]) - hH (keyL [55, 24, r2, r3, r4, r5]) +
      hV (keyT [55, 24, r2, r3, r4, r5]) - hV (keyB [55, 24, r2, r3, r4, r5]) + FzF zq [55, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_24 = true := by decide +kernel
  simp only [chkB55_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 25, r2, r3, r4, r5]) - hH (keyL [55, 25, r2, r3, r4, r5]) +
      hV (keyT [55, 25, r2, r3, r4, r5]) - hV (keyB [55, 25, r2, r3, r4, r5]) + FzF zq [55, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_25 :
    ∀ r2, r2 < 64 → allowed (code3 55 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 25, r2, r3, r4, r5]) - hH (keyL [55, 25, r2, r3, r4, r5]) +
      hV (keyT [55, 25, r2, r3, r4, r5]) - hV (keyB [55, 25, r2, r3, r4, r5]) + FzF zq [55, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_25 = true := by decide +kernel
  simp only [chkB55_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 26, r2, r3, r4, r5]) - hH (keyL [55, 26, r2, r3, r4, r5]) +
      hV (keyT [55, 26, r2, r3, r4, r5]) - hV (keyB [55, 26, r2, r3, r4, r5]) + FzF zq [55, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_26 :
    ∀ r2, r2 < 64 → allowed (code3 55 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 26, r2, r3, r4, r5]) - hH (keyL [55, 26, r2, r3, r4, r5]) +
      hV (keyT [55, 26, r2, r3, r4, r5]) - hV (keyB [55, 26, r2, r3, r4, r5]) + FzF zq [55, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_26 = true := by decide +kernel
  simp only [chkB55_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 27, r2, r3, r4, r5]) - hH (keyL [55, 27, r2, r3, r4, r5]) +
      hV (keyT [55, 27, r2, r3, r4, r5]) - hV (keyB [55, 27, r2, r3, r4, r5]) + FzF zq [55, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_27 :
    ∀ r2, r2 < 64 → allowed (code3 55 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 27, r2, r3, r4, r5]) - hH (keyL [55, 27, r2, r3, r4, r5]) +
      hV (keyT [55, 27, r2, r3, r4, r5]) - hV (keyB [55, 27, r2, r3, r4, r5]) + FzF zq [55, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_27 = true := by decide +kernel
  simp only [chkB55_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 28, r2, r3, r4, r5]) - hH (keyL [55, 28, r2, r3, r4, r5]) +
      hV (keyT [55, 28, r2, r3, r4, r5]) - hV (keyB [55, 28, r2, r3, r4, r5]) + FzF zq [55, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_28 :
    ∀ r2, r2 < 64 → allowed (code3 55 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 28, r2, r3, r4, r5]) - hH (keyL [55, 28, r2, r3, r4, r5]) +
      hV (keyT [55, 28, r2, r3, r4, r5]) - hV (keyB [55, 28, r2, r3, r4, r5]) + FzF zq [55, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_28 = true := by decide +kernel
  simp only [chkB55_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 29, r2, r3, r4, r5]) - hH (keyL [55, 29, r2, r3, r4, r5]) +
      hV (keyT [55, 29, r2, r3, r4, r5]) - hV (keyB [55, 29, r2, r3, r4, r5]) + FzF zq [55, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_29 :
    ∀ r2, r2 < 64 → allowed (code3 55 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 29, r2, r3, r4, r5]) - hH (keyL [55, 29, r2, r3, r4, r5]) +
      hV (keyT [55, 29, r2, r3, r4, r5]) - hV (keyB [55, 29, r2, r3, r4, r5]) + FzF zq [55, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_29 = true := by decide +kernel
  simp only [chkB55_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 30, r2, r3, r4, r5]) - hH (keyL [55, 30, r2, r3, r4, r5]) +
      hV (keyT [55, 30, r2, r3, r4, r5]) - hV (keyB [55, 30, r2, r3, r4, r5]) + FzF zq [55, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_30 :
    ∀ r2, r2 < 64 → allowed (code3 55 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 30, r2, r3, r4, r5]) - hH (keyL [55, 30, r2, r3, r4, r5]) +
      hV (keyT [55, 30, r2, r3, r4, r5]) - hV (keyB [55, 30, r2, r3, r4, r5]) + FzF zq [55, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_30 = true := by decide +kernel
  simp only [chkB55_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 31, r2, r3, r4, r5]) - hH (keyL [55, 31, r2, r3, r4, r5]) +
      hV (keyT [55, 31, r2, r3, r4, r5]) - hV (keyB [55, 31, r2, r3, r4, r5]) + FzF zq [55, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_31 :
    ∀ r2, r2 < 64 → allowed (code3 55 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 31, r2, r3, r4, r5]) - hH (keyL [55, 31, r2, r3, r4, r5]) +
      hV (keyT [55, 31, r2, r3, r4, r5]) - hV (keyB [55, 31, r2, r3, r4, r5]) + FzF zq [55, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_31 = true := by decide +kernel
  simp only [chkB55_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 32, r2, r3, r4, r5]) - hH (keyL [55, 32, r2, r3, r4, r5]) +
      hV (keyT [55, 32, r2, r3, r4, r5]) - hV (keyB [55, 32, r2, r3, r4, r5]) + FzF zq [55, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_32 :
    ∀ r2, r2 < 64 → allowed (code3 55 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 32, r2, r3, r4, r5]) - hH (keyL [55, 32, r2, r3, r4, r5]) +
      hV (keyT [55, 32, r2, r3, r4, r5]) - hV (keyB [55, 32, r2, r3, r4, r5]) + FzF zq [55, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_32 = true := by decide +kernel
  simp only [chkB55_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 33, r2, r3, r4, r5]) - hH (keyL [55, 33, r2, r3, r4, r5]) +
      hV (keyT [55, 33, r2, r3, r4, r5]) - hV (keyB [55, 33, r2, r3, r4, r5]) + FzF zq [55, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_33 :
    ∀ r2, r2 < 64 → allowed (code3 55 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 33, r2, r3, r4, r5]) - hH (keyL [55, 33, r2, r3, r4, r5]) +
      hV (keyT [55, 33, r2, r3, r4, r5]) - hV (keyB [55, 33, r2, r3, r4, r5]) + FzF zq [55, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_33 = true := by decide +kernel
  simp only [chkB55_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 34, r2, r3, r4, r5]) - hH (keyL [55, 34, r2, r3, r4, r5]) +
      hV (keyT [55, 34, r2, r3, r4, r5]) - hV (keyB [55, 34, r2, r3, r4, r5]) + FzF zq [55, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_34 :
    ∀ r2, r2 < 64 → allowed (code3 55 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 34, r2, r3, r4, r5]) - hH (keyL [55, 34, r2, r3, r4, r5]) +
      hV (keyT [55, 34, r2, r3, r4, r5]) - hV (keyB [55, 34, r2, r3, r4, r5]) + FzF zq [55, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_34 = true := by decide +kernel
  simp only [chkB55_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 35, r2, r3, r4, r5]) - hH (keyL [55, 35, r2, r3, r4, r5]) +
      hV (keyT [55, 35, r2, r3, r4, r5]) - hV (keyB [55, 35, r2, r3, r4, r5]) + FzF zq [55, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_35 :
    ∀ r2, r2 < 64 → allowed (code3 55 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 35, r2, r3, r4, r5]) - hH (keyL [55, 35, r2, r3, r4, r5]) +
      hV (keyT [55, 35, r2, r3, r4, r5]) - hV (keyB [55, 35, r2, r3, r4, r5]) + FzF zq [55, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_35 = true := by decide +kernel
  simp only [chkB55_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 36, r2, r3, r4, r5]) - hH (keyL [55, 36, r2, r3, r4, r5]) +
      hV (keyT [55, 36, r2, r3, r4, r5]) - hV (keyB [55, 36, r2, r3, r4, r5]) + FzF zq [55, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_36 :
    ∀ r2, r2 < 64 → allowed (code3 55 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 36, r2, r3, r4, r5]) - hH (keyL [55, 36, r2, r3, r4, r5]) +
      hV (keyT [55, 36, r2, r3, r4, r5]) - hV (keyB [55, 36, r2, r3, r4, r5]) + FzF zq [55, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_36 = true := by decide +kernel
  simp only [chkB55_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 37, r2, r3, r4, r5]) - hH (keyL [55, 37, r2, r3, r4, r5]) +
      hV (keyT [55, 37, r2, r3, r4, r5]) - hV (keyB [55, 37, r2, r3, r4, r5]) + FzF zq [55, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_37 :
    ∀ r2, r2 < 64 → allowed (code3 55 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 37, r2, r3, r4, r5]) - hH (keyL [55, 37, r2, r3, r4, r5]) +
      hV (keyT [55, 37, r2, r3, r4, r5]) - hV (keyB [55, 37, r2, r3, r4, r5]) + FzF zq [55, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_37 = true := by decide +kernel
  simp only [chkB55_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 38, r2, r3, r4, r5]) - hH (keyL [55, 38, r2, r3, r4, r5]) +
      hV (keyT [55, 38, r2, r3, r4, r5]) - hV (keyB [55, 38, r2, r3, r4, r5]) + FzF zq [55, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_38 :
    ∀ r2, r2 < 64 → allowed (code3 55 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 38, r2, r3, r4, r5]) - hH (keyL [55, 38, r2, r3, r4, r5]) +
      hV (keyT [55, 38, r2, r3, r4, r5]) - hV (keyB [55, 38, r2, r3, r4, r5]) + FzF zq [55, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_38 = true := by decide +kernel
  simp only [chkB55_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 39, r2, r3, r4, r5]) - hH (keyL [55, 39, r2, r3, r4, r5]) +
      hV (keyT [55, 39, r2, r3, r4, r5]) - hV (keyB [55, 39, r2, r3, r4, r5]) + FzF zq [55, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_39 :
    ∀ r2, r2 < 64 → allowed (code3 55 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 39, r2, r3, r4, r5]) - hH (keyL [55, 39, r2, r3, r4, r5]) +
      hV (keyT [55, 39, r2, r3, r4, r5]) - hV (keyB [55, 39, r2, r3, r4, r5]) + FzF zq [55, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_39 = true := by decide +kernel
  simp only [chkB55_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 40, r2, r3, r4, r5]) - hH (keyL [55, 40, r2, r3, r4, r5]) +
      hV (keyT [55, 40, r2, r3, r4, r5]) - hV (keyB [55, 40, r2, r3, r4, r5]) + FzF zq [55, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_40 :
    ∀ r2, r2 < 64 → allowed (code3 55 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 40, r2, r3, r4, r5]) - hH (keyL [55, 40, r2, r3, r4, r5]) +
      hV (keyT [55, 40, r2, r3, r4, r5]) - hV (keyB [55, 40, r2, r3, r4, r5]) + FzF zq [55, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_40 = true := by decide +kernel
  simp only [chkB55_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 41, r2, r3, r4, r5]) - hH (keyL [55, 41, r2, r3, r4, r5]) +
      hV (keyT [55, 41, r2, r3, r4, r5]) - hV (keyB [55, 41, r2, r3, r4, r5]) + FzF zq [55, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_41 :
    ∀ r2, r2 < 64 → allowed (code3 55 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 41, r2, r3, r4, r5]) - hH (keyL [55, 41, r2, r3, r4, r5]) +
      hV (keyT [55, 41, r2, r3, r4, r5]) - hV (keyB [55, 41, r2, r3, r4, r5]) + FzF zq [55, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_41 = true := by decide +kernel
  simp only [chkB55_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 42, r2, r3, r4, r5]) - hH (keyL [55, 42, r2, r3, r4, r5]) +
      hV (keyT [55, 42, r2, r3, r4, r5]) - hV (keyB [55, 42, r2, r3, r4, r5]) + FzF zq [55, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_42 :
    ∀ r2, r2 < 64 → allowed (code3 55 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 42, r2, r3, r4, r5]) - hH (keyL [55, 42, r2, r3, r4, r5]) +
      hV (keyT [55, 42, r2, r3, r4, r5]) - hV (keyB [55, 42, r2, r3, r4, r5]) + FzF zq [55, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_42 = true := by decide +kernel
  simp only [chkB55_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 43, r2, r3, r4, r5]) - hH (keyL [55, 43, r2, r3, r4, r5]) +
      hV (keyT [55, 43, r2, r3, r4, r5]) - hV (keyB [55, 43, r2, r3, r4, r5]) + FzF zq [55, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_43 :
    ∀ r2, r2 < 64 → allowed (code3 55 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 43, r2, r3, r4, r5]) - hH (keyL [55, 43, r2, r3, r4, r5]) +
      hV (keyT [55, 43, r2, r3, r4, r5]) - hV (keyB [55, 43, r2, r3, r4, r5]) + FzF zq [55, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_43 = true := by decide +kernel
  simp only [chkB55_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 44, r2, r3, r4, r5]) - hH (keyL [55, 44, r2, r3, r4, r5]) +
      hV (keyT [55, 44, r2, r3, r4, r5]) - hV (keyB [55, 44, r2, r3, r4, r5]) + FzF zq [55, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_44 :
    ∀ r2, r2 < 64 → allowed (code3 55 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 44, r2, r3, r4, r5]) - hH (keyL [55, 44, r2, r3, r4, r5]) +
      hV (keyT [55, 44, r2, r3, r4, r5]) - hV (keyB [55, 44, r2, r3, r4, r5]) + FzF zq [55, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_44 = true := by decide +kernel
  simp only [chkB55_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 45, r2, r3, r4, r5]) - hH (keyL [55, 45, r2, r3, r4, r5]) +
      hV (keyT [55, 45, r2, r3, r4, r5]) - hV (keyB [55, 45, r2, r3, r4, r5]) + FzF zq [55, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_45 :
    ∀ r2, r2 < 64 → allowed (code3 55 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 45, r2, r3, r4, r5]) - hH (keyL [55, 45, r2, r3, r4, r5]) +
      hV (keyT [55, 45, r2, r3, r4, r5]) - hV (keyB [55, 45, r2, r3, r4, r5]) + FzF zq [55, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_45 = true := by decide +kernel
  simp only [chkB55_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 46, r2, r3, r4, r5]) - hH (keyL [55, 46, r2, r3, r4, r5]) +
      hV (keyT [55, 46, r2, r3, r4, r5]) - hV (keyB [55, 46, r2, r3, r4, r5]) + FzF zq [55, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_46 :
    ∀ r2, r2 < 64 → allowed (code3 55 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 46, r2, r3, r4, r5]) - hH (keyL [55, 46, r2, r3, r4, r5]) +
      hV (keyT [55, 46, r2, r3, r4, r5]) - hV (keyB [55, 46, r2, r3, r4, r5]) + FzF zq [55, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_46 = true := by decide +kernel
  simp only [chkB55_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 47, r2, r3, r4, r5]) - hH (keyL [55, 47, r2, r3, r4, r5]) +
      hV (keyT [55, 47, r2, r3, r4, r5]) - hV (keyB [55, 47, r2, r3, r4, r5]) + FzF zq [55, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_47 :
    ∀ r2, r2 < 64 → allowed (code3 55 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 47, r2, r3, r4, r5]) - hH (keyL [55, 47, r2, r3, r4, r5]) +
      hV (keyT [55, 47, r2, r3, r4, r5]) - hV (keyB [55, 47, r2, r3, r4, r5]) + FzF zq [55, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_47 = true := by decide +kernel
  simp only [chkB55_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 48, r2, r3, r4, r5]) - hH (keyL [55, 48, r2, r3, r4, r5]) +
      hV (keyT [55, 48, r2, r3, r4, r5]) - hV (keyB [55, 48, r2, r3, r4, r5]) + FzF zq [55, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_48 :
    ∀ r2, r2 < 64 → allowed (code3 55 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 48, r2, r3, r4, r5]) - hH (keyL [55, 48, r2, r3, r4, r5]) +
      hV (keyT [55, 48, r2, r3, r4, r5]) - hV (keyB [55, 48, r2, r3, r4, r5]) + FzF zq [55, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_48 = true := by decide +kernel
  simp only [chkB55_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 49, r2, r3, r4, r5]) - hH (keyL [55, 49, r2, r3, r4, r5]) +
      hV (keyT [55, 49, r2, r3, r4, r5]) - hV (keyB [55, 49, r2, r3, r4, r5]) + FzF zq [55, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_49 :
    ∀ r2, r2 < 64 → allowed (code3 55 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 49, r2, r3, r4, r5]) - hH (keyL [55, 49, r2, r3, r4, r5]) +
      hV (keyT [55, 49, r2, r3, r4, r5]) - hV (keyB [55, 49, r2, r3, r4, r5]) + FzF zq [55, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_49 = true := by decide +kernel
  simp only [chkB55_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 50, r2, r3, r4, r5]) - hH (keyL [55, 50, r2, r3, r4, r5]) +
      hV (keyT [55, 50, r2, r3, r4, r5]) - hV (keyB [55, 50, r2, r3, r4, r5]) + FzF zq [55, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_50 :
    ∀ r2, r2 < 64 → allowed (code3 55 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 50, r2, r3, r4, r5]) - hH (keyL [55, 50, r2, r3, r4, r5]) +
      hV (keyT [55, 50, r2, r3, r4, r5]) - hV (keyB [55, 50, r2, r3, r4, r5]) + FzF zq [55, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_50 = true := by decide +kernel
  simp only [chkB55_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 51, r2, r3, r4, r5]) - hH (keyL [55, 51, r2, r3, r4, r5]) +
      hV (keyT [55, 51, r2, r3, r4, r5]) - hV (keyB [55, 51, r2, r3, r4, r5]) + FzF zq [55, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_51 :
    ∀ r2, r2 < 64 → allowed (code3 55 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 51, r2, r3, r4, r5]) - hH (keyL [55, 51, r2, r3, r4, r5]) +
      hV (keyT [55, 51, r2, r3, r4, r5]) - hV (keyB [55, 51, r2, r3, r4, r5]) + FzF zq [55, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_51 = true := by decide +kernel
  simp only [chkB55_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 52, r2, r3, r4, r5]) - hH (keyL [55, 52, r2, r3, r4, r5]) +
      hV (keyT [55, 52, r2, r3, r4, r5]) - hV (keyB [55, 52, r2, r3, r4, r5]) + FzF zq [55, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_52 :
    ∀ r2, r2 < 64 → allowed (code3 55 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 52, r2, r3, r4, r5]) - hH (keyL [55, 52, r2, r3, r4, r5]) +
      hV (keyT [55, 52, r2, r3, r4, r5]) - hV (keyB [55, 52, r2, r3, r4, r5]) + FzF zq [55, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_52 = true := by decide +kernel
  simp only [chkB55_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 53, r2, r3, r4, r5]) - hH (keyL [55, 53, r2, r3, r4, r5]) +
      hV (keyT [55, 53, r2, r3, r4, r5]) - hV (keyB [55, 53, r2, r3, r4, r5]) + FzF zq [55, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_53 :
    ∀ r2, r2 < 64 → allowed (code3 55 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 53, r2, r3, r4, r5]) - hH (keyL [55, 53, r2, r3, r4, r5]) +
      hV (keyT [55, 53, r2, r3, r4, r5]) - hV (keyB [55, 53, r2, r3, r4, r5]) + FzF zq [55, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_53 = true := by decide +kernel
  simp only [chkB55_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 54, r2, r3, r4, r5]) - hH (keyL [55, 54, r2, r3, r4, r5]) +
      hV (keyT [55, 54, r2, r3, r4, r5]) - hV (keyB [55, 54, r2, r3, r4, r5]) + FzF zq [55, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_54 :
    ∀ r2, r2 < 64 → allowed (code3 55 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 54, r2, r3, r4, r5]) - hH (keyL [55, 54, r2, r3, r4, r5]) +
      hV (keyT [55, 54, r2, r3, r4, r5]) - hV (keyB [55, 54, r2, r3, r4, r5]) + FzF zq [55, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_54 = true := by decide +kernel
  simp only [chkB55_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 55, r2, r3, r4, r5]) - hH (keyL [55, 55, r2, r3, r4, r5]) +
      hV (keyT [55, 55, r2, r3, r4, r5]) - hV (keyB [55, 55, r2, r3, r4, r5]) + FzF zq [55, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_55 :
    ∀ r2, r2 < 64 → allowed (code3 55 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 55, r2, r3, r4, r5]) - hH (keyL [55, 55, r2, r3, r4, r5]) +
      hV (keyT [55, 55, r2, r3, r4, r5]) - hV (keyB [55, 55, r2, r3, r4, r5]) + FzF zq [55, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_55 = true := by decide +kernel
  simp only [chkB55_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 56, r2, r3, r4, r5]) - hH (keyL [55, 56, r2, r3, r4, r5]) +
      hV (keyT [55, 56, r2, r3, r4, r5]) - hV (keyB [55, 56, r2, r3, r4, r5]) + FzF zq [55, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_56 :
    ∀ r2, r2 < 64 → allowed (code3 55 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 56, r2, r3, r4, r5]) - hH (keyL [55, 56, r2, r3, r4, r5]) +
      hV (keyT [55, 56, r2, r3, r4, r5]) - hV (keyB [55, 56, r2, r3, r4, r5]) + FzF zq [55, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_56 = true := by decide +kernel
  simp only [chkB55_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 57, r2, r3, r4, r5]) - hH (keyL [55, 57, r2, r3, r4, r5]) +
      hV (keyT [55, 57, r2, r3, r4, r5]) - hV (keyB [55, 57, r2, r3, r4, r5]) + FzF zq [55, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_57 :
    ∀ r2, r2 < 64 → allowed (code3 55 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 57, r2, r3, r4, r5]) - hH (keyL [55, 57, r2, r3, r4, r5]) +
      hV (keyT [55, 57, r2, r3, r4, r5]) - hV (keyB [55, 57, r2, r3, r4, r5]) + FzF zq [55, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_57 = true := by decide +kernel
  simp only [chkB55_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 58, r2, r3, r4, r5]) - hH (keyL [55, 58, r2, r3, r4, r5]) +
      hV (keyT [55, 58, r2, r3, r4, r5]) - hV (keyB [55, 58, r2, r3, r4, r5]) + FzF zq [55, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_58 :
    ∀ r2, r2 < 64 → allowed (code3 55 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 58, r2, r3, r4, r5]) - hH (keyL [55, 58, r2, r3, r4, r5]) +
      hV (keyT [55, 58, r2, r3, r4, r5]) - hV (keyB [55, 58, r2, r3, r4, r5]) + FzF zq [55, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_58 = true := by decide +kernel
  simp only [chkB55_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 59, r2, r3, r4, r5]) - hH (keyL [55, 59, r2, r3, r4, r5]) +
      hV (keyT [55, 59, r2, r3, r4, r5]) - hV (keyB [55, 59, r2, r3, r4, r5]) + FzF zq [55, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_59 :
    ∀ r2, r2 < 64 → allowed (code3 55 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 59, r2, r3, r4, r5]) - hH (keyL [55, 59, r2, r3, r4, r5]) +
      hV (keyT [55, 59, r2, r3, r4, r5]) - hV (keyB [55, 59, r2, r3, r4, r5]) + FzF zq [55, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_59 = true := by decide +kernel
  simp only [chkB55_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 60, r2, r3, r4, r5]) - hH (keyL [55, 60, r2, r3, r4, r5]) +
      hV (keyT [55, 60, r2, r3, r4, r5]) - hV (keyB [55, 60, r2, r3, r4, r5]) + FzF zq [55, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_60 :
    ∀ r2, r2 < 64 → allowed (code3 55 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 60, r2, r3, r4, r5]) - hH (keyL [55, 60, r2, r3, r4, r5]) +
      hV (keyT [55, 60, r2, r3, r4, r5]) - hV (keyB [55, 60, r2, r3, r4, r5]) + FzF zq [55, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_60 = true := by decide +kernel
  simp only [chkB55_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 61, r2, r3, r4, r5]) - hH (keyL [55, 61, r2, r3, r4, r5]) +
      hV (keyT [55, 61, r2, r3, r4, r5]) - hV (keyB [55, 61, r2, r3, r4, r5]) + FzF zq [55, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_61 :
    ∀ r2, r2 < 64 → allowed (code3 55 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 61, r2, r3, r4, r5]) - hH (keyL [55, 61, r2, r3, r4, r5]) +
      hV (keyT [55, 61, r2, r3, r4, r5]) - hV (keyB [55, 61, r2, r3, r4, r5]) + FzF zq [55, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_61 = true := by decide +kernel
  simp only [chkB55_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 62, r2, r3, r4, r5]) - hH (keyL [55, 62, r2, r3, r4, r5]) +
      hV (keyT [55, 62, r2, r3, r4, r5]) - hV (keyB [55, 62, r2, r3, r4, r5]) + FzF zq [55, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_62 :
    ∀ r2, r2 < 64 → allowed (code3 55 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 62, r2, r3, r4, r5]) - hH (keyL [55, 62, r2, r3, r4, r5]) +
      hV (keyT [55, 62, r2, r3, r4, r5]) - hV (keyB [55, 62, r2, r3, r4, r5]) + FzF zq [55, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_62 = true := by decide +kernel
  simp only [chkB55_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB55_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 55 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [55, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 63, r2, r3, r4, r5]) - hH (keyL [55, 63, r2, r3, r4, r5]) +
      hV (keyT [55, 63, r2, r3, r4, r5]) - hV (keyB [55, 63, r2, r3, r4, r5]) + FzF zq [55, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk55_63 :
    ∀ r2, r2 < 64 → allowed (code3 55 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, 63, r2, r3, r4, r5]) - hH (keyL [55, 63, r2, r3, r4, r5]) +
      hV (keyT [55, 63, r2, r3, r4, r5]) - hV (keyB [55, 63, r2, r3, r4, r5]) + FzF zq [55, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB55_63 = true := by decide +kernel
  simp only [chkB55_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 55 satisfies the certificate inequality. -/
theorem chk55 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 55 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [55, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [55, r1, r2, r3, r4, r5]) - hH (keyL [55, r1, r2, r3, r4, r5]) +
      hV (keyT [55, r1, r2, r3, r4, r5]) - hV (keyB [55, r1, r2, r3, r4, r5]) + FzF zq [55, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk55_0
  · exact chk55_1
  · exact chk55_2
  · exact chk55_3
  · exact chk55_4
  · exact chk55_5
  · exact chk55_6
  · exact chk55_7
  · exact chk55_8
  · exact chk55_9
  · exact chk55_10
  · exact chk55_11
  · exact chk55_12
  · exact chk55_13
  · exact chk55_14
  · exact chk55_15
  · exact chk55_16
  · exact chk55_17
  · exact chk55_18
  · exact chk55_19
  · exact chk55_20
  · exact chk55_21
  · exact chk55_22
  · exact chk55_23
  · exact chk55_24
  · exact chk55_25
  · exact chk55_26
  · exact chk55_27
  · exact chk55_28
  · exact chk55_29
  · exact chk55_30
  · exact chk55_31
  · exact chk55_32
  · exact chk55_33
  · exact chk55_34
  · exact chk55_35
  · exact chk55_36
  · exact chk55_37
  · exact chk55_38
  · exact chk55_39
  · exact chk55_40
  · exact chk55_41
  · exact chk55_42
  · exact chk55_43
  · exact chk55_44
  · exact chk55_45
  · exact chk55_46
  · exact chk55_47
  · exact chk55_48
  · exact chk55_49
  · exact chk55_50
  · exact chk55_51
  · exact chk55_52
  · exact chk55_53
  · exact chk55_54
  · exact chk55_55
  · exact chk55_56
  · exact chk55_57
  · exact chk55_58
  · exact chk55_59
  · exact chk55_60
  · exact chk55_61
  · exact chk55_62
  · exact chk55_63

end ThinCoupled.Proto6
