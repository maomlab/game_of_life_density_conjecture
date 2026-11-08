import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB36_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 0, r2, r3, r4, r5]) - hH (keyL [36, 0, r2, r3, r4, r5]) +
      hV (keyT [36, 0, r2, r3, r4, r5]) - hV (keyB [36, 0, r2, r3, r4, r5]) + FzF zq [36, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_0 :
    ∀ r2, r2 < 64 → allowed (code3 36 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 0, r2, r3, r4, r5]) - hH (keyL [36, 0, r2, r3, r4, r5]) +
      hV (keyT [36, 0, r2, r3, r4, r5]) - hV (keyB [36, 0, r2, r3, r4, r5]) + FzF zq [36, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_0 = true := by decide +kernel
  simp only [chkB36_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 1, r2, r3, r4, r5]) - hH (keyL [36, 1, r2, r3, r4, r5]) +
      hV (keyT [36, 1, r2, r3, r4, r5]) - hV (keyB [36, 1, r2, r3, r4, r5]) + FzF zq [36, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_1 :
    ∀ r2, r2 < 64 → allowed (code3 36 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 1, r2, r3, r4, r5]) - hH (keyL [36, 1, r2, r3, r4, r5]) +
      hV (keyT [36, 1, r2, r3, r4, r5]) - hV (keyB [36, 1, r2, r3, r4, r5]) + FzF zq [36, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_1 = true := by decide +kernel
  simp only [chkB36_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 2, r2, r3, r4, r5]) - hH (keyL [36, 2, r2, r3, r4, r5]) +
      hV (keyT [36, 2, r2, r3, r4, r5]) - hV (keyB [36, 2, r2, r3, r4, r5]) + FzF zq [36, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_2 :
    ∀ r2, r2 < 64 → allowed (code3 36 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 2, r2, r3, r4, r5]) - hH (keyL [36, 2, r2, r3, r4, r5]) +
      hV (keyT [36, 2, r2, r3, r4, r5]) - hV (keyB [36, 2, r2, r3, r4, r5]) + FzF zq [36, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_2 = true := by decide +kernel
  simp only [chkB36_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 3, r2, r3, r4, r5]) - hH (keyL [36, 3, r2, r3, r4, r5]) +
      hV (keyT [36, 3, r2, r3, r4, r5]) - hV (keyB [36, 3, r2, r3, r4, r5]) + FzF zq [36, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_3 :
    ∀ r2, r2 < 64 → allowed (code3 36 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 3, r2, r3, r4, r5]) - hH (keyL [36, 3, r2, r3, r4, r5]) +
      hV (keyT [36, 3, r2, r3, r4, r5]) - hV (keyB [36, 3, r2, r3, r4, r5]) + FzF zq [36, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_3 = true := by decide +kernel
  simp only [chkB36_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 4, r2, r3, r4, r5]) - hH (keyL [36, 4, r2, r3, r4, r5]) +
      hV (keyT [36, 4, r2, r3, r4, r5]) - hV (keyB [36, 4, r2, r3, r4, r5]) + FzF zq [36, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_4 :
    ∀ r2, r2 < 64 → allowed (code3 36 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 4, r2, r3, r4, r5]) - hH (keyL [36, 4, r2, r3, r4, r5]) +
      hV (keyT [36, 4, r2, r3, r4, r5]) - hV (keyB [36, 4, r2, r3, r4, r5]) + FzF zq [36, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_4 = true := by decide +kernel
  simp only [chkB36_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 5, r2, r3, r4, r5]) - hH (keyL [36, 5, r2, r3, r4, r5]) +
      hV (keyT [36, 5, r2, r3, r4, r5]) - hV (keyB [36, 5, r2, r3, r4, r5]) + FzF zq [36, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_5 :
    ∀ r2, r2 < 64 → allowed (code3 36 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 5, r2, r3, r4, r5]) - hH (keyL [36, 5, r2, r3, r4, r5]) +
      hV (keyT [36, 5, r2, r3, r4, r5]) - hV (keyB [36, 5, r2, r3, r4, r5]) + FzF zq [36, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_5 = true := by decide +kernel
  simp only [chkB36_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 6, r2, r3, r4, r5]) - hH (keyL [36, 6, r2, r3, r4, r5]) +
      hV (keyT [36, 6, r2, r3, r4, r5]) - hV (keyB [36, 6, r2, r3, r4, r5]) + FzF zq [36, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_6 :
    ∀ r2, r2 < 64 → allowed (code3 36 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 6, r2, r3, r4, r5]) - hH (keyL [36, 6, r2, r3, r4, r5]) +
      hV (keyT [36, 6, r2, r3, r4, r5]) - hV (keyB [36, 6, r2, r3, r4, r5]) + FzF zq [36, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_6 = true := by decide +kernel
  simp only [chkB36_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 7, r2, r3, r4, r5]) - hH (keyL [36, 7, r2, r3, r4, r5]) +
      hV (keyT [36, 7, r2, r3, r4, r5]) - hV (keyB [36, 7, r2, r3, r4, r5]) + FzF zq [36, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_7 :
    ∀ r2, r2 < 64 → allowed (code3 36 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 7, r2, r3, r4, r5]) - hH (keyL [36, 7, r2, r3, r4, r5]) +
      hV (keyT [36, 7, r2, r3, r4, r5]) - hV (keyB [36, 7, r2, r3, r4, r5]) + FzF zq [36, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_7 = true := by decide +kernel
  simp only [chkB36_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 8, r2, r3, r4, r5]) - hH (keyL [36, 8, r2, r3, r4, r5]) +
      hV (keyT [36, 8, r2, r3, r4, r5]) - hV (keyB [36, 8, r2, r3, r4, r5]) + FzF zq [36, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_8 :
    ∀ r2, r2 < 64 → allowed (code3 36 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 8, r2, r3, r4, r5]) - hH (keyL [36, 8, r2, r3, r4, r5]) +
      hV (keyT [36, 8, r2, r3, r4, r5]) - hV (keyB [36, 8, r2, r3, r4, r5]) + FzF zq [36, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_8 = true := by decide +kernel
  simp only [chkB36_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 9, r2, r3, r4, r5]) - hH (keyL [36, 9, r2, r3, r4, r5]) +
      hV (keyT [36, 9, r2, r3, r4, r5]) - hV (keyB [36, 9, r2, r3, r4, r5]) + FzF zq [36, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_9 :
    ∀ r2, r2 < 64 → allowed (code3 36 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 9, r2, r3, r4, r5]) - hH (keyL [36, 9, r2, r3, r4, r5]) +
      hV (keyT [36, 9, r2, r3, r4, r5]) - hV (keyB [36, 9, r2, r3, r4, r5]) + FzF zq [36, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_9 = true := by decide +kernel
  simp only [chkB36_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 10, r2, r3, r4, r5]) - hH (keyL [36, 10, r2, r3, r4, r5]) +
      hV (keyT [36, 10, r2, r3, r4, r5]) - hV (keyB [36, 10, r2, r3, r4, r5]) + FzF zq [36, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_10 :
    ∀ r2, r2 < 64 → allowed (code3 36 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 10, r2, r3, r4, r5]) - hH (keyL [36, 10, r2, r3, r4, r5]) +
      hV (keyT [36, 10, r2, r3, r4, r5]) - hV (keyB [36, 10, r2, r3, r4, r5]) + FzF zq [36, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_10 = true := by decide +kernel
  simp only [chkB36_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 11, r2, r3, r4, r5]) - hH (keyL [36, 11, r2, r3, r4, r5]) +
      hV (keyT [36, 11, r2, r3, r4, r5]) - hV (keyB [36, 11, r2, r3, r4, r5]) + FzF zq [36, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_11 :
    ∀ r2, r2 < 64 → allowed (code3 36 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 11, r2, r3, r4, r5]) - hH (keyL [36, 11, r2, r3, r4, r5]) +
      hV (keyT [36, 11, r2, r3, r4, r5]) - hV (keyB [36, 11, r2, r3, r4, r5]) + FzF zq [36, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_11 = true := by decide +kernel
  simp only [chkB36_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 12, r2, r3, r4, r5]) - hH (keyL [36, 12, r2, r3, r4, r5]) +
      hV (keyT [36, 12, r2, r3, r4, r5]) - hV (keyB [36, 12, r2, r3, r4, r5]) + FzF zq [36, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_12 :
    ∀ r2, r2 < 64 → allowed (code3 36 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 12, r2, r3, r4, r5]) - hH (keyL [36, 12, r2, r3, r4, r5]) +
      hV (keyT [36, 12, r2, r3, r4, r5]) - hV (keyB [36, 12, r2, r3, r4, r5]) + FzF zq [36, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_12 = true := by decide +kernel
  simp only [chkB36_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 13, r2, r3, r4, r5]) - hH (keyL [36, 13, r2, r3, r4, r5]) +
      hV (keyT [36, 13, r2, r3, r4, r5]) - hV (keyB [36, 13, r2, r3, r4, r5]) + FzF zq [36, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_13 :
    ∀ r2, r2 < 64 → allowed (code3 36 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 13, r2, r3, r4, r5]) - hH (keyL [36, 13, r2, r3, r4, r5]) +
      hV (keyT [36, 13, r2, r3, r4, r5]) - hV (keyB [36, 13, r2, r3, r4, r5]) + FzF zq [36, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_13 = true := by decide +kernel
  simp only [chkB36_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 14, r2, r3, r4, r5]) - hH (keyL [36, 14, r2, r3, r4, r5]) +
      hV (keyT [36, 14, r2, r3, r4, r5]) - hV (keyB [36, 14, r2, r3, r4, r5]) + FzF zq [36, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_14 :
    ∀ r2, r2 < 64 → allowed (code3 36 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 14, r2, r3, r4, r5]) - hH (keyL [36, 14, r2, r3, r4, r5]) +
      hV (keyT [36, 14, r2, r3, r4, r5]) - hV (keyB [36, 14, r2, r3, r4, r5]) + FzF zq [36, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_14 = true := by decide +kernel
  simp only [chkB36_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 15, r2, r3, r4, r5]) - hH (keyL [36, 15, r2, r3, r4, r5]) +
      hV (keyT [36, 15, r2, r3, r4, r5]) - hV (keyB [36, 15, r2, r3, r4, r5]) + FzF zq [36, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_15 :
    ∀ r2, r2 < 64 → allowed (code3 36 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 15, r2, r3, r4, r5]) - hH (keyL [36, 15, r2, r3, r4, r5]) +
      hV (keyT [36, 15, r2, r3, r4, r5]) - hV (keyB [36, 15, r2, r3, r4, r5]) + FzF zq [36, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_15 = true := by decide +kernel
  simp only [chkB36_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 16, r2, r3, r4, r5]) - hH (keyL [36, 16, r2, r3, r4, r5]) +
      hV (keyT [36, 16, r2, r3, r4, r5]) - hV (keyB [36, 16, r2, r3, r4, r5]) + FzF zq [36, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_16 :
    ∀ r2, r2 < 64 → allowed (code3 36 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 16, r2, r3, r4, r5]) - hH (keyL [36, 16, r2, r3, r4, r5]) +
      hV (keyT [36, 16, r2, r3, r4, r5]) - hV (keyB [36, 16, r2, r3, r4, r5]) + FzF zq [36, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_16 = true := by decide +kernel
  simp only [chkB36_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 17, r2, r3, r4, r5]) - hH (keyL [36, 17, r2, r3, r4, r5]) +
      hV (keyT [36, 17, r2, r3, r4, r5]) - hV (keyB [36, 17, r2, r3, r4, r5]) + FzF zq [36, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_17 :
    ∀ r2, r2 < 64 → allowed (code3 36 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 17, r2, r3, r4, r5]) - hH (keyL [36, 17, r2, r3, r4, r5]) +
      hV (keyT [36, 17, r2, r3, r4, r5]) - hV (keyB [36, 17, r2, r3, r4, r5]) + FzF zq [36, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_17 = true := by decide +kernel
  simp only [chkB36_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 18, r2, r3, r4, r5]) - hH (keyL [36, 18, r2, r3, r4, r5]) +
      hV (keyT [36, 18, r2, r3, r4, r5]) - hV (keyB [36, 18, r2, r3, r4, r5]) + FzF zq [36, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_18 :
    ∀ r2, r2 < 64 → allowed (code3 36 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 18, r2, r3, r4, r5]) - hH (keyL [36, 18, r2, r3, r4, r5]) +
      hV (keyT [36, 18, r2, r3, r4, r5]) - hV (keyB [36, 18, r2, r3, r4, r5]) + FzF zq [36, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_18 = true := by decide +kernel
  simp only [chkB36_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 19, r2, r3, r4, r5]) - hH (keyL [36, 19, r2, r3, r4, r5]) +
      hV (keyT [36, 19, r2, r3, r4, r5]) - hV (keyB [36, 19, r2, r3, r4, r5]) + FzF zq [36, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_19 :
    ∀ r2, r2 < 64 → allowed (code3 36 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 19, r2, r3, r4, r5]) - hH (keyL [36, 19, r2, r3, r4, r5]) +
      hV (keyT [36, 19, r2, r3, r4, r5]) - hV (keyB [36, 19, r2, r3, r4, r5]) + FzF zq [36, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_19 = true := by decide +kernel
  simp only [chkB36_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 20, r2, r3, r4, r5]) - hH (keyL [36, 20, r2, r3, r4, r5]) +
      hV (keyT [36, 20, r2, r3, r4, r5]) - hV (keyB [36, 20, r2, r3, r4, r5]) + FzF zq [36, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_20 :
    ∀ r2, r2 < 64 → allowed (code3 36 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 20, r2, r3, r4, r5]) - hH (keyL [36, 20, r2, r3, r4, r5]) +
      hV (keyT [36, 20, r2, r3, r4, r5]) - hV (keyB [36, 20, r2, r3, r4, r5]) + FzF zq [36, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_20 = true := by decide +kernel
  simp only [chkB36_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 21, r2, r3, r4, r5]) - hH (keyL [36, 21, r2, r3, r4, r5]) +
      hV (keyT [36, 21, r2, r3, r4, r5]) - hV (keyB [36, 21, r2, r3, r4, r5]) + FzF zq [36, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_21 :
    ∀ r2, r2 < 64 → allowed (code3 36 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 21, r2, r3, r4, r5]) - hH (keyL [36, 21, r2, r3, r4, r5]) +
      hV (keyT [36, 21, r2, r3, r4, r5]) - hV (keyB [36, 21, r2, r3, r4, r5]) + FzF zq [36, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_21 = true := by decide +kernel
  simp only [chkB36_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 22, r2, r3, r4, r5]) - hH (keyL [36, 22, r2, r3, r4, r5]) +
      hV (keyT [36, 22, r2, r3, r4, r5]) - hV (keyB [36, 22, r2, r3, r4, r5]) + FzF zq [36, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_22 :
    ∀ r2, r2 < 64 → allowed (code3 36 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 22, r2, r3, r4, r5]) - hH (keyL [36, 22, r2, r3, r4, r5]) +
      hV (keyT [36, 22, r2, r3, r4, r5]) - hV (keyB [36, 22, r2, r3, r4, r5]) + FzF zq [36, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_22 = true := by decide +kernel
  simp only [chkB36_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 23, r2, r3, r4, r5]) - hH (keyL [36, 23, r2, r3, r4, r5]) +
      hV (keyT [36, 23, r2, r3, r4, r5]) - hV (keyB [36, 23, r2, r3, r4, r5]) + FzF zq [36, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_23 :
    ∀ r2, r2 < 64 → allowed (code3 36 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 23, r2, r3, r4, r5]) - hH (keyL [36, 23, r2, r3, r4, r5]) +
      hV (keyT [36, 23, r2, r3, r4, r5]) - hV (keyB [36, 23, r2, r3, r4, r5]) + FzF zq [36, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_23 = true := by decide +kernel
  simp only [chkB36_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 24, r2, r3, r4, r5]) - hH (keyL [36, 24, r2, r3, r4, r5]) +
      hV (keyT [36, 24, r2, r3, r4, r5]) - hV (keyB [36, 24, r2, r3, r4, r5]) + FzF zq [36, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_24 :
    ∀ r2, r2 < 64 → allowed (code3 36 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 24, r2, r3, r4, r5]) - hH (keyL [36, 24, r2, r3, r4, r5]) +
      hV (keyT [36, 24, r2, r3, r4, r5]) - hV (keyB [36, 24, r2, r3, r4, r5]) + FzF zq [36, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_24 = true := by decide +kernel
  simp only [chkB36_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 25, r2, r3, r4, r5]) - hH (keyL [36, 25, r2, r3, r4, r5]) +
      hV (keyT [36, 25, r2, r3, r4, r5]) - hV (keyB [36, 25, r2, r3, r4, r5]) + FzF zq [36, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_25 :
    ∀ r2, r2 < 64 → allowed (code3 36 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 25, r2, r3, r4, r5]) - hH (keyL [36, 25, r2, r3, r4, r5]) +
      hV (keyT [36, 25, r2, r3, r4, r5]) - hV (keyB [36, 25, r2, r3, r4, r5]) + FzF zq [36, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_25 = true := by decide +kernel
  simp only [chkB36_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 26, r2, r3, r4, r5]) - hH (keyL [36, 26, r2, r3, r4, r5]) +
      hV (keyT [36, 26, r2, r3, r4, r5]) - hV (keyB [36, 26, r2, r3, r4, r5]) + FzF zq [36, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_26 :
    ∀ r2, r2 < 64 → allowed (code3 36 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 26, r2, r3, r4, r5]) - hH (keyL [36, 26, r2, r3, r4, r5]) +
      hV (keyT [36, 26, r2, r3, r4, r5]) - hV (keyB [36, 26, r2, r3, r4, r5]) + FzF zq [36, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_26 = true := by decide +kernel
  simp only [chkB36_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 27, r2, r3, r4, r5]) - hH (keyL [36, 27, r2, r3, r4, r5]) +
      hV (keyT [36, 27, r2, r3, r4, r5]) - hV (keyB [36, 27, r2, r3, r4, r5]) + FzF zq [36, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_27 :
    ∀ r2, r2 < 64 → allowed (code3 36 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 27, r2, r3, r4, r5]) - hH (keyL [36, 27, r2, r3, r4, r5]) +
      hV (keyT [36, 27, r2, r3, r4, r5]) - hV (keyB [36, 27, r2, r3, r4, r5]) + FzF zq [36, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_27 = true := by decide +kernel
  simp only [chkB36_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 28, r2, r3, r4, r5]) - hH (keyL [36, 28, r2, r3, r4, r5]) +
      hV (keyT [36, 28, r2, r3, r4, r5]) - hV (keyB [36, 28, r2, r3, r4, r5]) + FzF zq [36, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_28 :
    ∀ r2, r2 < 64 → allowed (code3 36 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 28, r2, r3, r4, r5]) - hH (keyL [36, 28, r2, r3, r4, r5]) +
      hV (keyT [36, 28, r2, r3, r4, r5]) - hV (keyB [36, 28, r2, r3, r4, r5]) + FzF zq [36, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_28 = true := by decide +kernel
  simp only [chkB36_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 29, r2, r3, r4, r5]) - hH (keyL [36, 29, r2, r3, r4, r5]) +
      hV (keyT [36, 29, r2, r3, r4, r5]) - hV (keyB [36, 29, r2, r3, r4, r5]) + FzF zq [36, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_29 :
    ∀ r2, r2 < 64 → allowed (code3 36 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 29, r2, r3, r4, r5]) - hH (keyL [36, 29, r2, r3, r4, r5]) +
      hV (keyT [36, 29, r2, r3, r4, r5]) - hV (keyB [36, 29, r2, r3, r4, r5]) + FzF zq [36, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_29 = true := by decide +kernel
  simp only [chkB36_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 30, r2, r3, r4, r5]) - hH (keyL [36, 30, r2, r3, r4, r5]) +
      hV (keyT [36, 30, r2, r3, r4, r5]) - hV (keyB [36, 30, r2, r3, r4, r5]) + FzF zq [36, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_30 :
    ∀ r2, r2 < 64 → allowed (code3 36 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 30, r2, r3, r4, r5]) - hH (keyL [36, 30, r2, r3, r4, r5]) +
      hV (keyT [36, 30, r2, r3, r4, r5]) - hV (keyB [36, 30, r2, r3, r4, r5]) + FzF zq [36, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_30 = true := by decide +kernel
  simp only [chkB36_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 31, r2, r3, r4, r5]) - hH (keyL [36, 31, r2, r3, r4, r5]) +
      hV (keyT [36, 31, r2, r3, r4, r5]) - hV (keyB [36, 31, r2, r3, r4, r5]) + FzF zq [36, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_31 :
    ∀ r2, r2 < 64 → allowed (code3 36 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 31, r2, r3, r4, r5]) - hH (keyL [36, 31, r2, r3, r4, r5]) +
      hV (keyT [36, 31, r2, r3, r4, r5]) - hV (keyB [36, 31, r2, r3, r4, r5]) + FzF zq [36, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_31 = true := by decide +kernel
  simp only [chkB36_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 32, r2, r3, r4, r5]) - hH (keyL [36, 32, r2, r3, r4, r5]) +
      hV (keyT [36, 32, r2, r3, r4, r5]) - hV (keyB [36, 32, r2, r3, r4, r5]) + FzF zq [36, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_32 :
    ∀ r2, r2 < 64 → allowed (code3 36 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 32, r2, r3, r4, r5]) - hH (keyL [36, 32, r2, r3, r4, r5]) +
      hV (keyT [36, 32, r2, r3, r4, r5]) - hV (keyB [36, 32, r2, r3, r4, r5]) + FzF zq [36, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_32 = true := by decide +kernel
  simp only [chkB36_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 33, r2, r3, r4, r5]) - hH (keyL [36, 33, r2, r3, r4, r5]) +
      hV (keyT [36, 33, r2, r3, r4, r5]) - hV (keyB [36, 33, r2, r3, r4, r5]) + FzF zq [36, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_33 :
    ∀ r2, r2 < 64 → allowed (code3 36 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 33, r2, r3, r4, r5]) - hH (keyL [36, 33, r2, r3, r4, r5]) +
      hV (keyT [36, 33, r2, r3, r4, r5]) - hV (keyB [36, 33, r2, r3, r4, r5]) + FzF zq [36, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_33 = true := by decide +kernel
  simp only [chkB36_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 34, r2, r3, r4, r5]) - hH (keyL [36, 34, r2, r3, r4, r5]) +
      hV (keyT [36, 34, r2, r3, r4, r5]) - hV (keyB [36, 34, r2, r3, r4, r5]) + FzF zq [36, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_34 :
    ∀ r2, r2 < 64 → allowed (code3 36 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 34, r2, r3, r4, r5]) - hH (keyL [36, 34, r2, r3, r4, r5]) +
      hV (keyT [36, 34, r2, r3, r4, r5]) - hV (keyB [36, 34, r2, r3, r4, r5]) + FzF zq [36, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_34 = true := by decide +kernel
  simp only [chkB36_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 35, r2, r3, r4, r5]) - hH (keyL [36, 35, r2, r3, r4, r5]) +
      hV (keyT [36, 35, r2, r3, r4, r5]) - hV (keyB [36, 35, r2, r3, r4, r5]) + FzF zq [36, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_35 :
    ∀ r2, r2 < 64 → allowed (code3 36 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 35, r2, r3, r4, r5]) - hH (keyL [36, 35, r2, r3, r4, r5]) +
      hV (keyT [36, 35, r2, r3, r4, r5]) - hV (keyB [36, 35, r2, r3, r4, r5]) + FzF zq [36, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_35 = true := by decide +kernel
  simp only [chkB36_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 36, r2, r3, r4, r5]) - hH (keyL [36, 36, r2, r3, r4, r5]) +
      hV (keyT [36, 36, r2, r3, r4, r5]) - hV (keyB [36, 36, r2, r3, r4, r5]) + FzF zq [36, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_36 :
    ∀ r2, r2 < 64 → allowed (code3 36 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 36, r2, r3, r4, r5]) - hH (keyL [36, 36, r2, r3, r4, r5]) +
      hV (keyT [36, 36, r2, r3, r4, r5]) - hV (keyB [36, 36, r2, r3, r4, r5]) + FzF zq [36, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_36 = true := by decide +kernel
  simp only [chkB36_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 37, r2, r3, r4, r5]) - hH (keyL [36, 37, r2, r3, r4, r5]) +
      hV (keyT [36, 37, r2, r3, r4, r5]) - hV (keyB [36, 37, r2, r3, r4, r5]) + FzF zq [36, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_37 :
    ∀ r2, r2 < 64 → allowed (code3 36 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 37, r2, r3, r4, r5]) - hH (keyL [36, 37, r2, r3, r4, r5]) +
      hV (keyT [36, 37, r2, r3, r4, r5]) - hV (keyB [36, 37, r2, r3, r4, r5]) + FzF zq [36, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_37 = true := by decide +kernel
  simp only [chkB36_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 38, r2, r3, r4, r5]) - hH (keyL [36, 38, r2, r3, r4, r5]) +
      hV (keyT [36, 38, r2, r3, r4, r5]) - hV (keyB [36, 38, r2, r3, r4, r5]) + FzF zq [36, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_38 :
    ∀ r2, r2 < 64 → allowed (code3 36 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 38, r2, r3, r4, r5]) - hH (keyL [36, 38, r2, r3, r4, r5]) +
      hV (keyT [36, 38, r2, r3, r4, r5]) - hV (keyB [36, 38, r2, r3, r4, r5]) + FzF zq [36, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_38 = true := by decide +kernel
  simp only [chkB36_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 39, r2, r3, r4, r5]) - hH (keyL [36, 39, r2, r3, r4, r5]) +
      hV (keyT [36, 39, r2, r3, r4, r5]) - hV (keyB [36, 39, r2, r3, r4, r5]) + FzF zq [36, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_39 :
    ∀ r2, r2 < 64 → allowed (code3 36 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 39, r2, r3, r4, r5]) - hH (keyL [36, 39, r2, r3, r4, r5]) +
      hV (keyT [36, 39, r2, r3, r4, r5]) - hV (keyB [36, 39, r2, r3, r4, r5]) + FzF zq [36, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_39 = true := by decide +kernel
  simp only [chkB36_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 40, r2, r3, r4, r5]) - hH (keyL [36, 40, r2, r3, r4, r5]) +
      hV (keyT [36, 40, r2, r3, r4, r5]) - hV (keyB [36, 40, r2, r3, r4, r5]) + FzF zq [36, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_40 :
    ∀ r2, r2 < 64 → allowed (code3 36 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 40, r2, r3, r4, r5]) - hH (keyL [36, 40, r2, r3, r4, r5]) +
      hV (keyT [36, 40, r2, r3, r4, r5]) - hV (keyB [36, 40, r2, r3, r4, r5]) + FzF zq [36, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_40 = true := by decide +kernel
  simp only [chkB36_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 41, r2, r3, r4, r5]) - hH (keyL [36, 41, r2, r3, r4, r5]) +
      hV (keyT [36, 41, r2, r3, r4, r5]) - hV (keyB [36, 41, r2, r3, r4, r5]) + FzF zq [36, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_41 :
    ∀ r2, r2 < 64 → allowed (code3 36 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 41, r2, r3, r4, r5]) - hH (keyL [36, 41, r2, r3, r4, r5]) +
      hV (keyT [36, 41, r2, r3, r4, r5]) - hV (keyB [36, 41, r2, r3, r4, r5]) + FzF zq [36, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_41 = true := by decide +kernel
  simp only [chkB36_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 42, r2, r3, r4, r5]) - hH (keyL [36, 42, r2, r3, r4, r5]) +
      hV (keyT [36, 42, r2, r3, r4, r5]) - hV (keyB [36, 42, r2, r3, r4, r5]) + FzF zq [36, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_42 :
    ∀ r2, r2 < 64 → allowed (code3 36 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 42, r2, r3, r4, r5]) - hH (keyL [36, 42, r2, r3, r4, r5]) +
      hV (keyT [36, 42, r2, r3, r4, r5]) - hV (keyB [36, 42, r2, r3, r4, r5]) + FzF zq [36, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_42 = true := by decide +kernel
  simp only [chkB36_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 43, r2, r3, r4, r5]) - hH (keyL [36, 43, r2, r3, r4, r5]) +
      hV (keyT [36, 43, r2, r3, r4, r5]) - hV (keyB [36, 43, r2, r3, r4, r5]) + FzF zq [36, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_43 :
    ∀ r2, r2 < 64 → allowed (code3 36 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 43, r2, r3, r4, r5]) - hH (keyL [36, 43, r2, r3, r4, r5]) +
      hV (keyT [36, 43, r2, r3, r4, r5]) - hV (keyB [36, 43, r2, r3, r4, r5]) + FzF zq [36, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_43 = true := by decide +kernel
  simp only [chkB36_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 44, r2, r3, r4, r5]) - hH (keyL [36, 44, r2, r3, r4, r5]) +
      hV (keyT [36, 44, r2, r3, r4, r5]) - hV (keyB [36, 44, r2, r3, r4, r5]) + FzF zq [36, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_44 :
    ∀ r2, r2 < 64 → allowed (code3 36 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 44, r2, r3, r4, r5]) - hH (keyL [36, 44, r2, r3, r4, r5]) +
      hV (keyT [36, 44, r2, r3, r4, r5]) - hV (keyB [36, 44, r2, r3, r4, r5]) + FzF zq [36, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_44 = true := by decide +kernel
  simp only [chkB36_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 45, r2, r3, r4, r5]) - hH (keyL [36, 45, r2, r3, r4, r5]) +
      hV (keyT [36, 45, r2, r3, r4, r5]) - hV (keyB [36, 45, r2, r3, r4, r5]) + FzF zq [36, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_45 :
    ∀ r2, r2 < 64 → allowed (code3 36 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 45, r2, r3, r4, r5]) - hH (keyL [36, 45, r2, r3, r4, r5]) +
      hV (keyT [36, 45, r2, r3, r4, r5]) - hV (keyB [36, 45, r2, r3, r4, r5]) + FzF zq [36, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_45 = true := by decide +kernel
  simp only [chkB36_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 46, r2, r3, r4, r5]) - hH (keyL [36, 46, r2, r3, r4, r5]) +
      hV (keyT [36, 46, r2, r3, r4, r5]) - hV (keyB [36, 46, r2, r3, r4, r5]) + FzF zq [36, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_46 :
    ∀ r2, r2 < 64 → allowed (code3 36 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 46, r2, r3, r4, r5]) - hH (keyL [36, 46, r2, r3, r4, r5]) +
      hV (keyT [36, 46, r2, r3, r4, r5]) - hV (keyB [36, 46, r2, r3, r4, r5]) + FzF zq [36, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_46 = true := by decide +kernel
  simp only [chkB36_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 47, r2, r3, r4, r5]) - hH (keyL [36, 47, r2, r3, r4, r5]) +
      hV (keyT [36, 47, r2, r3, r4, r5]) - hV (keyB [36, 47, r2, r3, r4, r5]) + FzF zq [36, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_47 :
    ∀ r2, r2 < 64 → allowed (code3 36 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 47, r2, r3, r4, r5]) - hH (keyL [36, 47, r2, r3, r4, r5]) +
      hV (keyT [36, 47, r2, r3, r4, r5]) - hV (keyB [36, 47, r2, r3, r4, r5]) + FzF zq [36, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_47 = true := by decide +kernel
  simp only [chkB36_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 48, r2, r3, r4, r5]) - hH (keyL [36, 48, r2, r3, r4, r5]) +
      hV (keyT [36, 48, r2, r3, r4, r5]) - hV (keyB [36, 48, r2, r3, r4, r5]) + FzF zq [36, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_48 :
    ∀ r2, r2 < 64 → allowed (code3 36 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 48, r2, r3, r4, r5]) - hH (keyL [36, 48, r2, r3, r4, r5]) +
      hV (keyT [36, 48, r2, r3, r4, r5]) - hV (keyB [36, 48, r2, r3, r4, r5]) + FzF zq [36, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_48 = true := by decide +kernel
  simp only [chkB36_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 49, r2, r3, r4, r5]) - hH (keyL [36, 49, r2, r3, r4, r5]) +
      hV (keyT [36, 49, r2, r3, r4, r5]) - hV (keyB [36, 49, r2, r3, r4, r5]) + FzF zq [36, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_49 :
    ∀ r2, r2 < 64 → allowed (code3 36 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 49, r2, r3, r4, r5]) - hH (keyL [36, 49, r2, r3, r4, r5]) +
      hV (keyT [36, 49, r2, r3, r4, r5]) - hV (keyB [36, 49, r2, r3, r4, r5]) + FzF zq [36, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_49 = true := by decide +kernel
  simp only [chkB36_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 50, r2, r3, r4, r5]) - hH (keyL [36, 50, r2, r3, r4, r5]) +
      hV (keyT [36, 50, r2, r3, r4, r5]) - hV (keyB [36, 50, r2, r3, r4, r5]) + FzF zq [36, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_50 :
    ∀ r2, r2 < 64 → allowed (code3 36 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 50, r2, r3, r4, r5]) - hH (keyL [36, 50, r2, r3, r4, r5]) +
      hV (keyT [36, 50, r2, r3, r4, r5]) - hV (keyB [36, 50, r2, r3, r4, r5]) + FzF zq [36, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_50 = true := by decide +kernel
  simp only [chkB36_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 51, r2, r3, r4, r5]) - hH (keyL [36, 51, r2, r3, r4, r5]) +
      hV (keyT [36, 51, r2, r3, r4, r5]) - hV (keyB [36, 51, r2, r3, r4, r5]) + FzF zq [36, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_51 :
    ∀ r2, r2 < 64 → allowed (code3 36 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 51, r2, r3, r4, r5]) - hH (keyL [36, 51, r2, r3, r4, r5]) +
      hV (keyT [36, 51, r2, r3, r4, r5]) - hV (keyB [36, 51, r2, r3, r4, r5]) + FzF zq [36, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_51 = true := by decide +kernel
  simp only [chkB36_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 52, r2, r3, r4, r5]) - hH (keyL [36, 52, r2, r3, r4, r5]) +
      hV (keyT [36, 52, r2, r3, r4, r5]) - hV (keyB [36, 52, r2, r3, r4, r5]) + FzF zq [36, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_52 :
    ∀ r2, r2 < 64 → allowed (code3 36 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 52, r2, r3, r4, r5]) - hH (keyL [36, 52, r2, r3, r4, r5]) +
      hV (keyT [36, 52, r2, r3, r4, r5]) - hV (keyB [36, 52, r2, r3, r4, r5]) + FzF zq [36, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_52 = true := by decide +kernel
  simp only [chkB36_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 53, r2, r3, r4, r5]) - hH (keyL [36, 53, r2, r3, r4, r5]) +
      hV (keyT [36, 53, r2, r3, r4, r5]) - hV (keyB [36, 53, r2, r3, r4, r5]) + FzF zq [36, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_53 :
    ∀ r2, r2 < 64 → allowed (code3 36 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 53, r2, r3, r4, r5]) - hH (keyL [36, 53, r2, r3, r4, r5]) +
      hV (keyT [36, 53, r2, r3, r4, r5]) - hV (keyB [36, 53, r2, r3, r4, r5]) + FzF zq [36, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_53 = true := by decide +kernel
  simp only [chkB36_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 54, r2, r3, r4, r5]) - hH (keyL [36, 54, r2, r3, r4, r5]) +
      hV (keyT [36, 54, r2, r3, r4, r5]) - hV (keyB [36, 54, r2, r3, r4, r5]) + FzF zq [36, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_54 :
    ∀ r2, r2 < 64 → allowed (code3 36 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 54, r2, r3, r4, r5]) - hH (keyL [36, 54, r2, r3, r4, r5]) +
      hV (keyT [36, 54, r2, r3, r4, r5]) - hV (keyB [36, 54, r2, r3, r4, r5]) + FzF zq [36, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_54 = true := by decide +kernel
  simp only [chkB36_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 55, r2, r3, r4, r5]) - hH (keyL [36, 55, r2, r3, r4, r5]) +
      hV (keyT [36, 55, r2, r3, r4, r5]) - hV (keyB [36, 55, r2, r3, r4, r5]) + FzF zq [36, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_55 :
    ∀ r2, r2 < 64 → allowed (code3 36 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 55, r2, r3, r4, r5]) - hH (keyL [36, 55, r2, r3, r4, r5]) +
      hV (keyT [36, 55, r2, r3, r4, r5]) - hV (keyB [36, 55, r2, r3, r4, r5]) + FzF zq [36, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_55 = true := by decide +kernel
  simp only [chkB36_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 56, r2, r3, r4, r5]) - hH (keyL [36, 56, r2, r3, r4, r5]) +
      hV (keyT [36, 56, r2, r3, r4, r5]) - hV (keyB [36, 56, r2, r3, r4, r5]) + FzF zq [36, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_56 :
    ∀ r2, r2 < 64 → allowed (code3 36 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 56, r2, r3, r4, r5]) - hH (keyL [36, 56, r2, r3, r4, r5]) +
      hV (keyT [36, 56, r2, r3, r4, r5]) - hV (keyB [36, 56, r2, r3, r4, r5]) + FzF zq [36, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_56 = true := by decide +kernel
  simp only [chkB36_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 57, r2, r3, r4, r5]) - hH (keyL [36, 57, r2, r3, r4, r5]) +
      hV (keyT [36, 57, r2, r3, r4, r5]) - hV (keyB [36, 57, r2, r3, r4, r5]) + FzF zq [36, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_57 :
    ∀ r2, r2 < 64 → allowed (code3 36 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 57, r2, r3, r4, r5]) - hH (keyL [36, 57, r2, r3, r4, r5]) +
      hV (keyT [36, 57, r2, r3, r4, r5]) - hV (keyB [36, 57, r2, r3, r4, r5]) + FzF zq [36, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_57 = true := by decide +kernel
  simp only [chkB36_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 58, r2, r3, r4, r5]) - hH (keyL [36, 58, r2, r3, r4, r5]) +
      hV (keyT [36, 58, r2, r3, r4, r5]) - hV (keyB [36, 58, r2, r3, r4, r5]) + FzF zq [36, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_58 :
    ∀ r2, r2 < 64 → allowed (code3 36 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 58, r2, r3, r4, r5]) - hH (keyL [36, 58, r2, r3, r4, r5]) +
      hV (keyT [36, 58, r2, r3, r4, r5]) - hV (keyB [36, 58, r2, r3, r4, r5]) + FzF zq [36, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_58 = true := by decide +kernel
  simp only [chkB36_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 59, r2, r3, r4, r5]) - hH (keyL [36, 59, r2, r3, r4, r5]) +
      hV (keyT [36, 59, r2, r3, r4, r5]) - hV (keyB [36, 59, r2, r3, r4, r5]) + FzF zq [36, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_59 :
    ∀ r2, r2 < 64 → allowed (code3 36 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 59, r2, r3, r4, r5]) - hH (keyL [36, 59, r2, r3, r4, r5]) +
      hV (keyT [36, 59, r2, r3, r4, r5]) - hV (keyB [36, 59, r2, r3, r4, r5]) + FzF zq [36, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_59 = true := by decide +kernel
  simp only [chkB36_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 60, r2, r3, r4, r5]) - hH (keyL [36, 60, r2, r3, r4, r5]) +
      hV (keyT [36, 60, r2, r3, r4, r5]) - hV (keyB [36, 60, r2, r3, r4, r5]) + FzF zq [36, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_60 :
    ∀ r2, r2 < 64 → allowed (code3 36 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 60, r2, r3, r4, r5]) - hH (keyL [36, 60, r2, r3, r4, r5]) +
      hV (keyT [36, 60, r2, r3, r4, r5]) - hV (keyB [36, 60, r2, r3, r4, r5]) + FzF zq [36, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_60 = true := by decide +kernel
  simp only [chkB36_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 61, r2, r3, r4, r5]) - hH (keyL [36, 61, r2, r3, r4, r5]) +
      hV (keyT [36, 61, r2, r3, r4, r5]) - hV (keyB [36, 61, r2, r3, r4, r5]) + FzF zq [36, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_61 :
    ∀ r2, r2 < 64 → allowed (code3 36 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 61, r2, r3, r4, r5]) - hH (keyL [36, 61, r2, r3, r4, r5]) +
      hV (keyT [36, 61, r2, r3, r4, r5]) - hV (keyB [36, 61, r2, r3, r4, r5]) + FzF zq [36, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_61 = true := by decide +kernel
  simp only [chkB36_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 62, r2, r3, r4, r5]) - hH (keyL [36, 62, r2, r3, r4, r5]) +
      hV (keyT [36, 62, r2, r3, r4, r5]) - hV (keyB [36, 62, r2, r3, r4, r5]) + FzF zq [36, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_62 :
    ∀ r2, r2 < 64 → allowed (code3 36 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 62, r2, r3, r4, r5]) - hH (keyL [36, 62, r2, r3, r4, r5]) +
      hV (keyT [36, 62, r2, r3, r4, r5]) - hV (keyB [36, 62, r2, r3, r4, r5]) + FzF zq [36, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_62 = true := by decide +kernel
  simp only [chkB36_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB36_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 36 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [36, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 63, r2, r3, r4, r5]) - hH (keyL [36, 63, r2, r3, r4, r5]) +
      hV (keyT [36, 63, r2, r3, r4, r5]) - hV (keyB [36, 63, r2, r3, r4, r5]) + FzF zq [36, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk36_63 :
    ∀ r2, r2 < 64 → allowed (code3 36 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, 63, r2, r3, r4, r5]) - hH (keyL [36, 63, r2, r3, r4, r5]) +
      hV (keyT [36, 63, r2, r3, r4, r5]) - hV (keyB [36, 63, r2, r3, r4, r5]) + FzF zq [36, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB36_63 = true := by decide +kernel
  simp only [chkB36_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 36 satisfies the certificate inequality. -/
theorem chk36 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 36 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [36, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [36, r1, r2, r3, r4, r5]) - hH (keyL [36, r1, r2, r3, r4, r5]) +
      hV (keyT [36, r1, r2, r3, r4, r5]) - hV (keyB [36, r1, r2, r3, r4, r5]) + FzF zq [36, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk36_0
  · exact chk36_1
  · exact chk36_2
  · exact chk36_3
  · exact chk36_4
  · exact chk36_5
  · exact chk36_6
  · exact chk36_7
  · exact chk36_8
  · exact chk36_9
  · exact chk36_10
  · exact chk36_11
  · exact chk36_12
  · exact chk36_13
  · exact chk36_14
  · exact chk36_15
  · exact chk36_16
  · exact chk36_17
  · exact chk36_18
  · exact chk36_19
  · exact chk36_20
  · exact chk36_21
  · exact chk36_22
  · exact chk36_23
  · exact chk36_24
  · exact chk36_25
  · exact chk36_26
  · exact chk36_27
  · exact chk36_28
  · exact chk36_29
  · exact chk36_30
  · exact chk36_31
  · exact chk36_32
  · exact chk36_33
  · exact chk36_34
  · exact chk36_35
  · exact chk36_36
  · exact chk36_37
  · exact chk36_38
  · exact chk36_39
  · exact chk36_40
  · exact chk36_41
  · exact chk36_42
  · exact chk36_43
  · exact chk36_44
  · exact chk36_45
  · exact chk36_46
  · exact chk36_47
  · exact chk36_48
  · exact chk36_49
  · exact chk36_50
  · exact chk36_51
  · exact chk36_52
  · exact chk36_53
  · exact chk36_54
  · exact chk36_55
  · exact chk36_56
  · exact chk36_57
  · exact chk36_58
  · exact chk36_59
  · exact chk36_60
  · exact chk36_61
  · exact chk36_62
  · exact chk36_63

end ThinCoupled.Proto6
