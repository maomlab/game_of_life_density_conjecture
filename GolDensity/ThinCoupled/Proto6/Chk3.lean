import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB3_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 0, r2, r3, r4, r5]) - hH (keyL [3, 0, r2, r3, r4, r5]) +
      hV (keyT [3, 0, r2, r3, r4, r5]) - hV (keyB [3, 0, r2, r3, r4, r5]) + FzF zq [3, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_0 :
    ∀ r2, r2 < 64 → allowed (code3 3 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 0, r2, r3, r4, r5]) - hH (keyL [3, 0, r2, r3, r4, r5]) +
      hV (keyT [3, 0, r2, r3, r4, r5]) - hV (keyB [3, 0, r2, r3, r4, r5]) + FzF zq [3, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_0 = true := by decide +kernel
  simp only [chkB3_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 1, r2, r3, r4, r5]) - hH (keyL [3, 1, r2, r3, r4, r5]) +
      hV (keyT [3, 1, r2, r3, r4, r5]) - hV (keyB [3, 1, r2, r3, r4, r5]) + FzF zq [3, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_1 :
    ∀ r2, r2 < 64 → allowed (code3 3 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 1, r2, r3, r4, r5]) - hH (keyL [3, 1, r2, r3, r4, r5]) +
      hV (keyT [3, 1, r2, r3, r4, r5]) - hV (keyB [3, 1, r2, r3, r4, r5]) + FzF zq [3, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_1 = true := by decide +kernel
  simp only [chkB3_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 2, r2, r3, r4, r5]) - hH (keyL [3, 2, r2, r3, r4, r5]) +
      hV (keyT [3, 2, r2, r3, r4, r5]) - hV (keyB [3, 2, r2, r3, r4, r5]) + FzF zq [3, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_2 :
    ∀ r2, r2 < 64 → allowed (code3 3 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 2, r2, r3, r4, r5]) - hH (keyL [3, 2, r2, r3, r4, r5]) +
      hV (keyT [3, 2, r2, r3, r4, r5]) - hV (keyB [3, 2, r2, r3, r4, r5]) + FzF zq [3, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_2 = true := by decide +kernel
  simp only [chkB3_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 3, r2, r3, r4, r5]) - hH (keyL [3, 3, r2, r3, r4, r5]) +
      hV (keyT [3, 3, r2, r3, r4, r5]) - hV (keyB [3, 3, r2, r3, r4, r5]) + FzF zq [3, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_3 :
    ∀ r2, r2 < 64 → allowed (code3 3 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 3, r2, r3, r4, r5]) - hH (keyL [3, 3, r2, r3, r4, r5]) +
      hV (keyT [3, 3, r2, r3, r4, r5]) - hV (keyB [3, 3, r2, r3, r4, r5]) + FzF zq [3, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_3 = true := by decide +kernel
  simp only [chkB3_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 4, r2, r3, r4, r5]) - hH (keyL [3, 4, r2, r3, r4, r5]) +
      hV (keyT [3, 4, r2, r3, r4, r5]) - hV (keyB [3, 4, r2, r3, r4, r5]) + FzF zq [3, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_4 :
    ∀ r2, r2 < 64 → allowed (code3 3 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 4, r2, r3, r4, r5]) - hH (keyL [3, 4, r2, r3, r4, r5]) +
      hV (keyT [3, 4, r2, r3, r4, r5]) - hV (keyB [3, 4, r2, r3, r4, r5]) + FzF zq [3, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_4 = true := by decide +kernel
  simp only [chkB3_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 5, r2, r3, r4, r5]) - hH (keyL [3, 5, r2, r3, r4, r5]) +
      hV (keyT [3, 5, r2, r3, r4, r5]) - hV (keyB [3, 5, r2, r3, r4, r5]) + FzF zq [3, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_5 :
    ∀ r2, r2 < 64 → allowed (code3 3 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 5, r2, r3, r4, r5]) - hH (keyL [3, 5, r2, r3, r4, r5]) +
      hV (keyT [3, 5, r2, r3, r4, r5]) - hV (keyB [3, 5, r2, r3, r4, r5]) + FzF zq [3, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_5 = true := by decide +kernel
  simp only [chkB3_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 6, r2, r3, r4, r5]) - hH (keyL [3, 6, r2, r3, r4, r5]) +
      hV (keyT [3, 6, r2, r3, r4, r5]) - hV (keyB [3, 6, r2, r3, r4, r5]) + FzF zq [3, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_6 :
    ∀ r2, r2 < 64 → allowed (code3 3 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 6, r2, r3, r4, r5]) - hH (keyL [3, 6, r2, r3, r4, r5]) +
      hV (keyT [3, 6, r2, r3, r4, r5]) - hV (keyB [3, 6, r2, r3, r4, r5]) + FzF zq [3, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_6 = true := by decide +kernel
  simp only [chkB3_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 7, r2, r3, r4, r5]) - hH (keyL [3, 7, r2, r3, r4, r5]) +
      hV (keyT [3, 7, r2, r3, r4, r5]) - hV (keyB [3, 7, r2, r3, r4, r5]) + FzF zq [3, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_7 :
    ∀ r2, r2 < 64 → allowed (code3 3 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 7, r2, r3, r4, r5]) - hH (keyL [3, 7, r2, r3, r4, r5]) +
      hV (keyT [3, 7, r2, r3, r4, r5]) - hV (keyB [3, 7, r2, r3, r4, r5]) + FzF zq [3, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_7 = true := by decide +kernel
  simp only [chkB3_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 8, r2, r3, r4, r5]) - hH (keyL [3, 8, r2, r3, r4, r5]) +
      hV (keyT [3, 8, r2, r3, r4, r5]) - hV (keyB [3, 8, r2, r3, r4, r5]) + FzF zq [3, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_8 :
    ∀ r2, r2 < 64 → allowed (code3 3 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 8, r2, r3, r4, r5]) - hH (keyL [3, 8, r2, r3, r4, r5]) +
      hV (keyT [3, 8, r2, r3, r4, r5]) - hV (keyB [3, 8, r2, r3, r4, r5]) + FzF zq [3, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_8 = true := by decide +kernel
  simp only [chkB3_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 9, r2, r3, r4, r5]) - hH (keyL [3, 9, r2, r3, r4, r5]) +
      hV (keyT [3, 9, r2, r3, r4, r5]) - hV (keyB [3, 9, r2, r3, r4, r5]) + FzF zq [3, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_9 :
    ∀ r2, r2 < 64 → allowed (code3 3 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 9, r2, r3, r4, r5]) - hH (keyL [3, 9, r2, r3, r4, r5]) +
      hV (keyT [3, 9, r2, r3, r4, r5]) - hV (keyB [3, 9, r2, r3, r4, r5]) + FzF zq [3, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_9 = true := by decide +kernel
  simp only [chkB3_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 10, r2, r3, r4, r5]) - hH (keyL [3, 10, r2, r3, r4, r5]) +
      hV (keyT [3, 10, r2, r3, r4, r5]) - hV (keyB [3, 10, r2, r3, r4, r5]) + FzF zq [3, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_10 :
    ∀ r2, r2 < 64 → allowed (code3 3 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 10, r2, r3, r4, r5]) - hH (keyL [3, 10, r2, r3, r4, r5]) +
      hV (keyT [3, 10, r2, r3, r4, r5]) - hV (keyB [3, 10, r2, r3, r4, r5]) + FzF zq [3, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_10 = true := by decide +kernel
  simp only [chkB3_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 11, r2, r3, r4, r5]) - hH (keyL [3, 11, r2, r3, r4, r5]) +
      hV (keyT [3, 11, r2, r3, r4, r5]) - hV (keyB [3, 11, r2, r3, r4, r5]) + FzF zq [3, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_11 :
    ∀ r2, r2 < 64 → allowed (code3 3 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 11, r2, r3, r4, r5]) - hH (keyL [3, 11, r2, r3, r4, r5]) +
      hV (keyT [3, 11, r2, r3, r4, r5]) - hV (keyB [3, 11, r2, r3, r4, r5]) + FzF zq [3, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_11 = true := by decide +kernel
  simp only [chkB3_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 12, r2, r3, r4, r5]) - hH (keyL [3, 12, r2, r3, r4, r5]) +
      hV (keyT [3, 12, r2, r3, r4, r5]) - hV (keyB [3, 12, r2, r3, r4, r5]) + FzF zq [3, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_12 :
    ∀ r2, r2 < 64 → allowed (code3 3 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 12, r2, r3, r4, r5]) - hH (keyL [3, 12, r2, r3, r4, r5]) +
      hV (keyT [3, 12, r2, r3, r4, r5]) - hV (keyB [3, 12, r2, r3, r4, r5]) + FzF zq [3, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_12 = true := by decide +kernel
  simp only [chkB3_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 13, r2, r3, r4, r5]) - hH (keyL [3, 13, r2, r3, r4, r5]) +
      hV (keyT [3, 13, r2, r3, r4, r5]) - hV (keyB [3, 13, r2, r3, r4, r5]) + FzF zq [3, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_13 :
    ∀ r2, r2 < 64 → allowed (code3 3 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 13, r2, r3, r4, r5]) - hH (keyL [3, 13, r2, r3, r4, r5]) +
      hV (keyT [3, 13, r2, r3, r4, r5]) - hV (keyB [3, 13, r2, r3, r4, r5]) + FzF zq [3, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_13 = true := by decide +kernel
  simp only [chkB3_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 14, r2, r3, r4, r5]) - hH (keyL [3, 14, r2, r3, r4, r5]) +
      hV (keyT [3, 14, r2, r3, r4, r5]) - hV (keyB [3, 14, r2, r3, r4, r5]) + FzF zq [3, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_14 :
    ∀ r2, r2 < 64 → allowed (code3 3 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 14, r2, r3, r4, r5]) - hH (keyL [3, 14, r2, r3, r4, r5]) +
      hV (keyT [3, 14, r2, r3, r4, r5]) - hV (keyB [3, 14, r2, r3, r4, r5]) + FzF zq [3, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_14 = true := by decide +kernel
  simp only [chkB3_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 15, r2, r3, r4, r5]) - hH (keyL [3, 15, r2, r3, r4, r5]) +
      hV (keyT [3, 15, r2, r3, r4, r5]) - hV (keyB [3, 15, r2, r3, r4, r5]) + FzF zq [3, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_15 :
    ∀ r2, r2 < 64 → allowed (code3 3 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 15, r2, r3, r4, r5]) - hH (keyL [3, 15, r2, r3, r4, r5]) +
      hV (keyT [3, 15, r2, r3, r4, r5]) - hV (keyB [3, 15, r2, r3, r4, r5]) + FzF zq [3, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_15 = true := by decide +kernel
  simp only [chkB3_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 16, r2, r3, r4, r5]) - hH (keyL [3, 16, r2, r3, r4, r5]) +
      hV (keyT [3, 16, r2, r3, r4, r5]) - hV (keyB [3, 16, r2, r3, r4, r5]) + FzF zq [3, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_16 :
    ∀ r2, r2 < 64 → allowed (code3 3 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 16, r2, r3, r4, r5]) - hH (keyL [3, 16, r2, r3, r4, r5]) +
      hV (keyT [3, 16, r2, r3, r4, r5]) - hV (keyB [3, 16, r2, r3, r4, r5]) + FzF zq [3, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_16 = true := by decide +kernel
  simp only [chkB3_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 17, r2, r3, r4, r5]) - hH (keyL [3, 17, r2, r3, r4, r5]) +
      hV (keyT [3, 17, r2, r3, r4, r5]) - hV (keyB [3, 17, r2, r3, r4, r5]) + FzF zq [3, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_17 :
    ∀ r2, r2 < 64 → allowed (code3 3 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 17, r2, r3, r4, r5]) - hH (keyL [3, 17, r2, r3, r4, r5]) +
      hV (keyT [3, 17, r2, r3, r4, r5]) - hV (keyB [3, 17, r2, r3, r4, r5]) + FzF zq [3, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_17 = true := by decide +kernel
  simp only [chkB3_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 18, r2, r3, r4, r5]) - hH (keyL [3, 18, r2, r3, r4, r5]) +
      hV (keyT [3, 18, r2, r3, r4, r5]) - hV (keyB [3, 18, r2, r3, r4, r5]) + FzF zq [3, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_18 :
    ∀ r2, r2 < 64 → allowed (code3 3 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 18, r2, r3, r4, r5]) - hH (keyL [3, 18, r2, r3, r4, r5]) +
      hV (keyT [3, 18, r2, r3, r4, r5]) - hV (keyB [3, 18, r2, r3, r4, r5]) + FzF zq [3, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_18 = true := by decide +kernel
  simp only [chkB3_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 19, r2, r3, r4, r5]) - hH (keyL [3, 19, r2, r3, r4, r5]) +
      hV (keyT [3, 19, r2, r3, r4, r5]) - hV (keyB [3, 19, r2, r3, r4, r5]) + FzF zq [3, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_19 :
    ∀ r2, r2 < 64 → allowed (code3 3 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 19, r2, r3, r4, r5]) - hH (keyL [3, 19, r2, r3, r4, r5]) +
      hV (keyT [3, 19, r2, r3, r4, r5]) - hV (keyB [3, 19, r2, r3, r4, r5]) + FzF zq [3, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_19 = true := by decide +kernel
  simp only [chkB3_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 20, r2, r3, r4, r5]) - hH (keyL [3, 20, r2, r3, r4, r5]) +
      hV (keyT [3, 20, r2, r3, r4, r5]) - hV (keyB [3, 20, r2, r3, r4, r5]) + FzF zq [3, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_20 :
    ∀ r2, r2 < 64 → allowed (code3 3 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 20, r2, r3, r4, r5]) - hH (keyL [3, 20, r2, r3, r4, r5]) +
      hV (keyT [3, 20, r2, r3, r4, r5]) - hV (keyB [3, 20, r2, r3, r4, r5]) + FzF zq [3, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_20 = true := by decide +kernel
  simp only [chkB3_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 21, r2, r3, r4, r5]) - hH (keyL [3, 21, r2, r3, r4, r5]) +
      hV (keyT [3, 21, r2, r3, r4, r5]) - hV (keyB [3, 21, r2, r3, r4, r5]) + FzF zq [3, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_21 :
    ∀ r2, r2 < 64 → allowed (code3 3 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 21, r2, r3, r4, r5]) - hH (keyL [3, 21, r2, r3, r4, r5]) +
      hV (keyT [3, 21, r2, r3, r4, r5]) - hV (keyB [3, 21, r2, r3, r4, r5]) + FzF zq [3, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_21 = true := by decide +kernel
  simp only [chkB3_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 22, r2, r3, r4, r5]) - hH (keyL [3, 22, r2, r3, r4, r5]) +
      hV (keyT [3, 22, r2, r3, r4, r5]) - hV (keyB [3, 22, r2, r3, r4, r5]) + FzF zq [3, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_22 :
    ∀ r2, r2 < 64 → allowed (code3 3 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 22, r2, r3, r4, r5]) - hH (keyL [3, 22, r2, r3, r4, r5]) +
      hV (keyT [3, 22, r2, r3, r4, r5]) - hV (keyB [3, 22, r2, r3, r4, r5]) + FzF zq [3, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_22 = true := by decide +kernel
  simp only [chkB3_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 23, r2, r3, r4, r5]) - hH (keyL [3, 23, r2, r3, r4, r5]) +
      hV (keyT [3, 23, r2, r3, r4, r5]) - hV (keyB [3, 23, r2, r3, r4, r5]) + FzF zq [3, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_23 :
    ∀ r2, r2 < 64 → allowed (code3 3 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 23, r2, r3, r4, r5]) - hH (keyL [3, 23, r2, r3, r4, r5]) +
      hV (keyT [3, 23, r2, r3, r4, r5]) - hV (keyB [3, 23, r2, r3, r4, r5]) + FzF zq [3, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_23 = true := by decide +kernel
  simp only [chkB3_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 24, r2, r3, r4, r5]) - hH (keyL [3, 24, r2, r3, r4, r5]) +
      hV (keyT [3, 24, r2, r3, r4, r5]) - hV (keyB [3, 24, r2, r3, r4, r5]) + FzF zq [3, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_24 :
    ∀ r2, r2 < 64 → allowed (code3 3 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 24, r2, r3, r4, r5]) - hH (keyL [3, 24, r2, r3, r4, r5]) +
      hV (keyT [3, 24, r2, r3, r4, r5]) - hV (keyB [3, 24, r2, r3, r4, r5]) + FzF zq [3, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_24 = true := by decide +kernel
  simp only [chkB3_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 25, r2, r3, r4, r5]) - hH (keyL [3, 25, r2, r3, r4, r5]) +
      hV (keyT [3, 25, r2, r3, r4, r5]) - hV (keyB [3, 25, r2, r3, r4, r5]) + FzF zq [3, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_25 :
    ∀ r2, r2 < 64 → allowed (code3 3 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 25, r2, r3, r4, r5]) - hH (keyL [3, 25, r2, r3, r4, r5]) +
      hV (keyT [3, 25, r2, r3, r4, r5]) - hV (keyB [3, 25, r2, r3, r4, r5]) + FzF zq [3, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_25 = true := by decide +kernel
  simp only [chkB3_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 26, r2, r3, r4, r5]) - hH (keyL [3, 26, r2, r3, r4, r5]) +
      hV (keyT [3, 26, r2, r3, r4, r5]) - hV (keyB [3, 26, r2, r3, r4, r5]) + FzF zq [3, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_26 :
    ∀ r2, r2 < 64 → allowed (code3 3 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 26, r2, r3, r4, r5]) - hH (keyL [3, 26, r2, r3, r4, r5]) +
      hV (keyT [3, 26, r2, r3, r4, r5]) - hV (keyB [3, 26, r2, r3, r4, r5]) + FzF zq [3, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_26 = true := by decide +kernel
  simp only [chkB3_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 27, r2, r3, r4, r5]) - hH (keyL [3, 27, r2, r3, r4, r5]) +
      hV (keyT [3, 27, r2, r3, r4, r5]) - hV (keyB [3, 27, r2, r3, r4, r5]) + FzF zq [3, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_27 :
    ∀ r2, r2 < 64 → allowed (code3 3 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 27, r2, r3, r4, r5]) - hH (keyL [3, 27, r2, r3, r4, r5]) +
      hV (keyT [3, 27, r2, r3, r4, r5]) - hV (keyB [3, 27, r2, r3, r4, r5]) + FzF zq [3, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_27 = true := by decide +kernel
  simp only [chkB3_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 28, r2, r3, r4, r5]) - hH (keyL [3, 28, r2, r3, r4, r5]) +
      hV (keyT [3, 28, r2, r3, r4, r5]) - hV (keyB [3, 28, r2, r3, r4, r5]) + FzF zq [3, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_28 :
    ∀ r2, r2 < 64 → allowed (code3 3 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 28, r2, r3, r4, r5]) - hH (keyL [3, 28, r2, r3, r4, r5]) +
      hV (keyT [3, 28, r2, r3, r4, r5]) - hV (keyB [3, 28, r2, r3, r4, r5]) + FzF zq [3, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_28 = true := by decide +kernel
  simp only [chkB3_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 29, r2, r3, r4, r5]) - hH (keyL [3, 29, r2, r3, r4, r5]) +
      hV (keyT [3, 29, r2, r3, r4, r5]) - hV (keyB [3, 29, r2, r3, r4, r5]) + FzF zq [3, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_29 :
    ∀ r2, r2 < 64 → allowed (code3 3 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 29, r2, r3, r4, r5]) - hH (keyL [3, 29, r2, r3, r4, r5]) +
      hV (keyT [3, 29, r2, r3, r4, r5]) - hV (keyB [3, 29, r2, r3, r4, r5]) + FzF zq [3, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_29 = true := by decide +kernel
  simp only [chkB3_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 30, r2, r3, r4, r5]) - hH (keyL [3, 30, r2, r3, r4, r5]) +
      hV (keyT [3, 30, r2, r3, r4, r5]) - hV (keyB [3, 30, r2, r3, r4, r5]) + FzF zq [3, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_30 :
    ∀ r2, r2 < 64 → allowed (code3 3 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 30, r2, r3, r4, r5]) - hH (keyL [3, 30, r2, r3, r4, r5]) +
      hV (keyT [3, 30, r2, r3, r4, r5]) - hV (keyB [3, 30, r2, r3, r4, r5]) + FzF zq [3, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_30 = true := by decide +kernel
  simp only [chkB3_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 31, r2, r3, r4, r5]) - hH (keyL [3, 31, r2, r3, r4, r5]) +
      hV (keyT [3, 31, r2, r3, r4, r5]) - hV (keyB [3, 31, r2, r3, r4, r5]) + FzF zq [3, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_31 :
    ∀ r2, r2 < 64 → allowed (code3 3 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 31, r2, r3, r4, r5]) - hH (keyL [3, 31, r2, r3, r4, r5]) +
      hV (keyT [3, 31, r2, r3, r4, r5]) - hV (keyB [3, 31, r2, r3, r4, r5]) + FzF zq [3, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_31 = true := by decide +kernel
  simp only [chkB3_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 32, r2, r3, r4, r5]) - hH (keyL [3, 32, r2, r3, r4, r5]) +
      hV (keyT [3, 32, r2, r3, r4, r5]) - hV (keyB [3, 32, r2, r3, r4, r5]) + FzF zq [3, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_32 :
    ∀ r2, r2 < 64 → allowed (code3 3 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 32, r2, r3, r4, r5]) - hH (keyL [3, 32, r2, r3, r4, r5]) +
      hV (keyT [3, 32, r2, r3, r4, r5]) - hV (keyB [3, 32, r2, r3, r4, r5]) + FzF zq [3, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_32 = true := by decide +kernel
  simp only [chkB3_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 33, r2, r3, r4, r5]) - hH (keyL [3, 33, r2, r3, r4, r5]) +
      hV (keyT [3, 33, r2, r3, r4, r5]) - hV (keyB [3, 33, r2, r3, r4, r5]) + FzF zq [3, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_33 :
    ∀ r2, r2 < 64 → allowed (code3 3 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 33, r2, r3, r4, r5]) - hH (keyL [3, 33, r2, r3, r4, r5]) +
      hV (keyT [3, 33, r2, r3, r4, r5]) - hV (keyB [3, 33, r2, r3, r4, r5]) + FzF zq [3, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_33 = true := by decide +kernel
  simp only [chkB3_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 34, r2, r3, r4, r5]) - hH (keyL [3, 34, r2, r3, r4, r5]) +
      hV (keyT [3, 34, r2, r3, r4, r5]) - hV (keyB [3, 34, r2, r3, r4, r5]) + FzF zq [3, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_34 :
    ∀ r2, r2 < 64 → allowed (code3 3 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 34, r2, r3, r4, r5]) - hH (keyL [3, 34, r2, r3, r4, r5]) +
      hV (keyT [3, 34, r2, r3, r4, r5]) - hV (keyB [3, 34, r2, r3, r4, r5]) + FzF zq [3, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_34 = true := by decide +kernel
  simp only [chkB3_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 35, r2, r3, r4, r5]) - hH (keyL [3, 35, r2, r3, r4, r5]) +
      hV (keyT [3, 35, r2, r3, r4, r5]) - hV (keyB [3, 35, r2, r3, r4, r5]) + FzF zq [3, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_35 :
    ∀ r2, r2 < 64 → allowed (code3 3 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 35, r2, r3, r4, r5]) - hH (keyL [3, 35, r2, r3, r4, r5]) +
      hV (keyT [3, 35, r2, r3, r4, r5]) - hV (keyB [3, 35, r2, r3, r4, r5]) + FzF zq [3, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_35 = true := by decide +kernel
  simp only [chkB3_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 36, r2, r3, r4, r5]) - hH (keyL [3, 36, r2, r3, r4, r5]) +
      hV (keyT [3, 36, r2, r3, r4, r5]) - hV (keyB [3, 36, r2, r3, r4, r5]) + FzF zq [3, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_36 :
    ∀ r2, r2 < 64 → allowed (code3 3 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 36, r2, r3, r4, r5]) - hH (keyL [3, 36, r2, r3, r4, r5]) +
      hV (keyT [3, 36, r2, r3, r4, r5]) - hV (keyB [3, 36, r2, r3, r4, r5]) + FzF zq [3, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_36 = true := by decide +kernel
  simp only [chkB3_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 37, r2, r3, r4, r5]) - hH (keyL [3, 37, r2, r3, r4, r5]) +
      hV (keyT [3, 37, r2, r3, r4, r5]) - hV (keyB [3, 37, r2, r3, r4, r5]) + FzF zq [3, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_37 :
    ∀ r2, r2 < 64 → allowed (code3 3 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 37, r2, r3, r4, r5]) - hH (keyL [3, 37, r2, r3, r4, r5]) +
      hV (keyT [3, 37, r2, r3, r4, r5]) - hV (keyB [3, 37, r2, r3, r4, r5]) + FzF zq [3, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_37 = true := by decide +kernel
  simp only [chkB3_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 38, r2, r3, r4, r5]) - hH (keyL [3, 38, r2, r3, r4, r5]) +
      hV (keyT [3, 38, r2, r3, r4, r5]) - hV (keyB [3, 38, r2, r3, r4, r5]) + FzF zq [3, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_38 :
    ∀ r2, r2 < 64 → allowed (code3 3 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 38, r2, r3, r4, r5]) - hH (keyL [3, 38, r2, r3, r4, r5]) +
      hV (keyT [3, 38, r2, r3, r4, r5]) - hV (keyB [3, 38, r2, r3, r4, r5]) + FzF zq [3, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_38 = true := by decide +kernel
  simp only [chkB3_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 39, r2, r3, r4, r5]) - hH (keyL [3, 39, r2, r3, r4, r5]) +
      hV (keyT [3, 39, r2, r3, r4, r5]) - hV (keyB [3, 39, r2, r3, r4, r5]) + FzF zq [3, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_39 :
    ∀ r2, r2 < 64 → allowed (code3 3 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 39, r2, r3, r4, r5]) - hH (keyL [3, 39, r2, r3, r4, r5]) +
      hV (keyT [3, 39, r2, r3, r4, r5]) - hV (keyB [3, 39, r2, r3, r4, r5]) + FzF zq [3, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_39 = true := by decide +kernel
  simp only [chkB3_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 40, r2, r3, r4, r5]) - hH (keyL [3, 40, r2, r3, r4, r5]) +
      hV (keyT [3, 40, r2, r3, r4, r5]) - hV (keyB [3, 40, r2, r3, r4, r5]) + FzF zq [3, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_40 :
    ∀ r2, r2 < 64 → allowed (code3 3 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 40, r2, r3, r4, r5]) - hH (keyL [3, 40, r2, r3, r4, r5]) +
      hV (keyT [3, 40, r2, r3, r4, r5]) - hV (keyB [3, 40, r2, r3, r4, r5]) + FzF zq [3, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_40 = true := by decide +kernel
  simp only [chkB3_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 41, r2, r3, r4, r5]) - hH (keyL [3, 41, r2, r3, r4, r5]) +
      hV (keyT [3, 41, r2, r3, r4, r5]) - hV (keyB [3, 41, r2, r3, r4, r5]) + FzF zq [3, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_41 :
    ∀ r2, r2 < 64 → allowed (code3 3 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 41, r2, r3, r4, r5]) - hH (keyL [3, 41, r2, r3, r4, r5]) +
      hV (keyT [3, 41, r2, r3, r4, r5]) - hV (keyB [3, 41, r2, r3, r4, r5]) + FzF zq [3, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_41 = true := by decide +kernel
  simp only [chkB3_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 42, r2, r3, r4, r5]) - hH (keyL [3, 42, r2, r3, r4, r5]) +
      hV (keyT [3, 42, r2, r3, r4, r5]) - hV (keyB [3, 42, r2, r3, r4, r5]) + FzF zq [3, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_42 :
    ∀ r2, r2 < 64 → allowed (code3 3 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 42, r2, r3, r4, r5]) - hH (keyL [3, 42, r2, r3, r4, r5]) +
      hV (keyT [3, 42, r2, r3, r4, r5]) - hV (keyB [3, 42, r2, r3, r4, r5]) + FzF zq [3, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_42 = true := by decide +kernel
  simp only [chkB3_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 43, r2, r3, r4, r5]) - hH (keyL [3, 43, r2, r3, r4, r5]) +
      hV (keyT [3, 43, r2, r3, r4, r5]) - hV (keyB [3, 43, r2, r3, r4, r5]) + FzF zq [3, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_43 :
    ∀ r2, r2 < 64 → allowed (code3 3 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 43, r2, r3, r4, r5]) - hH (keyL [3, 43, r2, r3, r4, r5]) +
      hV (keyT [3, 43, r2, r3, r4, r5]) - hV (keyB [3, 43, r2, r3, r4, r5]) + FzF zq [3, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_43 = true := by decide +kernel
  simp only [chkB3_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 44, r2, r3, r4, r5]) - hH (keyL [3, 44, r2, r3, r4, r5]) +
      hV (keyT [3, 44, r2, r3, r4, r5]) - hV (keyB [3, 44, r2, r3, r4, r5]) + FzF zq [3, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_44 :
    ∀ r2, r2 < 64 → allowed (code3 3 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 44, r2, r3, r4, r5]) - hH (keyL [3, 44, r2, r3, r4, r5]) +
      hV (keyT [3, 44, r2, r3, r4, r5]) - hV (keyB [3, 44, r2, r3, r4, r5]) + FzF zq [3, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_44 = true := by decide +kernel
  simp only [chkB3_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 45, r2, r3, r4, r5]) - hH (keyL [3, 45, r2, r3, r4, r5]) +
      hV (keyT [3, 45, r2, r3, r4, r5]) - hV (keyB [3, 45, r2, r3, r4, r5]) + FzF zq [3, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_45 :
    ∀ r2, r2 < 64 → allowed (code3 3 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 45, r2, r3, r4, r5]) - hH (keyL [3, 45, r2, r3, r4, r5]) +
      hV (keyT [3, 45, r2, r3, r4, r5]) - hV (keyB [3, 45, r2, r3, r4, r5]) + FzF zq [3, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_45 = true := by decide +kernel
  simp only [chkB3_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 46, r2, r3, r4, r5]) - hH (keyL [3, 46, r2, r3, r4, r5]) +
      hV (keyT [3, 46, r2, r3, r4, r5]) - hV (keyB [3, 46, r2, r3, r4, r5]) + FzF zq [3, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_46 :
    ∀ r2, r2 < 64 → allowed (code3 3 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 46, r2, r3, r4, r5]) - hH (keyL [3, 46, r2, r3, r4, r5]) +
      hV (keyT [3, 46, r2, r3, r4, r5]) - hV (keyB [3, 46, r2, r3, r4, r5]) + FzF zq [3, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_46 = true := by decide +kernel
  simp only [chkB3_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 47, r2, r3, r4, r5]) - hH (keyL [3, 47, r2, r3, r4, r5]) +
      hV (keyT [3, 47, r2, r3, r4, r5]) - hV (keyB [3, 47, r2, r3, r4, r5]) + FzF zq [3, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_47 :
    ∀ r2, r2 < 64 → allowed (code3 3 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 47, r2, r3, r4, r5]) - hH (keyL [3, 47, r2, r3, r4, r5]) +
      hV (keyT [3, 47, r2, r3, r4, r5]) - hV (keyB [3, 47, r2, r3, r4, r5]) + FzF zq [3, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_47 = true := by decide +kernel
  simp only [chkB3_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 48, r2, r3, r4, r5]) - hH (keyL [3, 48, r2, r3, r4, r5]) +
      hV (keyT [3, 48, r2, r3, r4, r5]) - hV (keyB [3, 48, r2, r3, r4, r5]) + FzF zq [3, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_48 :
    ∀ r2, r2 < 64 → allowed (code3 3 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 48, r2, r3, r4, r5]) - hH (keyL [3, 48, r2, r3, r4, r5]) +
      hV (keyT [3, 48, r2, r3, r4, r5]) - hV (keyB [3, 48, r2, r3, r4, r5]) + FzF zq [3, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_48 = true := by decide +kernel
  simp only [chkB3_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 49, r2, r3, r4, r5]) - hH (keyL [3, 49, r2, r3, r4, r5]) +
      hV (keyT [3, 49, r2, r3, r4, r5]) - hV (keyB [3, 49, r2, r3, r4, r5]) + FzF zq [3, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_49 :
    ∀ r2, r2 < 64 → allowed (code3 3 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 49, r2, r3, r4, r5]) - hH (keyL [3, 49, r2, r3, r4, r5]) +
      hV (keyT [3, 49, r2, r3, r4, r5]) - hV (keyB [3, 49, r2, r3, r4, r5]) + FzF zq [3, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_49 = true := by decide +kernel
  simp only [chkB3_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 50, r2, r3, r4, r5]) - hH (keyL [3, 50, r2, r3, r4, r5]) +
      hV (keyT [3, 50, r2, r3, r4, r5]) - hV (keyB [3, 50, r2, r3, r4, r5]) + FzF zq [3, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_50 :
    ∀ r2, r2 < 64 → allowed (code3 3 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 50, r2, r3, r4, r5]) - hH (keyL [3, 50, r2, r3, r4, r5]) +
      hV (keyT [3, 50, r2, r3, r4, r5]) - hV (keyB [3, 50, r2, r3, r4, r5]) + FzF zq [3, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_50 = true := by decide +kernel
  simp only [chkB3_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 51, r2, r3, r4, r5]) - hH (keyL [3, 51, r2, r3, r4, r5]) +
      hV (keyT [3, 51, r2, r3, r4, r5]) - hV (keyB [3, 51, r2, r3, r4, r5]) + FzF zq [3, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_51 :
    ∀ r2, r2 < 64 → allowed (code3 3 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 51, r2, r3, r4, r5]) - hH (keyL [3, 51, r2, r3, r4, r5]) +
      hV (keyT [3, 51, r2, r3, r4, r5]) - hV (keyB [3, 51, r2, r3, r4, r5]) + FzF zq [3, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_51 = true := by decide +kernel
  simp only [chkB3_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 52, r2, r3, r4, r5]) - hH (keyL [3, 52, r2, r3, r4, r5]) +
      hV (keyT [3, 52, r2, r3, r4, r5]) - hV (keyB [3, 52, r2, r3, r4, r5]) + FzF zq [3, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_52 :
    ∀ r2, r2 < 64 → allowed (code3 3 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 52, r2, r3, r4, r5]) - hH (keyL [3, 52, r2, r3, r4, r5]) +
      hV (keyT [3, 52, r2, r3, r4, r5]) - hV (keyB [3, 52, r2, r3, r4, r5]) + FzF zq [3, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_52 = true := by decide +kernel
  simp only [chkB3_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 53, r2, r3, r4, r5]) - hH (keyL [3, 53, r2, r3, r4, r5]) +
      hV (keyT [3, 53, r2, r3, r4, r5]) - hV (keyB [3, 53, r2, r3, r4, r5]) + FzF zq [3, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_53 :
    ∀ r2, r2 < 64 → allowed (code3 3 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 53, r2, r3, r4, r5]) - hH (keyL [3, 53, r2, r3, r4, r5]) +
      hV (keyT [3, 53, r2, r3, r4, r5]) - hV (keyB [3, 53, r2, r3, r4, r5]) + FzF zq [3, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_53 = true := by decide +kernel
  simp only [chkB3_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 54, r2, r3, r4, r5]) - hH (keyL [3, 54, r2, r3, r4, r5]) +
      hV (keyT [3, 54, r2, r3, r4, r5]) - hV (keyB [3, 54, r2, r3, r4, r5]) + FzF zq [3, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_54 :
    ∀ r2, r2 < 64 → allowed (code3 3 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 54, r2, r3, r4, r5]) - hH (keyL [3, 54, r2, r3, r4, r5]) +
      hV (keyT [3, 54, r2, r3, r4, r5]) - hV (keyB [3, 54, r2, r3, r4, r5]) + FzF zq [3, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_54 = true := by decide +kernel
  simp only [chkB3_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 55, r2, r3, r4, r5]) - hH (keyL [3, 55, r2, r3, r4, r5]) +
      hV (keyT [3, 55, r2, r3, r4, r5]) - hV (keyB [3, 55, r2, r3, r4, r5]) + FzF zq [3, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_55 :
    ∀ r2, r2 < 64 → allowed (code3 3 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 55, r2, r3, r4, r5]) - hH (keyL [3, 55, r2, r3, r4, r5]) +
      hV (keyT [3, 55, r2, r3, r4, r5]) - hV (keyB [3, 55, r2, r3, r4, r5]) + FzF zq [3, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_55 = true := by decide +kernel
  simp only [chkB3_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 56, r2, r3, r4, r5]) - hH (keyL [3, 56, r2, r3, r4, r5]) +
      hV (keyT [3, 56, r2, r3, r4, r5]) - hV (keyB [3, 56, r2, r3, r4, r5]) + FzF zq [3, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_56 :
    ∀ r2, r2 < 64 → allowed (code3 3 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 56, r2, r3, r4, r5]) - hH (keyL [3, 56, r2, r3, r4, r5]) +
      hV (keyT [3, 56, r2, r3, r4, r5]) - hV (keyB [3, 56, r2, r3, r4, r5]) + FzF zq [3, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_56 = true := by decide +kernel
  simp only [chkB3_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 57, r2, r3, r4, r5]) - hH (keyL [3, 57, r2, r3, r4, r5]) +
      hV (keyT [3, 57, r2, r3, r4, r5]) - hV (keyB [3, 57, r2, r3, r4, r5]) + FzF zq [3, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_57 :
    ∀ r2, r2 < 64 → allowed (code3 3 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 57, r2, r3, r4, r5]) - hH (keyL [3, 57, r2, r3, r4, r5]) +
      hV (keyT [3, 57, r2, r3, r4, r5]) - hV (keyB [3, 57, r2, r3, r4, r5]) + FzF zq [3, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_57 = true := by decide +kernel
  simp only [chkB3_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 58, r2, r3, r4, r5]) - hH (keyL [3, 58, r2, r3, r4, r5]) +
      hV (keyT [3, 58, r2, r3, r4, r5]) - hV (keyB [3, 58, r2, r3, r4, r5]) + FzF zq [3, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_58 :
    ∀ r2, r2 < 64 → allowed (code3 3 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 58, r2, r3, r4, r5]) - hH (keyL [3, 58, r2, r3, r4, r5]) +
      hV (keyT [3, 58, r2, r3, r4, r5]) - hV (keyB [3, 58, r2, r3, r4, r5]) + FzF zq [3, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_58 = true := by decide +kernel
  simp only [chkB3_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 59, r2, r3, r4, r5]) - hH (keyL [3, 59, r2, r3, r4, r5]) +
      hV (keyT [3, 59, r2, r3, r4, r5]) - hV (keyB [3, 59, r2, r3, r4, r5]) + FzF zq [3, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_59 :
    ∀ r2, r2 < 64 → allowed (code3 3 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 59, r2, r3, r4, r5]) - hH (keyL [3, 59, r2, r3, r4, r5]) +
      hV (keyT [3, 59, r2, r3, r4, r5]) - hV (keyB [3, 59, r2, r3, r4, r5]) + FzF zq [3, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_59 = true := by decide +kernel
  simp only [chkB3_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 60, r2, r3, r4, r5]) - hH (keyL [3, 60, r2, r3, r4, r5]) +
      hV (keyT [3, 60, r2, r3, r4, r5]) - hV (keyB [3, 60, r2, r3, r4, r5]) + FzF zq [3, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_60 :
    ∀ r2, r2 < 64 → allowed (code3 3 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 60, r2, r3, r4, r5]) - hH (keyL [3, 60, r2, r3, r4, r5]) +
      hV (keyT [3, 60, r2, r3, r4, r5]) - hV (keyB [3, 60, r2, r3, r4, r5]) + FzF zq [3, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_60 = true := by decide +kernel
  simp only [chkB3_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 61, r2, r3, r4, r5]) - hH (keyL [3, 61, r2, r3, r4, r5]) +
      hV (keyT [3, 61, r2, r3, r4, r5]) - hV (keyB [3, 61, r2, r3, r4, r5]) + FzF zq [3, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_61 :
    ∀ r2, r2 < 64 → allowed (code3 3 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 61, r2, r3, r4, r5]) - hH (keyL [3, 61, r2, r3, r4, r5]) +
      hV (keyT [3, 61, r2, r3, r4, r5]) - hV (keyB [3, 61, r2, r3, r4, r5]) + FzF zq [3, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_61 = true := by decide +kernel
  simp only [chkB3_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 62, r2, r3, r4, r5]) - hH (keyL [3, 62, r2, r3, r4, r5]) +
      hV (keyT [3, 62, r2, r3, r4, r5]) - hV (keyB [3, 62, r2, r3, r4, r5]) + FzF zq [3, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_62 :
    ∀ r2, r2 < 64 → allowed (code3 3 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 62, r2, r3, r4, r5]) - hH (keyL [3, 62, r2, r3, r4, r5]) +
      hV (keyT [3, 62, r2, r3, r4, r5]) - hV (keyB [3, 62, r2, r3, r4, r5]) + FzF zq [3, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_62 = true := by decide +kernel
  simp only [chkB3_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB3_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 3 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [3, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 63, r2, r3, r4, r5]) - hH (keyL [3, 63, r2, r3, r4, r5]) +
      hV (keyT [3, 63, r2, r3, r4, r5]) - hV (keyB [3, 63, r2, r3, r4, r5]) + FzF zq [3, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk3_63 :
    ∀ r2, r2 < 64 → allowed (code3 3 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, 63, r2, r3, r4, r5]) - hH (keyL [3, 63, r2, r3, r4, r5]) +
      hV (keyT [3, 63, r2, r3, r4, r5]) - hV (keyB [3, 63, r2, r3, r4, r5]) + FzF zq [3, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB3_63 = true := by decide +kernel
  simp only [chkB3_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 3 satisfies the certificate inequality. -/
theorem chk3 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 3 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [3, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [3, r1, r2, r3, r4, r5]) - hH (keyL [3, r1, r2, r3, r4, r5]) +
      hV (keyT [3, r1, r2, r3, r4, r5]) - hV (keyB [3, r1, r2, r3, r4, r5]) + FzF zq [3, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk3_0
  · exact chk3_1
  · exact chk3_2
  · exact chk3_3
  · exact chk3_4
  · exact chk3_5
  · exact chk3_6
  · exact chk3_7
  · exact chk3_8
  · exact chk3_9
  · exact chk3_10
  · exact chk3_11
  · exact chk3_12
  · exact chk3_13
  · exact chk3_14
  · exact chk3_15
  · exact chk3_16
  · exact chk3_17
  · exact chk3_18
  · exact chk3_19
  · exact chk3_20
  · exact chk3_21
  · exact chk3_22
  · exact chk3_23
  · exact chk3_24
  · exact chk3_25
  · exact chk3_26
  · exact chk3_27
  · exact chk3_28
  · exact chk3_29
  · exact chk3_30
  · exact chk3_31
  · exact chk3_32
  · exact chk3_33
  · exact chk3_34
  · exact chk3_35
  · exact chk3_36
  · exact chk3_37
  · exact chk3_38
  · exact chk3_39
  · exact chk3_40
  · exact chk3_41
  · exact chk3_42
  · exact chk3_43
  · exact chk3_44
  · exact chk3_45
  · exact chk3_46
  · exact chk3_47
  · exact chk3_48
  · exact chk3_49
  · exact chk3_50
  · exact chk3_51
  · exact chk3_52
  · exact chk3_53
  · exact chk3_54
  · exact chk3_55
  · exact chk3_56
  · exact chk3_57
  · exact chk3_58
  · exact chk3_59
  · exact chk3_60
  · exact chk3_61
  · exact chk3_62
  · exact chk3_63

end ThinCoupled.Proto6
