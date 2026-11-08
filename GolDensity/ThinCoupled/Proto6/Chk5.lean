import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB5_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 0, r2, r3, r4, r5]) - hH (keyL [5, 0, r2, r3, r4, r5]) +
      hV (keyT [5, 0, r2, r3, r4, r5]) - hV (keyB [5, 0, r2, r3, r4, r5]) + FzF zq [5, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_0 :
    ∀ r2, r2 < 64 → allowed (code3 5 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 0, r2, r3, r4, r5]) - hH (keyL [5, 0, r2, r3, r4, r5]) +
      hV (keyT [5, 0, r2, r3, r4, r5]) - hV (keyB [5, 0, r2, r3, r4, r5]) + FzF zq [5, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_0 = true := by decide +kernel
  simp only [chkB5_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 1, r2, r3, r4, r5]) - hH (keyL [5, 1, r2, r3, r4, r5]) +
      hV (keyT [5, 1, r2, r3, r4, r5]) - hV (keyB [5, 1, r2, r3, r4, r5]) + FzF zq [5, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_1 :
    ∀ r2, r2 < 64 → allowed (code3 5 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 1, r2, r3, r4, r5]) - hH (keyL [5, 1, r2, r3, r4, r5]) +
      hV (keyT [5, 1, r2, r3, r4, r5]) - hV (keyB [5, 1, r2, r3, r4, r5]) + FzF zq [5, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_1 = true := by decide +kernel
  simp only [chkB5_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 2, r2, r3, r4, r5]) - hH (keyL [5, 2, r2, r3, r4, r5]) +
      hV (keyT [5, 2, r2, r3, r4, r5]) - hV (keyB [5, 2, r2, r3, r4, r5]) + FzF zq [5, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_2 :
    ∀ r2, r2 < 64 → allowed (code3 5 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 2, r2, r3, r4, r5]) - hH (keyL [5, 2, r2, r3, r4, r5]) +
      hV (keyT [5, 2, r2, r3, r4, r5]) - hV (keyB [5, 2, r2, r3, r4, r5]) + FzF zq [5, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_2 = true := by decide +kernel
  simp only [chkB5_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 3, r2, r3, r4, r5]) - hH (keyL [5, 3, r2, r3, r4, r5]) +
      hV (keyT [5, 3, r2, r3, r4, r5]) - hV (keyB [5, 3, r2, r3, r4, r5]) + FzF zq [5, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_3 :
    ∀ r2, r2 < 64 → allowed (code3 5 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 3, r2, r3, r4, r5]) - hH (keyL [5, 3, r2, r3, r4, r5]) +
      hV (keyT [5, 3, r2, r3, r4, r5]) - hV (keyB [5, 3, r2, r3, r4, r5]) + FzF zq [5, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_3 = true := by decide +kernel
  simp only [chkB5_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 4, r2, r3, r4, r5]) - hH (keyL [5, 4, r2, r3, r4, r5]) +
      hV (keyT [5, 4, r2, r3, r4, r5]) - hV (keyB [5, 4, r2, r3, r4, r5]) + FzF zq [5, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_4 :
    ∀ r2, r2 < 64 → allowed (code3 5 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 4, r2, r3, r4, r5]) - hH (keyL [5, 4, r2, r3, r4, r5]) +
      hV (keyT [5, 4, r2, r3, r4, r5]) - hV (keyB [5, 4, r2, r3, r4, r5]) + FzF zq [5, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_4 = true := by decide +kernel
  simp only [chkB5_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 5, r2, r3, r4, r5]) - hH (keyL [5, 5, r2, r3, r4, r5]) +
      hV (keyT [5, 5, r2, r3, r4, r5]) - hV (keyB [5, 5, r2, r3, r4, r5]) + FzF zq [5, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_5 :
    ∀ r2, r2 < 64 → allowed (code3 5 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 5, r2, r3, r4, r5]) - hH (keyL [5, 5, r2, r3, r4, r5]) +
      hV (keyT [5, 5, r2, r3, r4, r5]) - hV (keyB [5, 5, r2, r3, r4, r5]) + FzF zq [5, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_5 = true := by decide +kernel
  simp only [chkB5_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 6, r2, r3, r4, r5]) - hH (keyL [5, 6, r2, r3, r4, r5]) +
      hV (keyT [5, 6, r2, r3, r4, r5]) - hV (keyB [5, 6, r2, r3, r4, r5]) + FzF zq [5, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_6 :
    ∀ r2, r2 < 64 → allowed (code3 5 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 6, r2, r3, r4, r5]) - hH (keyL [5, 6, r2, r3, r4, r5]) +
      hV (keyT [5, 6, r2, r3, r4, r5]) - hV (keyB [5, 6, r2, r3, r4, r5]) + FzF zq [5, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_6 = true := by decide +kernel
  simp only [chkB5_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 7, r2, r3, r4, r5]) - hH (keyL [5, 7, r2, r3, r4, r5]) +
      hV (keyT [5, 7, r2, r3, r4, r5]) - hV (keyB [5, 7, r2, r3, r4, r5]) + FzF zq [5, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_7 :
    ∀ r2, r2 < 64 → allowed (code3 5 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 7, r2, r3, r4, r5]) - hH (keyL [5, 7, r2, r3, r4, r5]) +
      hV (keyT [5, 7, r2, r3, r4, r5]) - hV (keyB [5, 7, r2, r3, r4, r5]) + FzF zq [5, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_7 = true := by decide +kernel
  simp only [chkB5_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 8, r2, r3, r4, r5]) - hH (keyL [5, 8, r2, r3, r4, r5]) +
      hV (keyT [5, 8, r2, r3, r4, r5]) - hV (keyB [5, 8, r2, r3, r4, r5]) + FzF zq [5, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_8 :
    ∀ r2, r2 < 64 → allowed (code3 5 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 8, r2, r3, r4, r5]) - hH (keyL [5, 8, r2, r3, r4, r5]) +
      hV (keyT [5, 8, r2, r3, r4, r5]) - hV (keyB [5, 8, r2, r3, r4, r5]) + FzF zq [5, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_8 = true := by decide +kernel
  simp only [chkB5_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 9, r2, r3, r4, r5]) - hH (keyL [5, 9, r2, r3, r4, r5]) +
      hV (keyT [5, 9, r2, r3, r4, r5]) - hV (keyB [5, 9, r2, r3, r4, r5]) + FzF zq [5, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_9 :
    ∀ r2, r2 < 64 → allowed (code3 5 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 9, r2, r3, r4, r5]) - hH (keyL [5, 9, r2, r3, r4, r5]) +
      hV (keyT [5, 9, r2, r3, r4, r5]) - hV (keyB [5, 9, r2, r3, r4, r5]) + FzF zq [5, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_9 = true := by decide +kernel
  simp only [chkB5_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 10, r2, r3, r4, r5]) - hH (keyL [5, 10, r2, r3, r4, r5]) +
      hV (keyT [5, 10, r2, r3, r4, r5]) - hV (keyB [5, 10, r2, r3, r4, r5]) + FzF zq [5, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_10 :
    ∀ r2, r2 < 64 → allowed (code3 5 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 10, r2, r3, r4, r5]) - hH (keyL [5, 10, r2, r3, r4, r5]) +
      hV (keyT [5, 10, r2, r3, r4, r5]) - hV (keyB [5, 10, r2, r3, r4, r5]) + FzF zq [5, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_10 = true := by decide +kernel
  simp only [chkB5_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 11, r2, r3, r4, r5]) - hH (keyL [5, 11, r2, r3, r4, r5]) +
      hV (keyT [5, 11, r2, r3, r4, r5]) - hV (keyB [5, 11, r2, r3, r4, r5]) + FzF zq [5, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_11 :
    ∀ r2, r2 < 64 → allowed (code3 5 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 11, r2, r3, r4, r5]) - hH (keyL [5, 11, r2, r3, r4, r5]) +
      hV (keyT [5, 11, r2, r3, r4, r5]) - hV (keyB [5, 11, r2, r3, r4, r5]) + FzF zq [5, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_11 = true := by decide +kernel
  simp only [chkB5_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 12, r2, r3, r4, r5]) - hH (keyL [5, 12, r2, r3, r4, r5]) +
      hV (keyT [5, 12, r2, r3, r4, r5]) - hV (keyB [5, 12, r2, r3, r4, r5]) + FzF zq [5, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_12 :
    ∀ r2, r2 < 64 → allowed (code3 5 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 12, r2, r3, r4, r5]) - hH (keyL [5, 12, r2, r3, r4, r5]) +
      hV (keyT [5, 12, r2, r3, r4, r5]) - hV (keyB [5, 12, r2, r3, r4, r5]) + FzF zq [5, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_12 = true := by decide +kernel
  simp only [chkB5_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 13, r2, r3, r4, r5]) - hH (keyL [5, 13, r2, r3, r4, r5]) +
      hV (keyT [5, 13, r2, r3, r4, r5]) - hV (keyB [5, 13, r2, r3, r4, r5]) + FzF zq [5, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_13 :
    ∀ r2, r2 < 64 → allowed (code3 5 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 13, r2, r3, r4, r5]) - hH (keyL [5, 13, r2, r3, r4, r5]) +
      hV (keyT [5, 13, r2, r3, r4, r5]) - hV (keyB [5, 13, r2, r3, r4, r5]) + FzF zq [5, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_13 = true := by decide +kernel
  simp only [chkB5_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 14, r2, r3, r4, r5]) - hH (keyL [5, 14, r2, r3, r4, r5]) +
      hV (keyT [5, 14, r2, r3, r4, r5]) - hV (keyB [5, 14, r2, r3, r4, r5]) + FzF zq [5, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_14 :
    ∀ r2, r2 < 64 → allowed (code3 5 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 14, r2, r3, r4, r5]) - hH (keyL [5, 14, r2, r3, r4, r5]) +
      hV (keyT [5, 14, r2, r3, r4, r5]) - hV (keyB [5, 14, r2, r3, r4, r5]) + FzF zq [5, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_14 = true := by decide +kernel
  simp only [chkB5_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 15, r2, r3, r4, r5]) - hH (keyL [5, 15, r2, r3, r4, r5]) +
      hV (keyT [5, 15, r2, r3, r4, r5]) - hV (keyB [5, 15, r2, r3, r4, r5]) + FzF zq [5, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_15 :
    ∀ r2, r2 < 64 → allowed (code3 5 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 15, r2, r3, r4, r5]) - hH (keyL [5, 15, r2, r3, r4, r5]) +
      hV (keyT [5, 15, r2, r3, r4, r5]) - hV (keyB [5, 15, r2, r3, r4, r5]) + FzF zq [5, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_15 = true := by decide +kernel
  simp only [chkB5_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 16, r2, r3, r4, r5]) - hH (keyL [5, 16, r2, r3, r4, r5]) +
      hV (keyT [5, 16, r2, r3, r4, r5]) - hV (keyB [5, 16, r2, r3, r4, r5]) + FzF zq [5, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_16 :
    ∀ r2, r2 < 64 → allowed (code3 5 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 16, r2, r3, r4, r5]) - hH (keyL [5, 16, r2, r3, r4, r5]) +
      hV (keyT [5, 16, r2, r3, r4, r5]) - hV (keyB [5, 16, r2, r3, r4, r5]) + FzF zq [5, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_16 = true := by decide +kernel
  simp only [chkB5_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 17, r2, r3, r4, r5]) - hH (keyL [5, 17, r2, r3, r4, r5]) +
      hV (keyT [5, 17, r2, r3, r4, r5]) - hV (keyB [5, 17, r2, r3, r4, r5]) + FzF zq [5, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_17 :
    ∀ r2, r2 < 64 → allowed (code3 5 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 17, r2, r3, r4, r5]) - hH (keyL [5, 17, r2, r3, r4, r5]) +
      hV (keyT [5, 17, r2, r3, r4, r5]) - hV (keyB [5, 17, r2, r3, r4, r5]) + FzF zq [5, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_17 = true := by decide +kernel
  simp only [chkB5_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 18, r2, r3, r4, r5]) - hH (keyL [5, 18, r2, r3, r4, r5]) +
      hV (keyT [5, 18, r2, r3, r4, r5]) - hV (keyB [5, 18, r2, r3, r4, r5]) + FzF zq [5, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_18 :
    ∀ r2, r2 < 64 → allowed (code3 5 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 18, r2, r3, r4, r5]) - hH (keyL [5, 18, r2, r3, r4, r5]) +
      hV (keyT [5, 18, r2, r3, r4, r5]) - hV (keyB [5, 18, r2, r3, r4, r5]) + FzF zq [5, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_18 = true := by decide +kernel
  simp only [chkB5_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 19, r2, r3, r4, r5]) - hH (keyL [5, 19, r2, r3, r4, r5]) +
      hV (keyT [5, 19, r2, r3, r4, r5]) - hV (keyB [5, 19, r2, r3, r4, r5]) + FzF zq [5, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_19 :
    ∀ r2, r2 < 64 → allowed (code3 5 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 19, r2, r3, r4, r5]) - hH (keyL [5, 19, r2, r3, r4, r5]) +
      hV (keyT [5, 19, r2, r3, r4, r5]) - hV (keyB [5, 19, r2, r3, r4, r5]) + FzF zq [5, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_19 = true := by decide +kernel
  simp only [chkB5_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 20, r2, r3, r4, r5]) - hH (keyL [5, 20, r2, r3, r4, r5]) +
      hV (keyT [5, 20, r2, r3, r4, r5]) - hV (keyB [5, 20, r2, r3, r4, r5]) + FzF zq [5, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_20 :
    ∀ r2, r2 < 64 → allowed (code3 5 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 20, r2, r3, r4, r5]) - hH (keyL [5, 20, r2, r3, r4, r5]) +
      hV (keyT [5, 20, r2, r3, r4, r5]) - hV (keyB [5, 20, r2, r3, r4, r5]) + FzF zq [5, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_20 = true := by decide +kernel
  simp only [chkB5_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 21, r2, r3, r4, r5]) - hH (keyL [5, 21, r2, r3, r4, r5]) +
      hV (keyT [5, 21, r2, r3, r4, r5]) - hV (keyB [5, 21, r2, r3, r4, r5]) + FzF zq [5, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_21 :
    ∀ r2, r2 < 64 → allowed (code3 5 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 21, r2, r3, r4, r5]) - hH (keyL [5, 21, r2, r3, r4, r5]) +
      hV (keyT [5, 21, r2, r3, r4, r5]) - hV (keyB [5, 21, r2, r3, r4, r5]) + FzF zq [5, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_21 = true := by decide +kernel
  simp only [chkB5_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 22, r2, r3, r4, r5]) - hH (keyL [5, 22, r2, r3, r4, r5]) +
      hV (keyT [5, 22, r2, r3, r4, r5]) - hV (keyB [5, 22, r2, r3, r4, r5]) + FzF zq [5, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_22 :
    ∀ r2, r2 < 64 → allowed (code3 5 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 22, r2, r3, r4, r5]) - hH (keyL [5, 22, r2, r3, r4, r5]) +
      hV (keyT [5, 22, r2, r3, r4, r5]) - hV (keyB [5, 22, r2, r3, r4, r5]) + FzF zq [5, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_22 = true := by decide +kernel
  simp only [chkB5_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 23, r2, r3, r4, r5]) - hH (keyL [5, 23, r2, r3, r4, r5]) +
      hV (keyT [5, 23, r2, r3, r4, r5]) - hV (keyB [5, 23, r2, r3, r4, r5]) + FzF zq [5, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_23 :
    ∀ r2, r2 < 64 → allowed (code3 5 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 23, r2, r3, r4, r5]) - hH (keyL [5, 23, r2, r3, r4, r5]) +
      hV (keyT [5, 23, r2, r3, r4, r5]) - hV (keyB [5, 23, r2, r3, r4, r5]) + FzF zq [5, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_23 = true := by decide +kernel
  simp only [chkB5_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 24, r2, r3, r4, r5]) - hH (keyL [5, 24, r2, r3, r4, r5]) +
      hV (keyT [5, 24, r2, r3, r4, r5]) - hV (keyB [5, 24, r2, r3, r4, r5]) + FzF zq [5, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_24 :
    ∀ r2, r2 < 64 → allowed (code3 5 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 24, r2, r3, r4, r5]) - hH (keyL [5, 24, r2, r3, r4, r5]) +
      hV (keyT [5, 24, r2, r3, r4, r5]) - hV (keyB [5, 24, r2, r3, r4, r5]) + FzF zq [5, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_24 = true := by decide +kernel
  simp only [chkB5_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 25, r2, r3, r4, r5]) - hH (keyL [5, 25, r2, r3, r4, r5]) +
      hV (keyT [5, 25, r2, r3, r4, r5]) - hV (keyB [5, 25, r2, r3, r4, r5]) + FzF zq [5, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_25 :
    ∀ r2, r2 < 64 → allowed (code3 5 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 25, r2, r3, r4, r5]) - hH (keyL [5, 25, r2, r3, r4, r5]) +
      hV (keyT [5, 25, r2, r3, r4, r5]) - hV (keyB [5, 25, r2, r3, r4, r5]) + FzF zq [5, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_25 = true := by decide +kernel
  simp only [chkB5_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 26, r2, r3, r4, r5]) - hH (keyL [5, 26, r2, r3, r4, r5]) +
      hV (keyT [5, 26, r2, r3, r4, r5]) - hV (keyB [5, 26, r2, r3, r4, r5]) + FzF zq [5, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_26 :
    ∀ r2, r2 < 64 → allowed (code3 5 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 26, r2, r3, r4, r5]) - hH (keyL [5, 26, r2, r3, r4, r5]) +
      hV (keyT [5, 26, r2, r3, r4, r5]) - hV (keyB [5, 26, r2, r3, r4, r5]) + FzF zq [5, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_26 = true := by decide +kernel
  simp only [chkB5_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 27, r2, r3, r4, r5]) - hH (keyL [5, 27, r2, r3, r4, r5]) +
      hV (keyT [5, 27, r2, r3, r4, r5]) - hV (keyB [5, 27, r2, r3, r4, r5]) + FzF zq [5, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_27 :
    ∀ r2, r2 < 64 → allowed (code3 5 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 27, r2, r3, r4, r5]) - hH (keyL [5, 27, r2, r3, r4, r5]) +
      hV (keyT [5, 27, r2, r3, r4, r5]) - hV (keyB [5, 27, r2, r3, r4, r5]) + FzF zq [5, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_27 = true := by decide +kernel
  simp only [chkB5_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 28, r2, r3, r4, r5]) - hH (keyL [5, 28, r2, r3, r4, r5]) +
      hV (keyT [5, 28, r2, r3, r4, r5]) - hV (keyB [5, 28, r2, r3, r4, r5]) + FzF zq [5, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_28 :
    ∀ r2, r2 < 64 → allowed (code3 5 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 28, r2, r3, r4, r5]) - hH (keyL [5, 28, r2, r3, r4, r5]) +
      hV (keyT [5, 28, r2, r3, r4, r5]) - hV (keyB [5, 28, r2, r3, r4, r5]) + FzF zq [5, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_28 = true := by decide +kernel
  simp only [chkB5_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 29, r2, r3, r4, r5]) - hH (keyL [5, 29, r2, r3, r4, r5]) +
      hV (keyT [5, 29, r2, r3, r4, r5]) - hV (keyB [5, 29, r2, r3, r4, r5]) + FzF zq [5, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_29 :
    ∀ r2, r2 < 64 → allowed (code3 5 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 29, r2, r3, r4, r5]) - hH (keyL [5, 29, r2, r3, r4, r5]) +
      hV (keyT [5, 29, r2, r3, r4, r5]) - hV (keyB [5, 29, r2, r3, r4, r5]) + FzF zq [5, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_29 = true := by decide +kernel
  simp only [chkB5_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 30, r2, r3, r4, r5]) - hH (keyL [5, 30, r2, r3, r4, r5]) +
      hV (keyT [5, 30, r2, r3, r4, r5]) - hV (keyB [5, 30, r2, r3, r4, r5]) + FzF zq [5, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_30 :
    ∀ r2, r2 < 64 → allowed (code3 5 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 30, r2, r3, r4, r5]) - hH (keyL [5, 30, r2, r3, r4, r5]) +
      hV (keyT [5, 30, r2, r3, r4, r5]) - hV (keyB [5, 30, r2, r3, r4, r5]) + FzF zq [5, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_30 = true := by decide +kernel
  simp only [chkB5_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 31, r2, r3, r4, r5]) - hH (keyL [5, 31, r2, r3, r4, r5]) +
      hV (keyT [5, 31, r2, r3, r4, r5]) - hV (keyB [5, 31, r2, r3, r4, r5]) + FzF zq [5, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_31 :
    ∀ r2, r2 < 64 → allowed (code3 5 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 31, r2, r3, r4, r5]) - hH (keyL [5, 31, r2, r3, r4, r5]) +
      hV (keyT [5, 31, r2, r3, r4, r5]) - hV (keyB [5, 31, r2, r3, r4, r5]) + FzF zq [5, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_31 = true := by decide +kernel
  simp only [chkB5_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 32, r2, r3, r4, r5]) - hH (keyL [5, 32, r2, r3, r4, r5]) +
      hV (keyT [5, 32, r2, r3, r4, r5]) - hV (keyB [5, 32, r2, r3, r4, r5]) + FzF zq [5, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_32 :
    ∀ r2, r2 < 64 → allowed (code3 5 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 32, r2, r3, r4, r5]) - hH (keyL [5, 32, r2, r3, r4, r5]) +
      hV (keyT [5, 32, r2, r3, r4, r5]) - hV (keyB [5, 32, r2, r3, r4, r5]) + FzF zq [5, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_32 = true := by decide +kernel
  simp only [chkB5_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 33, r2, r3, r4, r5]) - hH (keyL [5, 33, r2, r3, r4, r5]) +
      hV (keyT [5, 33, r2, r3, r4, r5]) - hV (keyB [5, 33, r2, r3, r4, r5]) + FzF zq [5, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_33 :
    ∀ r2, r2 < 64 → allowed (code3 5 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 33, r2, r3, r4, r5]) - hH (keyL [5, 33, r2, r3, r4, r5]) +
      hV (keyT [5, 33, r2, r3, r4, r5]) - hV (keyB [5, 33, r2, r3, r4, r5]) + FzF zq [5, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_33 = true := by decide +kernel
  simp only [chkB5_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 34, r2, r3, r4, r5]) - hH (keyL [5, 34, r2, r3, r4, r5]) +
      hV (keyT [5, 34, r2, r3, r4, r5]) - hV (keyB [5, 34, r2, r3, r4, r5]) + FzF zq [5, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_34 :
    ∀ r2, r2 < 64 → allowed (code3 5 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 34, r2, r3, r4, r5]) - hH (keyL [5, 34, r2, r3, r4, r5]) +
      hV (keyT [5, 34, r2, r3, r4, r5]) - hV (keyB [5, 34, r2, r3, r4, r5]) + FzF zq [5, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_34 = true := by decide +kernel
  simp only [chkB5_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 35, r2, r3, r4, r5]) - hH (keyL [5, 35, r2, r3, r4, r5]) +
      hV (keyT [5, 35, r2, r3, r4, r5]) - hV (keyB [5, 35, r2, r3, r4, r5]) + FzF zq [5, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_35 :
    ∀ r2, r2 < 64 → allowed (code3 5 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 35, r2, r3, r4, r5]) - hH (keyL [5, 35, r2, r3, r4, r5]) +
      hV (keyT [5, 35, r2, r3, r4, r5]) - hV (keyB [5, 35, r2, r3, r4, r5]) + FzF zq [5, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_35 = true := by decide +kernel
  simp only [chkB5_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 36, r2, r3, r4, r5]) - hH (keyL [5, 36, r2, r3, r4, r5]) +
      hV (keyT [5, 36, r2, r3, r4, r5]) - hV (keyB [5, 36, r2, r3, r4, r5]) + FzF zq [5, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_36 :
    ∀ r2, r2 < 64 → allowed (code3 5 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 36, r2, r3, r4, r5]) - hH (keyL [5, 36, r2, r3, r4, r5]) +
      hV (keyT [5, 36, r2, r3, r4, r5]) - hV (keyB [5, 36, r2, r3, r4, r5]) + FzF zq [5, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_36 = true := by decide +kernel
  simp only [chkB5_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 37, r2, r3, r4, r5]) - hH (keyL [5, 37, r2, r3, r4, r5]) +
      hV (keyT [5, 37, r2, r3, r4, r5]) - hV (keyB [5, 37, r2, r3, r4, r5]) + FzF zq [5, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_37 :
    ∀ r2, r2 < 64 → allowed (code3 5 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 37, r2, r3, r4, r5]) - hH (keyL [5, 37, r2, r3, r4, r5]) +
      hV (keyT [5, 37, r2, r3, r4, r5]) - hV (keyB [5, 37, r2, r3, r4, r5]) + FzF zq [5, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_37 = true := by decide +kernel
  simp only [chkB5_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 38, r2, r3, r4, r5]) - hH (keyL [5, 38, r2, r3, r4, r5]) +
      hV (keyT [5, 38, r2, r3, r4, r5]) - hV (keyB [5, 38, r2, r3, r4, r5]) + FzF zq [5, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_38 :
    ∀ r2, r2 < 64 → allowed (code3 5 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 38, r2, r3, r4, r5]) - hH (keyL [5, 38, r2, r3, r4, r5]) +
      hV (keyT [5, 38, r2, r3, r4, r5]) - hV (keyB [5, 38, r2, r3, r4, r5]) + FzF zq [5, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_38 = true := by decide +kernel
  simp only [chkB5_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 39, r2, r3, r4, r5]) - hH (keyL [5, 39, r2, r3, r4, r5]) +
      hV (keyT [5, 39, r2, r3, r4, r5]) - hV (keyB [5, 39, r2, r3, r4, r5]) + FzF zq [5, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_39 :
    ∀ r2, r2 < 64 → allowed (code3 5 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 39, r2, r3, r4, r5]) - hH (keyL [5, 39, r2, r3, r4, r5]) +
      hV (keyT [5, 39, r2, r3, r4, r5]) - hV (keyB [5, 39, r2, r3, r4, r5]) + FzF zq [5, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_39 = true := by decide +kernel
  simp only [chkB5_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 40, r2, r3, r4, r5]) - hH (keyL [5, 40, r2, r3, r4, r5]) +
      hV (keyT [5, 40, r2, r3, r4, r5]) - hV (keyB [5, 40, r2, r3, r4, r5]) + FzF zq [5, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_40 :
    ∀ r2, r2 < 64 → allowed (code3 5 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 40, r2, r3, r4, r5]) - hH (keyL [5, 40, r2, r3, r4, r5]) +
      hV (keyT [5, 40, r2, r3, r4, r5]) - hV (keyB [5, 40, r2, r3, r4, r5]) + FzF zq [5, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_40 = true := by decide +kernel
  simp only [chkB5_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 41, r2, r3, r4, r5]) - hH (keyL [5, 41, r2, r3, r4, r5]) +
      hV (keyT [5, 41, r2, r3, r4, r5]) - hV (keyB [5, 41, r2, r3, r4, r5]) + FzF zq [5, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_41 :
    ∀ r2, r2 < 64 → allowed (code3 5 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 41, r2, r3, r4, r5]) - hH (keyL [5, 41, r2, r3, r4, r5]) +
      hV (keyT [5, 41, r2, r3, r4, r5]) - hV (keyB [5, 41, r2, r3, r4, r5]) + FzF zq [5, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_41 = true := by decide +kernel
  simp only [chkB5_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 42, r2, r3, r4, r5]) - hH (keyL [5, 42, r2, r3, r4, r5]) +
      hV (keyT [5, 42, r2, r3, r4, r5]) - hV (keyB [5, 42, r2, r3, r4, r5]) + FzF zq [5, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_42 :
    ∀ r2, r2 < 64 → allowed (code3 5 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 42, r2, r3, r4, r5]) - hH (keyL [5, 42, r2, r3, r4, r5]) +
      hV (keyT [5, 42, r2, r3, r4, r5]) - hV (keyB [5, 42, r2, r3, r4, r5]) + FzF zq [5, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_42 = true := by decide +kernel
  simp only [chkB5_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 43, r2, r3, r4, r5]) - hH (keyL [5, 43, r2, r3, r4, r5]) +
      hV (keyT [5, 43, r2, r3, r4, r5]) - hV (keyB [5, 43, r2, r3, r4, r5]) + FzF zq [5, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_43 :
    ∀ r2, r2 < 64 → allowed (code3 5 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 43, r2, r3, r4, r5]) - hH (keyL [5, 43, r2, r3, r4, r5]) +
      hV (keyT [5, 43, r2, r3, r4, r5]) - hV (keyB [5, 43, r2, r3, r4, r5]) + FzF zq [5, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_43 = true := by decide +kernel
  simp only [chkB5_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 44, r2, r3, r4, r5]) - hH (keyL [5, 44, r2, r3, r4, r5]) +
      hV (keyT [5, 44, r2, r3, r4, r5]) - hV (keyB [5, 44, r2, r3, r4, r5]) + FzF zq [5, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_44 :
    ∀ r2, r2 < 64 → allowed (code3 5 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 44, r2, r3, r4, r5]) - hH (keyL [5, 44, r2, r3, r4, r5]) +
      hV (keyT [5, 44, r2, r3, r4, r5]) - hV (keyB [5, 44, r2, r3, r4, r5]) + FzF zq [5, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_44 = true := by decide +kernel
  simp only [chkB5_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 45, r2, r3, r4, r5]) - hH (keyL [5, 45, r2, r3, r4, r5]) +
      hV (keyT [5, 45, r2, r3, r4, r5]) - hV (keyB [5, 45, r2, r3, r4, r5]) + FzF zq [5, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_45 :
    ∀ r2, r2 < 64 → allowed (code3 5 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 45, r2, r3, r4, r5]) - hH (keyL [5, 45, r2, r3, r4, r5]) +
      hV (keyT [5, 45, r2, r3, r4, r5]) - hV (keyB [5, 45, r2, r3, r4, r5]) + FzF zq [5, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_45 = true := by decide +kernel
  simp only [chkB5_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 46, r2, r3, r4, r5]) - hH (keyL [5, 46, r2, r3, r4, r5]) +
      hV (keyT [5, 46, r2, r3, r4, r5]) - hV (keyB [5, 46, r2, r3, r4, r5]) + FzF zq [5, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_46 :
    ∀ r2, r2 < 64 → allowed (code3 5 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 46, r2, r3, r4, r5]) - hH (keyL [5, 46, r2, r3, r4, r5]) +
      hV (keyT [5, 46, r2, r3, r4, r5]) - hV (keyB [5, 46, r2, r3, r4, r5]) + FzF zq [5, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_46 = true := by decide +kernel
  simp only [chkB5_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 47, r2, r3, r4, r5]) - hH (keyL [5, 47, r2, r3, r4, r5]) +
      hV (keyT [5, 47, r2, r3, r4, r5]) - hV (keyB [5, 47, r2, r3, r4, r5]) + FzF zq [5, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_47 :
    ∀ r2, r2 < 64 → allowed (code3 5 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 47, r2, r3, r4, r5]) - hH (keyL [5, 47, r2, r3, r4, r5]) +
      hV (keyT [5, 47, r2, r3, r4, r5]) - hV (keyB [5, 47, r2, r3, r4, r5]) + FzF zq [5, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_47 = true := by decide +kernel
  simp only [chkB5_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 48, r2, r3, r4, r5]) - hH (keyL [5, 48, r2, r3, r4, r5]) +
      hV (keyT [5, 48, r2, r3, r4, r5]) - hV (keyB [5, 48, r2, r3, r4, r5]) + FzF zq [5, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_48 :
    ∀ r2, r2 < 64 → allowed (code3 5 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 48, r2, r3, r4, r5]) - hH (keyL [5, 48, r2, r3, r4, r5]) +
      hV (keyT [5, 48, r2, r3, r4, r5]) - hV (keyB [5, 48, r2, r3, r4, r5]) + FzF zq [5, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_48 = true := by decide +kernel
  simp only [chkB5_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 49, r2, r3, r4, r5]) - hH (keyL [5, 49, r2, r3, r4, r5]) +
      hV (keyT [5, 49, r2, r3, r4, r5]) - hV (keyB [5, 49, r2, r3, r4, r5]) + FzF zq [5, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_49 :
    ∀ r2, r2 < 64 → allowed (code3 5 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 49, r2, r3, r4, r5]) - hH (keyL [5, 49, r2, r3, r4, r5]) +
      hV (keyT [5, 49, r2, r3, r4, r5]) - hV (keyB [5, 49, r2, r3, r4, r5]) + FzF zq [5, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_49 = true := by decide +kernel
  simp only [chkB5_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 50, r2, r3, r4, r5]) - hH (keyL [5, 50, r2, r3, r4, r5]) +
      hV (keyT [5, 50, r2, r3, r4, r5]) - hV (keyB [5, 50, r2, r3, r4, r5]) + FzF zq [5, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_50 :
    ∀ r2, r2 < 64 → allowed (code3 5 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 50, r2, r3, r4, r5]) - hH (keyL [5, 50, r2, r3, r4, r5]) +
      hV (keyT [5, 50, r2, r3, r4, r5]) - hV (keyB [5, 50, r2, r3, r4, r5]) + FzF zq [5, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_50 = true := by decide +kernel
  simp only [chkB5_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 51, r2, r3, r4, r5]) - hH (keyL [5, 51, r2, r3, r4, r5]) +
      hV (keyT [5, 51, r2, r3, r4, r5]) - hV (keyB [5, 51, r2, r3, r4, r5]) + FzF zq [5, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_51 :
    ∀ r2, r2 < 64 → allowed (code3 5 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 51, r2, r3, r4, r5]) - hH (keyL [5, 51, r2, r3, r4, r5]) +
      hV (keyT [5, 51, r2, r3, r4, r5]) - hV (keyB [5, 51, r2, r3, r4, r5]) + FzF zq [5, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_51 = true := by decide +kernel
  simp only [chkB5_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 52, r2, r3, r4, r5]) - hH (keyL [5, 52, r2, r3, r4, r5]) +
      hV (keyT [5, 52, r2, r3, r4, r5]) - hV (keyB [5, 52, r2, r3, r4, r5]) + FzF zq [5, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_52 :
    ∀ r2, r2 < 64 → allowed (code3 5 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 52, r2, r3, r4, r5]) - hH (keyL [5, 52, r2, r3, r4, r5]) +
      hV (keyT [5, 52, r2, r3, r4, r5]) - hV (keyB [5, 52, r2, r3, r4, r5]) + FzF zq [5, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_52 = true := by decide +kernel
  simp only [chkB5_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 53, r2, r3, r4, r5]) - hH (keyL [5, 53, r2, r3, r4, r5]) +
      hV (keyT [5, 53, r2, r3, r4, r5]) - hV (keyB [5, 53, r2, r3, r4, r5]) + FzF zq [5, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_53 :
    ∀ r2, r2 < 64 → allowed (code3 5 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 53, r2, r3, r4, r5]) - hH (keyL [5, 53, r2, r3, r4, r5]) +
      hV (keyT [5, 53, r2, r3, r4, r5]) - hV (keyB [5, 53, r2, r3, r4, r5]) + FzF zq [5, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_53 = true := by decide +kernel
  simp only [chkB5_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 54, r2, r3, r4, r5]) - hH (keyL [5, 54, r2, r3, r4, r5]) +
      hV (keyT [5, 54, r2, r3, r4, r5]) - hV (keyB [5, 54, r2, r3, r4, r5]) + FzF zq [5, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_54 :
    ∀ r2, r2 < 64 → allowed (code3 5 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 54, r2, r3, r4, r5]) - hH (keyL [5, 54, r2, r3, r4, r5]) +
      hV (keyT [5, 54, r2, r3, r4, r5]) - hV (keyB [5, 54, r2, r3, r4, r5]) + FzF zq [5, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_54 = true := by decide +kernel
  simp only [chkB5_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 55, r2, r3, r4, r5]) - hH (keyL [5, 55, r2, r3, r4, r5]) +
      hV (keyT [5, 55, r2, r3, r4, r5]) - hV (keyB [5, 55, r2, r3, r4, r5]) + FzF zq [5, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_55 :
    ∀ r2, r2 < 64 → allowed (code3 5 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 55, r2, r3, r4, r5]) - hH (keyL [5, 55, r2, r3, r4, r5]) +
      hV (keyT [5, 55, r2, r3, r4, r5]) - hV (keyB [5, 55, r2, r3, r4, r5]) + FzF zq [5, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_55 = true := by decide +kernel
  simp only [chkB5_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 56, r2, r3, r4, r5]) - hH (keyL [5, 56, r2, r3, r4, r5]) +
      hV (keyT [5, 56, r2, r3, r4, r5]) - hV (keyB [5, 56, r2, r3, r4, r5]) + FzF zq [5, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_56 :
    ∀ r2, r2 < 64 → allowed (code3 5 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 56, r2, r3, r4, r5]) - hH (keyL [5, 56, r2, r3, r4, r5]) +
      hV (keyT [5, 56, r2, r3, r4, r5]) - hV (keyB [5, 56, r2, r3, r4, r5]) + FzF zq [5, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_56 = true := by decide +kernel
  simp only [chkB5_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 57, r2, r3, r4, r5]) - hH (keyL [5, 57, r2, r3, r4, r5]) +
      hV (keyT [5, 57, r2, r3, r4, r5]) - hV (keyB [5, 57, r2, r3, r4, r5]) + FzF zq [5, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_57 :
    ∀ r2, r2 < 64 → allowed (code3 5 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 57, r2, r3, r4, r5]) - hH (keyL [5, 57, r2, r3, r4, r5]) +
      hV (keyT [5, 57, r2, r3, r4, r5]) - hV (keyB [5, 57, r2, r3, r4, r5]) + FzF zq [5, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_57 = true := by decide +kernel
  simp only [chkB5_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 58, r2, r3, r4, r5]) - hH (keyL [5, 58, r2, r3, r4, r5]) +
      hV (keyT [5, 58, r2, r3, r4, r5]) - hV (keyB [5, 58, r2, r3, r4, r5]) + FzF zq [5, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_58 :
    ∀ r2, r2 < 64 → allowed (code3 5 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 58, r2, r3, r4, r5]) - hH (keyL [5, 58, r2, r3, r4, r5]) +
      hV (keyT [5, 58, r2, r3, r4, r5]) - hV (keyB [5, 58, r2, r3, r4, r5]) + FzF zq [5, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_58 = true := by decide +kernel
  simp only [chkB5_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 59, r2, r3, r4, r5]) - hH (keyL [5, 59, r2, r3, r4, r5]) +
      hV (keyT [5, 59, r2, r3, r4, r5]) - hV (keyB [5, 59, r2, r3, r4, r5]) + FzF zq [5, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_59 :
    ∀ r2, r2 < 64 → allowed (code3 5 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 59, r2, r3, r4, r5]) - hH (keyL [5, 59, r2, r3, r4, r5]) +
      hV (keyT [5, 59, r2, r3, r4, r5]) - hV (keyB [5, 59, r2, r3, r4, r5]) + FzF zq [5, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_59 = true := by decide +kernel
  simp only [chkB5_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 60, r2, r3, r4, r5]) - hH (keyL [5, 60, r2, r3, r4, r5]) +
      hV (keyT [5, 60, r2, r3, r4, r5]) - hV (keyB [5, 60, r2, r3, r4, r5]) + FzF zq [5, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_60 :
    ∀ r2, r2 < 64 → allowed (code3 5 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 60, r2, r3, r4, r5]) - hH (keyL [5, 60, r2, r3, r4, r5]) +
      hV (keyT [5, 60, r2, r3, r4, r5]) - hV (keyB [5, 60, r2, r3, r4, r5]) + FzF zq [5, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_60 = true := by decide +kernel
  simp only [chkB5_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 61, r2, r3, r4, r5]) - hH (keyL [5, 61, r2, r3, r4, r5]) +
      hV (keyT [5, 61, r2, r3, r4, r5]) - hV (keyB [5, 61, r2, r3, r4, r5]) + FzF zq [5, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_61 :
    ∀ r2, r2 < 64 → allowed (code3 5 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 61, r2, r3, r4, r5]) - hH (keyL [5, 61, r2, r3, r4, r5]) +
      hV (keyT [5, 61, r2, r3, r4, r5]) - hV (keyB [5, 61, r2, r3, r4, r5]) + FzF zq [5, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_61 = true := by decide +kernel
  simp only [chkB5_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 62, r2, r3, r4, r5]) - hH (keyL [5, 62, r2, r3, r4, r5]) +
      hV (keyT [5, 62, r2, r3, r4, r5]) - hV (keyB [5, 62, r2, r3, r4, r5]) + FzF zq [5, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_62 :
    ∀ r2, r2 < 64 → allowed (code3 5 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 62, r2, r3, r4, r5]) - hH (keyL [5, 62, r2, r3, r4, r5]) +
      hV (keyT [5, 62, r2, r3, r4, r5]) - hV (keyB [5, 62, r2, r3, r4, r5]) + FzF zq [5, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_62 = true := by decide +kernel
  simp only [chkB5_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB5_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 5 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [5, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 63, r2, r3, r4, r5]) - hH (keyL [5, 63, r2, r3, r4, r5]) +
      hV (keyT [5, 63, r2, r3, r4, r5]) - hV (keyB [5, 63, r2, r3, r4, r5]) + FzF zq [5, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk5_63 :
    ∀ r2, r2 < 64 → allowed (code3 5 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, 63, r2, r3, r4, r5]) - hH (keyL [5, 63, r2, r3, r4, r5]) +
      hV (keyT [5, 63, r2, r3, r4, r5]) - hV (keyB [5, 63, r2, r3, r4, r5]) + FzF zq [5, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB5_63 = true := by decide +kernel
  simp only [chkB5_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 5 satisfies the certificate inequality. -/
theorem chk5 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 5 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [5, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [5, r1, r2, r3, r4, r5]) - hH (keyL [5, r1, r2, r3, r4, r5]) +
      hV (keyT [5, r1, r2, r3, r4, r5]) - hV (keyB [5, r1, r2, r3, r4, r5]) + FzF zq [5, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk5_0
  · exact chk5_1
  · exact chk5_2
  · exact chk5_3
  · exact chk5_4
  · exact chk5_5
  · exact chk5_6
  · exact chk5_7
  · exact chk5_8
  · exact chk5_9
  · exact chk5_10
  · exact chk5_11
  · exact chk5_12
  · exact chk5_13
  · exact chk5_14
  · exact chk5_15
  · exact chk5_16
  · exact chk5_17
  · exact chk5_18
  · exact chk5_19
  · exact chk5_20
  · exact chk5_21
  · exact chk5_22
  · exact chk5_23
  · exact chk5_24
  · exact chk5_25
  · exact chk5_26
  · exact chk5_27
  · exact chk5_28
  · exact chk5_29
  · exact chk5_30
  · exact chk5_31
  · exact chk5_32
  · exact chk5_33
  · exact chk5_34
  · exact chk5_35
  · exact chk5_36
  · exact chk5_37
  · exact chk5_38
  · exact chk5_39
  · exact chk5_40
  · exact chk5_41
  · exact chk5_42
  · exact chk5_43
  · exact chk5_44
  · exact chk5_45
  · exact chk5_46
  · exact chk5_47
  · exact chk5_48
  · exact chk5_49
  · exact chk5_50
  · exact chk5_51
  · exact chk5_52
  · exact chk5_53
  · exact chk5_54
  · exact chk5_55
  · exact chk5_56
  · exact chk5_57
  · exact chk5_58
  · exact chk5_59
  · exact chk5_60
  · exact chk5_61
  · exact chk5_62
  · exact chk5_63

end ThinCoupled.Proto6
