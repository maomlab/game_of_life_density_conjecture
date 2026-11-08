import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB41_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 0, r2, r3, r4, r5]) - hH (keyL [41, 0, r2, r3, r4, r5]) +
      hV (keyT [41, 0, r2, r3, r4, r5]) - hV (keyB [41, 0, r2, r3, r4, r5]) + FzF zq [41, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_0 :
    ∀ r2, r2 < 64 → allowed (code3 41 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 0, r2, r3, r4, r5]) - hH (keyL [41, 0, r2, r3, r4, r5]) +
      hV (keyT [41, 0, r2, r3, r4, r5]) - hV (keyB [41, 0, r2, r3, r4, r5]) + FzF zq [41, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_0 = true := by decide +kernel
  simp only [chkB41_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 1, r2, r3, r4, r5]) - hH (keyL [41, 1, r2, r3, r4, r5]) +
      hV (keyT [41, 1, r2, r3, r4, r5]) - hV (keyB [41, 1, r2, r3, r4, r5]) + FzF zq [41, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_1 :
    ∀ r2, r2 < 64 → allowed (code3 41 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 1, r2, r3, r4, r5]) - hH (keyL [41, 1, r2, r3, r4, r5]) +
      hV (keyT [41, 1, r2, r3, r4, r5]) - hV (keyB [41, 1, r2, r3, r4, r5]) + FzF zq [41, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_1 = true := by decide +kernel
  simp only [chkB41_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 2, r2, r3, r4, r5]) - hH (keyL [41, 2, r2, r3, r4, r5]) +
      hV (keyT [41, 2, r2, r3, r4, r5]) - hV (keyB [41, 2, r2, r3, r4, r5]) + FzF zq [41, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_2 :
    ∀ r2, r2 < 64 → allowed (code3 41 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 2, r2, r3, r4, r5]) - hH (keyL [41, 2, r2, r3, r4, r5]) +
      hV (keyT [41, 2, r2, r3, r4, r5]) - hV (keyB [41, 2, r2, r3, r4, r5]) + FzF zq [41, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_2 = true := by decide +kernel
  simp only [chkB41_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 3, r2, r3, r4, r5]) - hH (keyL [41, 3, r2, r3, r4, r5]) +
      hV (keyT [41, 3, r2, r3, r4, r5]) - hV (keyB [41, 3, r2, r3, r4, r5]) + FzF zq [41, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_3 :
    ∀ r2, r2 < 64 → allowed (code3 41 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 3, r2, r3, r4, r5]) - hH (keyL [41, 3, r2, r3, r4, r5]) +
      hV (keyT [41, 3, r2, r3, r4, r5]) - hV (keyB [41, 3, r2, r3, r4, r5]) + FzF zq [41, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_3 = true := by decide +kernel
  simp only [chkB41_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 4, r2, r3, r4, r5]) - hH (keyL [41, 4, r2, r3, r4, r5]) +
      hV (keyT [41, 4, r2, r3, r4, r5]) - hV (keyB [41, 4, r2, r3, r4, r5]) + FzF zq [41, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_4 :
    ∀ r2, r2 < 64 → allowed (code3 41 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 4, r2, r3, r4, r5]) - hH (keyL [41, 4, r2, r3, r4, r5]) +
      hV (keyT [41, 4, r2, r3, r4, r5]) - hV (keyB [41, 4, r2, r3, r4, r5]) + FzF zq [41, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_4 = true := by decide +kernel
  simp only [chkB41_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 5, r2, r3, r4, r5]) - hH (keyL [41, 5, r2, r3, r4, r5]) +
      hV (keyT [41, 5, r2, r3, r4, r5]) - hV (keyB [41, 5, r2, r3, r4, r5]) + FzF zq [41, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_5 :
    ∀ r2, r2 < 64 → allowed (code3 41 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 5, r2, r3, r4, r5]) - hH (keyL [41, 5, r2, r3, r4, r5]) +
      hV (keyT [41, 5, r2, r3, r4, r5]) - hV (keyB [41, 5, r2, r3, r4, r5]) + FzF zq [41, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_5 = true := by decide +kernel
  simp only [chkB41_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 6, r2, r3, r4, r5]) - hH (keyL [41, 6, r2, r3, r4, r5]) +
      hV (keyT [41, 6, r2, r3, r4, r5]) - hV (keyB [41, 6, r2, r3, r4, r5]) + FzF zq [41, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_6 :
    ∀ r2, r2 < 64 → allowed (code3 41 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 6, r2, r3, r4, r5]) - hH (keyL [41, 6, r2, r3, r4, r5]) +
      hV (keyT [41, 6, r2, r3, r4, r5]) - hV (keyB [41, 6, r2, r3, r4, r5]) + FzF zq [41, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_6 = true := by decide +kernel
  simp only [chkB41_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 7, r2, r3, r4, r5]) - hH (keyL [41, 7, r2, r3, r4, r5]) +
      hV (keyT [41, 7, r2, r3, r4, r5]) - hV (keyB [41, 7, r2, r3, r4, r5]) + FzF zq [41, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_7 :
    ∀ r2, r2 < 64 → allowed (code3 41 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 7, r2, r3, r4, r5]) - hH (keyL [41, 7, r2, r3, r4, r5]) +
      hV (keyT [41, 7, r2, r3, r4, r5]) - hV (keyB [41, 7, r2, r3, r4, r5]) + FzF zq [41, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_7 = true := by decide +kernel
  simp only [chkB41_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 8, r2, r3, r4, r5]) - hH (keyL [41, 8, r2, r3, r4, r5]) +
      hV (keyT [41, 8, r2, r3, r4, r5]) - hV (keyB [41, 8, r2, r3, r4, r5]) + FzF zq [41, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_8 :
    ∀ r2, r2 < 64 → allowed (code3 41 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 8, r2, r3, r4, r5]) - hH (keyL [41, 8, r2, r3, r4, r5]) +
      hV (keyT [41, 8, r2, r3, r4, r5]) - hV (keyB [41, 8, r2, r3, r4, r5]) + FzF zq [41, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_8 = true := by decide +kernel
  simp only [chkB41_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 9, r2, r3, r4, r5]) - hH (keyL [41, 9, r2, r3, r4, r5]) +
      hV (keyT [41, 9, r2, r3, r4, r5]) - hV (keyB [41, 9, r2, r3, r4, r5]) + FzF zq [41, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_9 :
    ∀ r2, r2 < 64 → allowed (code3 41 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 9, r2, r3, r4, r5]) - hH (keyL [41, 9, r2, r3, r4, r5]) +
      hV (keyT [41, 9, r2, r3, r4, r5]) - hV (keyB [41, 9, r2, r3, r4, r5]) + FzF zq [41, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_9 = true := by decide +kernel
  simp only [chkB41_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 10, r2, r3, r4, r5]) - hH (keyL [41, 10, r2, r3, r4, r5]) +
      hV (keyT [41, 10, r2, r3, r4, r5]) - hV (keyB [41, 10, r2, r3, r4, r5]) + FzF zq [41, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_10 :
    ∀ r2, r2 < 64 → allowed (code3 41 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 10, r2, r3, r4, r5]) - hH (keyL [41, 10, r2, r3, r4, r5]) +
      hV (keyT [41, 10, r2, r3, r4, r5]) - hV (keyB [41, 10, r2, r3, r4, r5]) + FzF zq [41, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_10 = true := by decide +kernel
  simp only [chkB41_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 11, r2, r3, r4, r5]) - hH (keyL [41, 11, r2, r3, r4, r5]) +
      hV (keyT [41, 11, r2, r3, r4, r5]) - hV (keyB [41, 11, r2, r3, r4, r5]) + FzF zq [41, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_11 :
    ∀ r2, r2 < 64 → allowed (code3 41 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 11, r2, r3, r4, r5]) - hH (keyL [41, 11, r2, r3, r4, r5]) +
      hV (keyT [41, 11, r2, r3, r4, r5]) - hV (keyB [41, 11, r2, r3, r4, r5]) + FzF zq [41, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_11 = true := by decide +kernel
  simp only [chkB41_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 12, r2, r3, r4, r5]) - hH (keyL [41, 12, r2, r3, r4, r5]) +
      hV (keyT [41, 12, r2, r3, r4, r5]) - hV (keyB [41, 12, r2, r3, r4, r5]) + FzF zq [41, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_12 :
    ∀ r2, r2 < 64 → allowed (code3 41 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 12, r2, r3, r4, r5]) - hH (keyL [41, 12, r2, r3, r4, r5]) +
      hV (keyT [41, 12, r2, r3, r4, r5]) - hV (keyB [41, 12, r2, r3, r4, r5]) + FzF zq [41, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_12 = true := by decide +kernel
  simp only [chkB41_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 13, r2, r3, r4, r5]) - hH (keyL [41, 13, r2, r3, r4, r5]) +
      hV (keyT [41, 13, r2, r3, r4, r5]) - hV (keyB [41, 13, r2, r3, r4, r5]) + FzF zq [41, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_13 :
    ∀ r2, r2 < 64 → allowed (code3 41 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 13, r2, r3, r4, r5]) - hH (keyL [41, 13, r2, r3, r4, r5]) +
      hV (keyT [41, 13, r2, r3, r4, r5]) - hV (keyB [41, 13, r2, r3, r4, r5]) + FzF zq [41, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_13 = true := by decide +kernel
  simp only [chkB41_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 14, r2, r3, r4, r5]) - hH (keyL [41, 14, r2, r3, r4, r5]) +
      hV (keyT [41, 14, r2, r3, r4, r5]) - hV (keyB [41, 14, r2, r3, r4, r5]) + FzF zq [41, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_14 :
    ∀ r2, r2 < 64 → allowed (code3 41 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 14, r2, r3, r4, r5]) - hH (keyL [41, 14, r2, r3, r4, r5]) +
      hV (keyT [41, 14, r2, r3, r4, r5]) - hV (keyB [41, 14, r2, r3, r4, r5]) + FzF zq [41, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_14 = true := by decide +kernel
  simp only [chkB41_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 15, r2, r3, r4, r5]) - hH (keyL [41, 15, r2, r3, r4, r5]) +
      hV (keyT [41, 15, r2, r3, r4, r5]) - hV (keyB [41, 15, r2, r3, r4, r5]) + FzF zq [41, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_15 :
    ∀ r2, r2 < 64 → allowed (code3 41 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 15, r2, r3, r4, r5]) - hH (keyL [41, 15, r2, r3, r4, r5]) +
      hV (keyT [41, 15, r2, r3, r4, r5]) - hV (keyB [41, 15, r2, r3, r4, r5]) + FzF zq [41, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_15 = true := by decide +kernel
  simp only [chkB41_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 16, r2, r3, r4, r5]) - hH (keyL [41, 16, r2, r3, r4, r5]) +
      hV (keyT [41, 16, r2, r3, r4, r5]) - hV (keyB [41, 16, r2, r3, r4, r5]) + FzF zq [41, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_16 :
    ∀ r2, r2 < 64 → allowed (code3 41 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 16, r2, r3, r4, r5]) - hH (keyL [41, 16, r2, r3, r4, r5]) +
      hV (keyT [41, 16, r2, r3, r4, r5]) - hV (keyB [41, 16, r2, r3, r4, r5]) + FzF zq [41, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_16 = true := by decide +kernel
  simp only [chkB41_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 17, r2, r3, r4, r5]) - hH (keyL [41, 17, r2, r3, r4, r5]) +
      hV (keyT [41, 17, r2, r3, r4, r5]) - hV (keyB [41, 17, r2, r3, r4, r5]) + FzF zq [41, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_17 :
    ∀ r2, r2 < 64 → allowed (code3 41 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 17, r2, r3, r4, r5]) - hH (keyL [41, 17, r2, r3, r4, r5]) +
      hV (keyT [41, 17, r2, r3, r4, r5]) - hV (keyB [41, 17, r2, r3, r4, r5]) + FzF zq [41, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_17 = true := by decide +kernel
  simp only [chkB41_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 18, r2, r3, r4, r5]) - hH (keyL [41, 18, r2, r3, r4, r5]) +
      hV (keyT [41, 18, r2, r3, r4, r5]) - hV (keyB [41, 18, r2, r3, r4, r5]) + FzF zq [41, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_18 :
    ∀ r2, r2 < 64 → allowed (code3 41 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 18, r2, r3, r4, r5]) - hH (keyL [41, 18, r2, r3, r4, r5]) +
      hV (keyT [41, 18, r2, r3, r4, r5]) - hV (keyB [41, 18, r2, r3, r4, r5]) + FzF zq [41, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_18 = true := by decide +kernel
  simp only [chkB41_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 19, r2, r3, r4, r5]) - hH (keyL [41, 19, r2, r3, r4, r5]) +
      hV (keyT [41, 19, r2, r3, r4, r5]) - hV (keyB [41, 19, r2, r3, r4, r5]) + FzF zq [41, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_19 :
    ∀ r2, r2 < 64 → allowed (code3 41 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 19, r2, r3, r4, r5]) - hH (keyL [41, 19, r2, r3, r4, r5]) +
      hV (keyT [41, 19, r2, r3, r4, r5]) - hV (keyB [41, 19, r2, r3, r4, r5]) + FzF zq [41, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_19 = true := by decide +kernel
  simp only [chkB41_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 20, r2, r3, r4, r5]) - hH (keyL [41, 20, r2, r3, r4, r5]) +
      hV (keyT [41, 20, r2, r3, r4, r5]) - hV (keyB [41, 20, r2, r3, r4, r5]) + FzF zq [41, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_20 :
    ∀ r2, r2 < 64 → allowed (code3 41 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 20, r2, r3, r4, r5]) - hH (keyL [41, 20, r2, r3, r4, r5]) +
      hV (keyT [41, 20, r2, r3, r4, r5]) - hV (keyB [41, 20, r2, r3, r4, r5]) + FzF zq [41, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_20 = true := by decide +kernel
  simp only [chkB41_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 21, r2, r3, r4, r5]) - hH (keyL [41, 21, r2, r3, r4, r5]) +
      hV (keyT [41, 21, r2, r3, r4, r5]) - hV (keyB [41, 21, r2, r3, r4, r5]) + FzF zq [41, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_21 :
    ∀ r2, r2 < 64 → allowed (code3 41 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 21, r2, r3, r4, r5]) - hH (keyL [41, 21, r2, r3, r4, r5]) +
      hV (keyT [41, 21, r2, r3, r4, r5]) - hV (keyB [41, 21, r2, r3, r4, r5]) + FzF zq [41, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_21 = true := by decide +kernel
  simp only [chkB41_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 22, r2, r3, r4, r5]) - hH (keyL [41, 22, r2, r3, r4, r5]) +
      hV (keyT [41, 22, r2, r3, r4, r5]) - hV (keyB [41, 22, r2, r3, r4, r5]) + FzF zq [41, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_22 :
    ∀ r2, r2 < 64 → allowed (code3 41 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 22, r2, r3, r4, r5]) - hH (keyL [41, 22, r2, r3, r4, r5]) +
      hV (keyT [41, 22, r2, r3, r4, r5]) - hV (keyB [41, 22, r2, r3, r4, r5]) + FzF zq [41, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_22 = true := by decide +kernel
  simp only [chkB41_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 23, r2, r3, r4, r5]) - hH (keyL [41, 23, r2, r3, r4, r5]) +
      hV (keyT [41, 23, r2, r3, r4, r5]) - hV (keyB [41, 23, r2, r3, r4, r5]) + FzF zq [41, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_23 :
    ∀ r2, r2 < 64 → allowed (code3 41 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 23, r2, r3, r4, r5]) - hH (keyL [41, 23, r2, r3, r4, r5]) +
      hV (keyT [41, 23, r2, r3, r4, r5]) - hV (keyB [41, 23, r2, r3, r4, r5]) + FzF zq [41, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_23 = true := by decide +kernel
  simp only [chkB41_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 24, r2, r3, r4, r5]) - hH (keyL [41, 24, r2, r3, r4, r5]) +
      hV (keyT [41, 24, r2, r3, r4, r5]) - hV (keyB [41, 24, r2, r3, r4, r5]) + FzF zq [41, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_24 :
    ∀ r2, r2 < 64 → allowed (code3 41 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 24, r2, r3, r4, r5]) - hH (keyL [41, 24, r2, r3, r4, r5]) +
      hV (keyT [41, 24, r2, r3, r4, r5]) - hV (keyB [41, 24, r2, r3, r4, r5]) + FzF zq [41, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_24 = true := by decide +kernel
  simp only [chkB41_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 25, r2, r3, r4, r5]) - hH (keyL [41, 25, r2, r3, r4, r5]) +
      hV (keyT [41, 25, r2, r3, r4, r5]) - hV (keyB [41, 25, r2, r3, r4, r5]) + FzF zq [41, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_25 :
    ∀ r2, r2 < 64 → allowed (code3 41 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 25, r2, r3, r4, r5]) - hH (keyL [41, 25, r2, r3, r4, r5]) +
      hV (keyT [41, 25, r2, r3, r4, r5]) - hV (keyB [41, 25, r2, r3, r4, r5]) + FzF zq [41, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_25 = true := by decide +kernel
  simp only [chkB41_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 26, r2, r3, r4, r5]) - hH (keyL [41, 26, r2, r3, r4, r5]) +
      hV (keyT [41, 26, r2, r3, r4, r5]) - hV (keyB [41, 26, r2, r3, r4, r5]) + FzF zq [41, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_26 :
    ∀ r2, r2 < 64 → allowed (code3 41 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 26, r2, r3, r4, r5]) - hH (keyL [41, 26, r2, r3, r4, r5]) +
      hV (keyT [41, 26, r2, r3, r4, r5]) - hV (keyB [41, 26, r2, r3, r4, r5]) + FzF zq [41, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_26 = true := by decide +kernel
  simp only [chkB41_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 27, r2, r3, r4, r5]) - hH (keyL [41, 27, r2, r3, r4, r5]) +
      hV (keyT [41, 27, r2, r3, r4, r5]) - hV (keyB [41, 27, r2, r3, r4, r5]) + FzF zq [41, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_27 :
    ∀ r2, r2 < 64 → allowed (code3 41 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 27, r2, r3, r4, r5]) - hH (keyL [41, 27, r2, r3, r4, r5]) +
      hV (keyT [41, 27, r2, r3, r4, r5]) - hV (keyB [41, 27, r2, r3, r4, r5]) + FzF zq [41, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_27 = true := by decide +kernel
  simp only [chkB41_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 28, r2, r3, r4, r5]) - hH (keyL [41, 28, r2, r3, r4, r5]) +
      hV (keyT [41, 28, r2, r3, r4, r5]) - hV (keyB [41, 28, r2, r3, r4, r5]) + FzF zq [41, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_28 :
    ∀ r2, r2 < 64 → allowed (code3 41 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 28, r2, r3, r4, r5]) - hH (keyL [41, 28, r2, r3, r4, r5]) +
      hV (keyT [41, 28, r2, r3, r4, r5]) - hV (keyB [41, 28, r2, r3, r4, r5]) + FzF zq [41, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_28 = true := by decide +kernel
  simp only [chkB41_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 29, r2, r3, r4, r5]) - hH (keyL [41, 29, r2, r3, r4, r5]) +
      hV (keyT [41, 29, r2, r3, r4, r5]) - hV (keyB [41, 29, r2, r3, r4, r5]) + FzF zq [41, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_29 :
    ∀ r2, r2 < 64 → allowed (code3 41 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 29, r2, r3, r4, r5]) - hH (keyL [41, 29, r2, r3, r4, r5]) +
      hV (keyT [41, 29, r2, r3, r4, r5]) - hV (keyB [41, 29, r2, r3, r4, r5]) + FzF zq [41, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_29 = true := by decide +kernel
  simp only [chkB41_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 30, r2, r3, r4, r5]) - hH (keyL [41, 30, r2, r3, r4, r5]) +
      hV (keyT [41, 30, r2, r3, r4, r5]) - hV (keyB [41, 30, r2, r3, r4, r5]) + FzF zq [41, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_30 :
    ∀ r2, r2 < 64 → allowed (code3 41 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 30, r2, r3, r4, r5]) - hH (keyL [41, 30, r2, r3, r4, r5]) +
      hV (keyT [41, 30, r2, r3, r4, r5]) - hV (keyB [41, 30, r2, r3, r4, r5]) + FzF zq [41, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_30 = true := by decide +kernel
  simp only [chkB41_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 31, r2, r3, r4, r5]) - hH (keyL [41, 31, r2, r3, r4, r5]) +
      hV (keyT [41, 31, r2, r3, r4, r5]) - hV (keyB [41, 31, r2, r3, r4, r5]) + FzF zq [41, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_31 :
    ∀ r2, r2 < 64 → allowed (code3 41 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 31, r2, r3, r4, r5]) - hH (keyL [41, 31, r2, r3, r4, r5]) +
      hV (keyT [41, 31, r2, r3, r4, r5]) - hV (keyB [41, 31, r2, r3, r4, r5]) + FzF zq [41, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_31 = true := by decide +kernel
  simp only [chkB41_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 32, r2, r3, r4, r5]) - hH (keyL [41, 32, r2, r3, r4, r5]) +
      hV (keyT [41, 32, r2, r3, r4, r5]) - hV (keyB [41, 32, r2, r3, r4, r5]) + FzF zq [41, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_32 :
    ∀ r2, r2 < 64 → allowed (code3 41 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 32, r2, r3, r4, r5]) - hH (keyL [41, 32, r2, r3, r4, r5]) +
      hV (keyT [41, 32, r2, r3, r4, r5]) - hV (keyB [41, 32, r2, r3, r4, r5]) + FzF zq [41, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_32 = true := by decide +kernel
  simp only [chkB41_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 33, r2, r3, r4, r5]) - hH (keyL [41, 33, r2, r3, r4, r5]) +
      hV (keyT [41, 33, r2, r3, r4, r5]) - hV (keyB [41, 33, r2, r3, r4, r5]) + FzF zq [41, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_33 :
    ∀ r2, r2 < 64 → allowed (code3 41 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 33, r2, r3, r4, r5]) - hH (keyL [41, 33, r2, r3, r4, r5]) +
      hV (keyT [41, 33, r2, r3, r4, r5]) - hV (keyB [41, 33, r2, r3, r4, r5]) + FzF zq [41, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_33 = true := by decide +kernel
  simp only [chkB41_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 34, r2, r3, r4, r5]) - hH (keyL [41, 34, r2, r3, r4, r5]) +
      hV (keyT [41, 34, r2, r3, r4, r5]) - hV (keyB [41, 34, r2, r3, r4, r5]) + FzF zq [41, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_34 :
    ∀ r2, r2 < 64 → allowed (code3 41 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 34, r2, r3, r4, r5]) - hH (keyL [41, 34, r2, r3, r4, r5]) +
      hV (keyT [41, 34, r2, r3, r4, r5]) - hV (keyB [41, 34, r2, r3, r4, r5]) + FzF zq [41, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_34 = true := by decide +kernel
  simp only [chkB41_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 35, r2, r3, r4, r5]) - hH (keyL [41, 35, r2, r3, r4, r5]) +
      hV (keyT [41, 35, r2, r3, r4, r5]) - hV (keyB [41, 35, r2, r3, r4, r5]) + FzF zq [41, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_35 :
    ∀ r2, r2 < 64 → allowed (code3 41 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 35, r2, r3, r4, r5]) - hH (keyL [41, 35, r2, r3, r4, r5]) +
      hV (keyT [41, 35, r2, r3, r4, r5]) - hV (keyB [41, 35, r2, r3, r4, r5]) + FzF zq [41, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_35 = true := by decide +kernel
  simp only [chkB41_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 36, r2, r3, r4, r5]) - hH (keyL [41, 36, r2, r3, r4, r5]) +
      hV (keyT [41, 36, r2, r3, r4, r5]) - hV (keyB [41, 36, r2, r3, r4, r5]) + FzF zq [41, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_36 :
    ∀ r2, r2 < 64 → allowed (code3 41 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 36, r2, r3, r4, r5]) - hH (keyL [41, 36, r2, r3, r4, r5]) +
      hV (keyT [41, 36, r2, r3, r4, r5]) - hV (keyB [41, 36, r2, r3, r4, r5]) + FzF zq [41, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_36 = true := by decide +kernel
  simp only [chkB41_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 37, r2, r3, r4, r5]) - hH (keyL [41, 37, r2, r3, r4, r5]) +
      hV (keyT [41, 37, r2, r3, r4, r5]) - hV (keyB [41, 37, r2, r3, r4, r5]) + FzF zq [41, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_37 :
    ∀ r2, r2 < 64 → allowed (code3 41 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 37, r2, r3, r4, r5]) - hH (keyL [41, 37, r2, r3, r4, r5]) +
      hV (keyT [41, 37, r2, r3, r4, r5]) - hV (keyB [41, 37, r2, r3, r4, r5]) + FzF zq [41, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_37 = true := by decide +kernel
  simp only [chkB41_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 38, r2, r3, r4, r5]) - hH (keyL [41, 38, r2, r3, r4, r5]) +
      hV (keyT [41, 38, r2, r3, r4, r5]) - hV (keyB [41, 38, r2, r3, r4, r5]) + FzF zq [41, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_38 :
    ∀ r2, r2 < 64 → allowed (code3 41 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 38, r2, r3, r4, r5]) - hH (keyL [41, 38, r2, r3, r4, r5]) +
      hV (keyT [41, 38, r2, r3, r4, r5]) - hV (keyB [41, 38, r2, r3, r4, r5]) + FzF zq [41, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_38 = true := by decide +kernel
  simp only [chkB41_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 39, r2, r3, r4, r5]) - hH (keyL [41, 39, r2, r3, r4, r5]) +
      hV (keyT [41, 39, r2, r3, r4, r5]) - hV (keyB [41, 39, r2, r3, r4, r5]) + FzF zq [41, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_39 :
    ∀ r2, r2 < 64 → allowed (code3 41 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 39, r2, r3, r4, r5]) - hH (keyL [41, 39, r2, r3, r4, r5]) +
      hV (keyT [41, 39, r2, r3, r4, r5]) - hV (keyB [41, 39, r2, r3, r4, r5]) + FzF zq [41, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_39 = true := by decide +kernel
  simp only [chkB41_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 40, r2, r3, r4, r5]) - hH (keyL [41, 40, r2, r3, r4, r5]) +
      hV (keyT [41, 40, r2, r3, r4, r5]) - hV (keyB [41, 40, r2, r3, r4, r5]) + FzF zq [41, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_40 :
    ∀ r2, r2 < 64 → allowed (code3 41 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 40, r2, r3, r4, r5]) - hH (keyL [41, 40, r2, r3, r4, r5]) +
      hV (keyT [41, 40, r2, r3, r4, r5]) - hV (keyB [41, 40, r2, r3, r4, r5]) + FzF zq [41, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_40 = true := by decide +kernel
  simp only [chkB41_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 41, r2, r3, r4, r5]) - hH (keyL [41, 41, r2, r3, r4, r5]) +
      hV (keyT [41, 41, r2, r3, r4, r5]) - hV (keyB [41, 41, r2, r3, r4, r5]) + FzF zq [41, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_41 :
    ∀ r2, r2 < 64 → allowed (code3 41 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 41, r2, r3, r4, r5]) - hH (keyL [41, 41, r2, r3, r4, r5]) +
      hV (keyT [41, 41, r2, r3, r4, r5]) - hV (keyB [41, 41, r2, r3, r4, r5]) + FzF zq [41, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_41 = true := by decide +kernel
  simp only [chkB41_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 42, r2, r3, r4, r5]) - hH (keyL [41, 42, r2, r3, r4, r5]) +
      hV (keyT [41, 42, r2, r3, r4, r5]) - hV (keyB [41, 42, r2, r3, r4, r5]) + FzF zq [41, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_42 :
    ∀ r2, r2 < 64 → allowed (code3 41 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 42, r2, r3, r4, r5]) - hH (keyL [41, 42, r2, r3, r4, r5]) +
      hV (keyT [41, 42, r2, r3, r4, r5]) - hV (keyB [41, 42, r2, r3, r4, r5]) + FzF zq [41, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_42 = true := by decide +kernel
  simp only [chkB41_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 43, r2, r3, r4, r5]) - hH (keyL [41, 43, r2, r3, r4, r5]) +
      hV (keyT [41, 43, r2, r3, r4, r5]) - hV (keyB [41, 43, r2, r3, r4, r5]) + FzF zq [41, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_43 :
    ∀ r2, r2 < 64 → allowed (code3 41 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 43, r2, r3, r4, r5]) - hH (keyL [41, 43, r2, r3, r4, r5]) +
      hV (keyT [41, 43, r2, r3, r4, r5]) - hV (keyB [41, 43, r2, r3, r4, r5]) + FzF zq [41, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_43 = true := by decide +kernel
  simp only [chkB41_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 44, r2, r3, r4, r5]) - hH (keyL [41, 44, r2, r3, r4, r5]) +
      hV (keyT [41, 44, r2, r3, r4, r5]) - hV (keyB [41, 44, r2, r3, r4, r5]) + FzF zq [41, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_44 :
    ∀ r2, r2 < 64 → allowed (code3 41 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 44, r2, r3, r4, r5]) - hH (keyL [41, 44, r2, r3, r4, r5]) +
      hV (keyT [41, 44, r2, r3, r4, r5]) - hV (keyB [41, 44, r2, r3, r4, r5]) + FzF zq [41, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_44 = true := by decide +kernel
  simp only [chkB41_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 45, r2, r3, r4, r5]) - hH (keyL [41, 45, r2, r3, r4, r5]) +
      hV (keyT [41, 45, r2, r3, r4, r5]) - hV (keyB [41, 45, r2, r3, r4, r5]) + FzF zq [41, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_45 :
    ∀ r2, r2 < 64 → allowed (code3 41 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 45, r2, r3, r4, r5]) - hH (keyL [41, 45, r2, r3, r4, r5]) +
      hV (keyT [41, 45, r2, r3, r4, r5]) - hV (keyB [41, 45, r2, r3, r4, r5]) + FzF zq [41, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_45 = true := by decide +kernel
  simp only [chkB41_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 46, r2, r3, r4, r5]) - hH (keyL [41, 46, r2, r3, r4, r5]) +
      hV (keyT [41, 46, r2, r3, r4, r5]) - hV (keyB [41, 46, r2, r3, r4, r5]) + FzF zq [41, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_46 :
    ∀ r2, r2 < 64 → allowed (code3 41 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 46, r2, r3, r4, r5]) - hH (keyL [41, 46, r2, r3, r4, r5]) +
      hV (keyT [41, 46, r2, r3, r4, r5]) - hV (keyB [41, 46, r2, r3, r4, r5]) + FzF zq [41, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_46 = true := by decide +kernel
  simp only [chkB41_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 47, r2, r3, r4, r5]) - hH (keyL [41, 47, r2, r3, r4, r5]) +
      hV (keyT [41, 47, r2, r3, r4, r5]) - hV (keyB [41, 47, r2, r3, r4, r5]) + FzF zq [41, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_47 :
    ∀ r2, r2 < 64 → allowed (code3 41 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 47, r2, r3, r4, r5]) - hH (keyL [41, 47, r2, r3, r4, r5]) +
      hV (keyT [41, 47, r2, r3, r4, r5]) - hV (keyB [41, 47, r2, r3, r4, r5]) + FzF zq [41, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_47 = true := by decide +kernel
  simp only [chkB41_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 48, r2, r3, r4, r5]) - hH (keyL [41, 48, r2, r3, r4, r5]) +
      hV (keyT [41, 48, r2, r3, r4, r5]) - hV (keyB [41, 48, r2, r3, r4, r5]) + FzF zq [41, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_48 :
    ∀ r2, r2 < 64 → allowed (code3 41 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 48, r2, r3, r4, r5]) - hH (keyL [41, 48, r2, r3, r4, r5]) +
      hV (keyT [41, 48, r2, r3, r4, r5]) - hV (keyB [41, 48, r2, r3, r4, r5]) + FzF zq [41, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_48 = true := by decide +kernel
  simp only [chkB41_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 49, r2, r3, r4, r5]) - hH (keyL [41, 49, r2, r3, r4, r5]) +
      hV (keyT [41, 49, r2, r3, r4, r5]) - hV (keyB [41, 49, r2, r3, r4, r5]) + FzF zq [41, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_49 :
    ∀ r2, r2 < 64 → allowed (code3 41 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 49, r2, r3, r4, r5]) - hH (keyL [41, 49, r2, r3, r4, r5]) +
      hV (keyT [41, 49, r2, r3, r4, r5]) - hV (keyB [41, 49, r2, r3, r4, r5]) + FzF zq [41, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_49 = true := by decide +kernel
  simp only [chkB41_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 50, r2, r3, r4, r5]) - hH (keyL [41, 50, r2, r3, r4, r5]) +
      hV (keyT [41, 50, r2, r3, r4, r5]) - hV (keyB [41, 50, r2, r3, r4, r5]) + FzF zq [41, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_50 :
    ∀ r2, r2 < 64 → allowed (code3 41 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 50, r2, r3, r4, r5]) - hH (keyL [41, 50, r2, r3, r4, r5]) +
      hV (keyT [41, 50, r2, r3, r4, r5]) - hV (keyB [41, 50, r2, r3, r4, r5]) + FzF zq [41, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_50 = true := by decide +kernel
  simp only [chkB41_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 51, r2, r3, r4, r5]) - hH (keyL [41, 51, r2, r3, r4, r5]) +
      hV (keyT [41, 51, r2, r3, r4, r5]) - hV (keyB [41, 51, r2, r3, r4, r5]) + FzF zq [41, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_51 :
    ∀ r2, r2 < 64 → allowed (code3 41 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 51, r2, r3, r4, r5]) - hH (keyL [41, 51, r2, r3, r4, r5]) +
      hV (keyT [41, 51, r2, r3, r4, r5]) - hV (keyB [41, 51, r2, r3, r4, r5]) + FzF zq [41, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_51 = true := by decide +kernel
  simp only [chkB41_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 52, r2, r3, r4, r5]) - hH (keyL [41, 52, r2, r3, r4, r5]) +
      hV (keyT [41, 52, r2, r3, r4, r5]) - hV (keyB [41, 52, r2, r3, r4, r5]) + FzF zq [41, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_52 :
    ∀ r2, r2 < 64 → allowed (code3 41 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 52, r2, r3, r4, r5]) - hH (keyL [41, 52, r2, r3, r4, r5]) +
      hV (keyT [41, 52, r2, r3, r4, r5]) - hV (keyB [41, 52, r2, r3, r4, r5]) + FzF zq [41, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_52 = true := by decide +kernel
  simp only [chkB41_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 53, r2, r3, r4, r5]) - hH (keyL [41, 53, r2, r3, r4, r5]) +
      hV (keyT [41, 53, r2, r3, r4, r5]) - hV (keyB [41, 53, r2, r3, r4, r5]) + FzF zq [41, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_53 :
    ∀ r2, r2 < 64 → allowed (code3 41 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 53, r2, r3, r4, r5]) - hH (keyL [41, 53, r2, r3, r4, r5]) +
      hV (keyT [41, 53, r2, r3, r4, r5]) - hV (keyB [41, 53, r2, r3, r4, r5]) + FzF zq [41, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_53 = true := by decide +kernel
  simp only [chkB41_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 54, r2, r3, r4, r5]) - hH (keyL [41, 54, r2, r3, r4, r5]) +
      hV (keyT [41, 54, r2, r3, r4, r5]) - hV (keyB [41, 54, r2, r3, r4, r5]) + FzF zq [41, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_54 :
    ∀ r2, r2 < 64 → allowed (code3 41 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 54, r2, r3, r4, r5]) - hH (keyL [41, 54, r2, r3, r4, r5]) +
      hV (keyT [41, 54, r2, r3, r4, r5]) - hV (keyB [41, 54, r2, r3, r4, r5]) + FzF zq [41, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_54 = true := by decide +kernel
  simp only [chkB41_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 55, r2, r3, r4, r5]) - hH (keyL [41, 55, r2, r3, r4, r5]) +
      hV (keyT [41, 55, r2, r3, r4, r5]) - hV (keyB [41, 55, r2, r3, r4, r5]) + FzF zq [41, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_55 :
    ∀ r2, r2 < 64 → allowed (code3 41 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 55, r2, r3, r4, r5]) - hH (keyL [41, 55, r2, r3, r4, r5]) +
      hV (keyT [41, 55, r2, r3, r4, r5]) - hV (keyB [41, 55, r2, r3, r4, r5]) + FzF zq [41, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_55 = true := by decide +kernel
  simp only [chkB41_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 56, r2, r3, r4, r5]) - hH (keyL [41, 56, r2, r3, r4, r5]) +
      hV (keyT [41, 56, r2, r3, r4, r5]) - hV (keyB [41, 56, r2, r3, r4, r5]) + FzF zq [41, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_56 :
    ∀ r2, r2 < 64 → allowed (code3 41 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 56, r2, r3, r4, r5]) - hH (keyL [41, 56, r2, r3, r4, r5]) +
      hV (keyT [41, 56, r2, r3, r4, r5]) - hV (keyB [41, 56, r2, r3, r4, r5]) + FzF zq [41, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_56 = true := by decide +kernel
  simp only [chkB41_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 57, r2, r3, r4, r5]) - hH (keyL [41, 57, r2, r3, r4, r5]) +
      hV (keyT [41, 57, r2, r3, r4, r5]) - hV (keyB [41, 57, r2, r3, r4, r5]) + FzF zq [41, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_57 :
    ∀ r2, r2 < 64 → allowed (code3 41 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 57, r2, r3, r4, r5]) - hH (keyL [41, 57, r2, r3, r4, r5]) +
      hV (keyT [41, 57, r2, r3, r4, r5]) - hV (keyB [41, 57, r2, r3, r4, r5]) + FzF zq [41, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_57 = true := by decide +kernel
  simp only [chkB41_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 58, r2, r3, r4, r5]) - hH (keyL [41, 58, r2, r3, r4, r5]) +
      hV (keyT [41, 58, r2, r3, r4, r5]) - hV (keyB [41, 58, r2, r3, r4, r5]) + FzF zq [41, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_58 :
    ∀ r2, r2 < 64 → allowed (code3 41 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 58, r2, r3, r4, r5]) - hH (keyL [41, 58, r2, r3, r4, r5]) +
      hV (keyT [41, 58, r2, r3, r4, r5]) - hV (keyB [41, 58, r2, r3, r4, r5]) + FzF zq [41, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_58 = true := by decide +kernel
  simp only [chkB41_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 59, r2, r3, r4, r5]) - hH (keyL [41, 59, r2, r3, r4, r5]) +
      hV (keyT [41, 59, r2, r3, r4, r5]) - hV (keyB [41, 59, r2, r3, r4, r5]) + FzF zq [41, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_59 :
    ∀ r2, r2 < 64 → allowed (code3 41 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 59, r2, r3, r4, r5]) - hH (keyL [41, 59, r2, r3, r4, r5]) +
      hV (keyT [41, 59, r2, r3, r4, r5]) - hV (keyB [41, 59, r2, r3, r4, r5]) + FzF zq [41, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_59 = true := by decide +kernel
  simp only [chkB41_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 60, r2, r3, r4, r5]) - hH (keyL [41, 60, r2, r3, r4, r5]) +
      hV (keyT [41, 60, r2, r3, r4, r5]) - hV (keyB [41, 60, r2, r3, r4, r5]) + FzF zq [41, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_60 :
    ∀ r2, r2 < 64 → allowed (code3 41 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 60, r2, r3, r4, r5]) - hH (keyL [41, 60, r2, r3, r4, r5]) +
      hV (keyT [41, 60, r2, r3, r4, r5]) - hV (keyB [41, 60, r2, r3, r4, r5]) + FzF zq [41, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_60 = true := by decide +kernel
  simp only [chkB41_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 61, r2, r3, r4, r5]) - hH (keyL [41, 61, r2, r3, r4, r5]) +
      hV (keyT [41, 61, r2, r3, r4, r5]) - hV (keyB [41, 61, r2, r3, r4, r5]) + FzF zq [41, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_61 :
    ∀ r2, r2 < 64 → allowed (code3 41 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 61, r2, r3, r4, r5]) - hH (keyL [41, 61, r2, r3, r4, r5]) +
      hV (keyT [41, 61, r2, r3, r4, r5]) - hV (keyB [41, 61, r2, r3, r4, r5]) + FzF zq [41, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_61 = true := by decide +kernel
  simp only [chkB41_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 62, r2, r3, r4, r5]) - hH (keyL [41, 62, r2, r3, r4, r5]) +
      hV (keyT [41, 62, r2, r3, r4, r5]) - hV (keyB [41, 62, r2, r3, r4, r5]) + FzF zq [41, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_62 :
    ∀ r2, r2 < 64 → allowed (code3 41 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 62, r2, r3, r4, r5]) - hH (keyL [41, 62, r2, r3, r4, r5]) +
      hV (keyT [41, 62, r2, r3, r4, r5]) - hV (keyB [41, 62, r2, r3, r4, r5]) + FzF zq [41, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_62 = true := by decide +kernel
  simp only [chkB41_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB41_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 41 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [41, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 63, r2, r3, r4, r5]) - hH (keyL [41, 63, r2, r3, r4, r5]) +
      hV (keyT [41, 63, r2, r3, r4, r5]) - hV (keyB [41, 63, r2, r3, r4, r5]) + FzF zq [41, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk41_63 :
    ∀ r2, r2 < 64 → allowed (code3 41 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, 63, r2, r3, r4, r5]) - hH (keyL [41, 63, r2, r3, r4, r5]) +
      hV (keyT [41, 63, r2, r3, r4, r5]) - hV (keyB [41, 63, r2, r3, r4, r5]) + FzF zq [41, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB41_63 = true := by decide +kernel
  simp only [chkB41_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 41 satisfies the certificate inequality. -/
theorem chk41 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 41 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [41, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [41, r1, r2, r3, r4, r5]) - hH (keyL [41, r1, r2, r3, r4, r5]) +
      hV (keyT [41, r1, r2, r3, r4, r5]) - hV (keyB [41, r1, r2, r3, r4, r5]) + FzF zq [41, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk41_0
  · exact chk41_1
  · exact chk41_2
  · exact chk41_3
  · exact chk41_4
  · exact chk41_5
  · exact chk41_6
  · exact chk41_7
  · exact chk41_8
  · exact chk41_9
  · exact chk41_10
  · exact chk41_11
  · exact chk41_12
  · exact chk41_13
  · exact chk41_14
  · exact chk41_15
  · exact chk41_16
  · exact chk41_17
  · exact chk41_18
  · exact chk41_19
  · exact chk41_20
  · exact chk41_21
  · exact chk41_22
  · exact chk41_23
  · exact chk41_24
  · exact chk41_25
  · exact chk41_26
  · exact chk41_27
  · exact chk41_28
  · exact chk41_29
  · exact chk41_30
  · exact chk41_31
  · exact chk41_32
  · exact chk41_33
  · exact chk41_34
  · exact chk41_35
  · exact chk41_36
  · exact chk41_37
  · exact chk41_38
  · exact chk41_39
  · exact chk41_40
  · exact chk41_41
  · exact chk41_42
  · exact chk41_43
  · exact chk41_44
  · exact chk41_45
  · exact chk41_46
  · exact chk41_47
  · exact chk41_48
  · exact chk41_49
  · exact chk41_50
  · exact chk41_51
  · exact chk41_52
  · exact chk41_53
  · exact chk41_54
  · exact chk41_55
  · exact chk41_56
  · exact chk41_57
  · exact chk41_58
  · exact chk41_59
  · exact chk41_60
  · exact chk41_61
  · exact chk41_62
  · exact chk41_63

end ThinCoupled.Proto6
