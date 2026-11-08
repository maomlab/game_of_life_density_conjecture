import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB29_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 0, r2, r3, r4, r5]) - hH (keyL [29, 0, r2, r3, r4, r5]) +
      hV (keyT [29, 0, r2, r3, r4, r5]) - hV (keyB [29, 0, r2, r3, r4, r5]) + FzF zq [29, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_0 :
    ∀ r2, r2 < 64 → allowed (code3 29 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 0, r2, r3, r4, r5]) - hH (keyL [29, 0, r2, r3, r4, r5]) +
      hV (keyT [29, 0, r2, r3, r4, r5]) - hV (keyB [29, 0, r2, r3, r4, r5]) + FzF zq [29, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_0 = true := by decide +kernel
  simp only [chkB29_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 1, r2, r3, r4, r5]) - hH (keyL [29, 1, r2, r3, r4, r5]) +
      hV (keyT [29, 1, r2, r3, r4, r5]) - hV (keyB [29, 1, r2, r3, r4, r5]) + FzF zq [29, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_1 :
    ∀ r2, r2 < 64 → allowed (code3 29 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 1, r2, r3, r4, r5]) - hH (keyL [29, 1, r2, r3, r4, r5]) +
      hV (keyT [29, 1, r2, r3, r4, r5]) - hV (keyB [29, 1, r2, r3, r4, r5]) + FzF zq [29, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_1 = true := by decide +kernel
  simp only [chkB29_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 2, r2, r3, r4, r5]) - hH (keyL [29, 2, r2, r3, r4, r5]) +
      hV (keyT [29, 2, r2, r3, r4, r5]) - hV (keyB [29, 2, r2, r3, r4, r5]) + FzF zq [29, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_2 :
    ∀ r2, r2 < 64 → allowed (code3 29 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 2, r2, r3, r4, r5]) - hH (keyL [29, 2, r2, r3, r4, r5]) +
      hV (keyT [29, 2, r2, r3, r4, r5]) - hV (keyB [29, 2, r2, r3, r4, r5]) + FzF zq [29, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_2 = true := by decide +kernel
  simp only [chkB29_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 3, r2, r3, r4, r5]) - hH (keyL [29, 3, r2, r3, r4, r5]) +
      hV (keyT [29, 3, r2, r3, r4, r5]) - hV (keyB [29, 3, r2, r3, r4, r5]) + FzF zq [29, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_3 :
    ∀ r2, r2 < 64 → allowed (code3 29 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 3, r2, r3, r4, r5]) - hH (keyL [29, 3, r2, r3, r4, r5]) +
      hV (keyT [29, 3, r2, r3, r4, r5]) - hV (keyB [29, 3, r2, r3, r4, r5]) + FzF zq [29, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_3 = true := by decide +kernel
  simp only [chkB29_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 4, r2, r3, r4, r5]) - hH (keyL [29, 4, r2, r3, r4, r5]) +
      hV (keyT [29, 4, r2, r3, r4, r5]) - hV (keyB [29, 4, r2, r3, r4, r5]) + FzF zq [29, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_4 :
    ∀ r2, r2 < 64 → allowed (code3 29 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 4, r2, r3, r4, r5]) - hH (keyL [29, 4, r2, r3, r4, r5]) +
      hV (keyT [29, 4, r2, r3, r4, r5]) - hV (keyB [29, 4, r2, r3, r4, r5]) + FzF zq [29, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_4 = true := by decide +kernel
  simp only [chkB29_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 5, r2, r3, r4, r5]) - hH (keyL [29, 5, r2, r3, r4, r5]) +
      hV (keyT [29, 5, r2, r3, r4, r5]) - hV (keyB [29, 5, r2, r3, r4, r5]) + FzF zq [29, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_5 :
    ∀ r2, r2 < 64 → allowed (code3 29 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 5, r2, r3, r4, r5]) - hH (keyL [29, 5, r2, r3, r4, r5]) +
      hV (keyT [29, 5, r2, r3, r4, r5]) - hV (keyB [29, 5, r2, r3, r4, r5]) + FzF zq [29, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_5 = true := by decide +kernel
  simp only [chkB29_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 6, r2, r3, r4, r5]) - hH (keyL [29, 6, r2, r3, r4, r5]) +
      hV (keyT [29, 6, r2, r3, r4, r5]) - hV (keyB [29, 6, r2, r3, r4, r5]) + FzF zq [29, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_6 :
    ∀ r2, r2 < 64 → allowed (code3 29 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 6, r2, r3, r4, r5]) - hH (keyL [29, 6, r2, r3, r4, r5]) +
      hV (keyT [29, 6, r2, r3, r4, r5]) - hV (keyB [29, 6, r2, r3, r4, r5]) + FzF zq [29, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_6 = true := by decide +kernel
  simp only [chkB29_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 7, r2, r3, r4, r5]) - hH (keyL [29, 7, r2, r3, r4, r5]) +
      hV (keyT [29, 7, r2, r3, r4, r5]) - hV (keyB [29, 7, r2, r3, r4, r5]) + FzF zq [29, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_7 :
    ∀ r2, r2 < 64 → allowed (code3 29 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 7, r2, r3, r4, r5]) - hH (keyL [29, 7, r2, r3, r4, r5]) +
      hV (keyT [29, 7, r2, r3, r4, r5]) - hV (keyB [29, 7, r2, r3, r4, r5]) + FzF zq [29, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_7 = true := by decide +kernel
  simp only [chkB29_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 8, r2, r3, r4, r5]) - hH (keyL [29, 8, r2, r3, r4, r5]) +
      hV (keyT [29, 8, r2, r3, r4, r5]) - hV (keyB [29, 8, r2, r3, r4, r5]) + FzF zq [29, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_8 :
    ∀ r2, r2 < 64 → allowed (code3 29 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 8, r2, r3, r4, r5]) - hH (keyL [29, 8, r2, r3, r4, r5]) +
      hV (keyT [29, 8, r2, r3, r4, r5]) - hV (keyB [29, 8, r2, r3, r4, r5]) + FzF zq [29, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_8 = true := by decide +kernel
  simp only [chkB29_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 9, r2, r3, r4, r5]) - hH (keyL [29, 9, r2, r3, r4, r5]) +
      hV (keyT [29, 9, r2, r3, r4, r5]) - hV (keyB [29, 9, r2, r3, r4, r5]) + FzF zq [29, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_9 :
    ∀ r2, r2 < 64 → allowed (code3 29 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 9, r2, r3, r4, r5]) - hH (keyL [29, 9, r2, r3, r4, r5]) +
      hV (keyT [29, 9, r2, r3, r4, r5]) - hV (keyB [29, 9, r2, r3, r4, r5]) + FzF zq [29, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_9 = true := by decide +kernel
  simp only [chkB29_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 10, r2, r3, r4, r5]) - hH (keyL [29, 10, r2, r3, r4, r5]) +
      hV (keyT [29, 10, r2, r3, r4, r5]) - hV (keyB [29, 10, r2, r3, r4, r5]) + FzF zq [29, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_10 :
    ∀ r2, r2 < 64 → allowed (code3 29 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 10, r2, r3, r4, r5]) - hH (keyL [29, 10, r2, r3, r4, r5]) +
      hV (keyT [29, 10, r2, r3, r4, r5]) - hV (keyB [29, 10, r2, r3, r4, r5]) + FzF zq [29, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_10 = true := by decide +kernel
  simp only [chkB29_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 11, r2, r3, r4, r5]) - hH (keyL [29, 11, r2, r3, r4, r5]) +
      hV (keyT [29, 11, r2, r3, r4, r5]) - hV (keyB [29, 11, r2, r3, r4, r5]) + FzF zq [29, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_11 :
    ∀ r2, r2 < 64 → allowed (code3 29 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 11, r2, r3, r4, r5]) - hH (keyL [29, 11, r2, r3, r4, r5]) +
      hV (keyT [29, 11, r2, r3, r4, r5]) - hV (keyB [29, 11, r2, r3, r4, r5]) + FzF zq [29, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_11 = true := by decide +kernel
  simp only [chkB29_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 12, r2, r3, r4, r5]) - hH (keyL [29, 12, r2, r3, r4, r5]) +
      hV (keyT [29, 12, r2, r3, r4, r5]) - hV (keyB [29, 12, r2, r3, r4, r5]) + FzF zq [29, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_12 :
    ∀ r2, r2 < 64 → allowed (code3 29 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 12, r2, r3, r4, r5]) - hH (keyL [29, 12, r2, r3, r4, r5]) +
      hV (keyT [29, 12, r2, r3, r4, r5]) - hV (keyB [29, 12, r2, r3, r4, r5]) + FzF zq [29, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_12 = true := by decide +kernel
  simp only [chkB29_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 13, r2, r3, r4, r5]) - hH (keyL [29, 13, r2, r3, r4, r5]) +
      hV (keyT [29, 13, r2, r3, r4, r5]) - hV (keyB [29, 13, r2, r3, r4, r5]) + FzF zq [29, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_13 :
    ∀ r2, r2 < 64 → allowed (code3 29 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 13, r2, r3, r4, r5]) - hH (keyL [29, 13, r2, r3, r4, r5]) +
      hV (keyT [29, 13, r2, r3, r4, r5]) - hV (keyB [29, 13, r2, r3, r4, r5]) + FzF zq [29, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_13 = true := by decide +kernel
  simp only [chkB29_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 14, r2, r3, r4, r5]) - hH (keyL [29, 14, r2, r3, r4, r5]) +
      hV (keyT [29, 14, r2, r3, r4, r5]) - hV (keyB [29, 14, r2, r3, r4, r5]) + FzF zq [29, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_14 :
    ∀ r2, r2 < 64 → allowed (code3 29 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 14, r2, r3, r4, r5]) - hH (keyL [29, 14, r2, r3, r4, r5]) +
      hV (keyT [29, 14, r2, r3, r4, r5]) - hV (keyB [29, 14, r2, r3, r4, r5]) + FzF zq [29, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_14 = true := by decide +kernel
  simp only [chkB29_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 15, r2, r3, r4, r5]) - hH (keyL [29, 15, r2, r3, r4, r5]) +
      hV (keyT [29, 15, r2, r3, r4, r5]) - hV (keyB [29, 15, r2, r3, r4, r5]) + FzF zq [29, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_15 :
    ∀ r2, r2 < 64 → allowed (code3 29 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 15, r2, r3, r4, r5]) - hH (keyL [29, 15, r2, r3, r4, r5]) +
      hV (keyT [29, 15, r2, r3, r4, r5]) - hV (keyB [29, 15, r2, r3, r4, r5]) + FzF zq [29, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_15 = true := by decide +kernel
  simp only [chkB29_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 16, r2, r3, r4, r5]) - hH (keyL [29, 16, r2, r3, r4, r5]) +
      hV (keyT [29, 16, r2, r3, r4, r5]) - hV (keyB [29, 16, r2, r3, r4, r5]) + FzF zq [29, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_16 :
    ∀ r2, r2 < 64 → allowed (code3 29 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 16, r2, r3, r4, r5]) - hH (keyL [29, 16, r2, r3, r4, r5]) +
      hV (keyT [29, 16, r2, r3, r4, r5]) - hV (keyB [29, 16, r2, r3, r4, r5]) + FzF zq [29, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_16 = true := by decide +kernel
  simp only [chkB29_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 17, r2, r3, r4, r5]) - hH (keyL [29, 17, r2, r3, r4, r5]) +
      hV (keyT [29, 17, r2, r3, r4, r5]) - hV (keyB [29, 17, r2, r3, r4, r5]) + FzF zq [29, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_17 :
    ∀ r2, r2 < 64 → allowed (code3 29 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 17, r2, r3, r4, r5]) - hH (keyL [29, 17, r2, r3, r4, r5]) +
      hV (keyT [29, 17, r2, r3, r4, r5]) - hV (keyB [29, 17, r2, r3, r4, r5]) + FzF zq [29, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_17 = true := by decide +kernel
  simp only [chkB29_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 18, r2, r3, r4, r5]) - hH (keyL [29, 18, r2, r3, r4, r5]) +
      hV (keyT [29, 18, r2, r3, r4, r5]) - hV (keyB [29, 18, r2, r3, r4, r5]) + FzF zq [29, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_18 :
    ∀ r2, r2 < 64 → allowed (code3 29 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 18, r2, r3, r4, r5]) - hH (keyL [29, 18, r2, r3, r4, r5]) +
      hV (keyT [29, 18, r2, r3, r4, r5]) - hV (keyB [29, 18, r2, r3, r4, r5]) + FzF zq [29, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_18 = true := by decide +kernel
  simp only [chkB29_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 19, r2, r3, r4, r5]) - hH (keyL [29, 19, r2, r3, r4, r5]) +
      hV (keyT [29, 19, r2, r3, r4, r5]) - hV (keyB [29, 19, r2, r3, r4, r5]) + FzF zq [29, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_19 :
    ∀ r2, r2 < 64 → allowed (code3 29 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 19, r2, r3, r4, r5]) - hH (keyL [29, 19, r2, r3, r4, r5]) +
      hV (keyT [29, 19, r2, r3, r4, r5]) - hV (keyB [29, 19, r2, r3, r4, r5]) + FzF zq [29, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_19 = true := by decide +kernel
  simp only [chkB29_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 20, r2, r3, r4, r5]) - hH (keyL [29, 20, r2, r3, r4, r5]) +
      hV (keyT [29, 20, r2, r3, r4, r5]) - hV (keyB [29, 20, r2, r3, r4, r5]) + FzF zq [29, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_20 :
    ∀ r2, r2 < 64 → allowed (code3 29 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 20, r2, r3, r4, r5]) - hH (keyL [29, 20, r2, r3, r4, r5]) +
      hV (keyT [29, 20, r2, r3, r4, r5]) - hV (keyB [29, 20, r2, r3, r4, r5]) + FzF zq [29, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_20 = true := by decide +kernel
  simp only [chkB29_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 21, r2, r3, r4, r5]) - hH (keyL [29, 21, r2, r3, r4, r5]) +
      hV (keyT [29, 21, r2, r3, r4, r5]) - hV (keyB [29, 21, r2, r3, r4, r5]) + FzF zq [29, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_21 :
    ∀ r2, r2 < 64 → allowed (code3 29 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 21, r2, r3, r4, r5]) - hH (keyL [29, 21, r2, r3, r4, r5]) +
      hV (keyT [29, 21, r2, r3, r4, r5]) - hV (keyB [29, 21, r2, r3, r4, r5]) + FzF zq [29, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_21 = true := by decide +kernel
  simp only [chkB29_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 22, r2, r3, r4, r5]) - hH (keyL [29, 22, r2, r3, r4, r5]) +
      hV (keyT [29, 22, r2, r3, r4, r5]) - hV (keyB [29, 22, r2, r3, r4, r5]) + FzF zq [29, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_22 :
    ∀ r2, r2 < 64 → allowed (code3 29 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 22, r2, r3, r4, r5]) - hH (keyL [29, 22, r2, r3, r4, r5]) +
      hV (keyT [29, 22, r2, r3, r4, r5]) - hV (keyB [29, 22, r2, r3, r4, r5]) + FzF zq [29, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_22 = true := by decide +kernel
  simp only [chkB29_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 23, r2, r3, r4, r5]) - hH (keyL [29, 23, r2, r3, r4, r5]) +
      hV (keyT [29, 23, r2, r3, r4, r5]) - hV (keyB [29, 23, r2, r3, r4, r5]) + FzF zq [29, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_23 :
    ∀ r2, r2 < 64 → allowed (code3 29 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 23, r2, r3, r4, r5]) - hH (keyL [29, 23, r2, r3, r4, r5]) +
      hV (keyT [29, 23, r2, r3, r4, r5]) - hV (keyB [29, 23, r2, r3, r4, r5]) + FzF zq [29, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_23 = true := by decide +kernel
  simp only [chkB29_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 24, r2, r3, r4, r5]) - hH (keyL [29, 24, r2, r3, r4, r5]) +
      hV (keyT [29, 24, r2, r3, r4, r5]) - hV (keyB [29, 24, r2, r3, r4, r5]) + FzF zq [29, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_24 :
    ∀ r2, r2 < 64 → allowed (code3 29 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 24, r2, r3, r4, r5]) - hH (keyL [29, 24, r2, r3, r4, r5]) +
      hV (keyT [29, 24, r2, r3, r4, r5]) - hV (keyB [29, 24, r2, r3, r4, r5]) + FzF zq [29, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_24 = true := by decide +kernel
  simp only [chkB29_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 25, r2, r3, r4, r5]) - hH (keyL [29, 25, r2, r3, r4, r5]) +
      hV (keyT [29, 25, r2, r3, r4, r5]) - hV (keyB [29, 25, r2, r3, r4, r5]) + FzF zq [29, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_25 :
    ∀ r2, r2 < 64 → allowed (code3 29 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 25, r2, r3, r4, r5]) - hH (keyL [29, 25, r2, r3, r4, r5]) +
      hV (keyT [29, 25, r2, r3, r4, r5]) - hV (keyB [29, 25, r2, r3, r4, r5]) + FzF zq [29, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_25 = true := by decide +kernel
  simp only [chkB29_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 26, r2, r3, r4, r5]) - hH (keyL [29, 26, r2, r3, r4, r5]) +
      hV (keyT [29, 26, r2, r3, r4, r5]) - hV (keyB [29, 26, r2, r3, r4, r5]) + FzF zq [29, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_26 :
    ∀ r2, r2 < 64 → allowed (code3 29 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 26, r2, r3, r4, r5]) - hH (keyL [29, 26, r2, r3, r4, r5]) +
      hV (keyT [29, 26, r2, r3, r4, r5]) - hV (keyB [29, 26, r2, r3, r4, r5]) + FzF zq [29, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_26 = true := by decide +kernel
  simp only [chkB29_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 27, r2, r3, r4, r5]) - hH (keyL [29, 27, r2, r3, r4, r5]) +
      hV (keyT [29, 27, r2, r3, r4, r5]) - hV (keyB [29, 27, r2, r3, r4, r5]) + FzF zq [29, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_27 :
    ∀ r2, r2 < 64 → allowed (code3 29 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 27, r2, r3, r4, r5]) - hH (keyL [29, 27, r2, r3, r4, r5]) +
      hV (keyT [29, 27, r2, r3, r4, r5]) - hV (keyB [29, 27, r2, r3, r4, r5]) + FzF zq [29, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_27 = true := by decide +kernel
  simp only [chkB29_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 28, r2, r3, r4, r5]) - hH (keyL [29, 28, r2, r3, r4, r5]) +
      hV (keyT [29, 28, r2, r3, r4, r5]) - hV (keyB [29, 28, r2, r3, r4, r5]) + FzF zq [29, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_28 :
    ∀ r2, r2 < 64 → allowed (code3 29 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 28, r2, r3, r4, r5]) - hH (keyL [29, 28, r2, r3, r4, r5]) +
      hV (keyT [29, 28, r2, r3, r4, r5]) - hV (keyB [29, 28, r2, r3, r4, r5]) + FzF zq [29, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_28 = true := by decide +kernel
  simp only [chkB29_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 29, r2, r3, r4, r5]) - hH (keyL [29, 29, r2, r3, r4, r5]) +
      hV (keyT [29, 29, r2, r3, r4, r5]) - hV (keyB [29, 29, r2, r3, r4, r5]) + FzF zq [29, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_29 :
    ∀ r2, r2 < 64 → allowed (code3 29 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 29, r2, r3, r4, r5]) - hH (keyL [29, 29, r2, r3, r4, r5]) +
      hV (keyT [29, 29, r2, r3, r4, r5]) - hV (keyB [29, 29, r2, r3, r4, r5]) + FzF zq [29, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_29 = true := by decide +kernel
  simp only [chkB29_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 30, r2, r3, r4, r5]) - hH (keyL [29, 30, r2, r3, r4, r5]) +
      hV (keyT [29, 30, r2, r3, r4, r5]) - hV (keyB [29, 30, r2, r3, r4, r5]) + FzF zq [29, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_30 :
    ∀ r2, r2 < 64 → allowed (code3 29 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 30, r2, r3, r4, r5]) - hH (keyL [29, 30, r2, r3, r4, r5]) +
      hV (keyT [29, 30, r2, r3, r4, r5]) - hV (keyB [29, 30, r2, r3, r4, r5]) + FzF zq [29, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_30 = true := by decide +kernel
  simp only [chkB29_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 31, r2, r3, r4, r5]) - hH (keyL [29, 31, r2, r3, r4, r5]) +
      hV (keyT [29, 31, r2, r3, r4, r5]) - hV (keyB [29, 31, r2, r3, r4, r5]) + FzF zq [29, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_31 :
    ∀ r2, r2 < 64 → allowed (code3 29 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 31, r2, r3, r4, r5]) - hH (keyL [29, 31, r2, r3, r4, r5]) +
      hV (keyT [29, 31, r2, r3, r4, r5]) - hV (keyB [29, 31, r2, r3, r4, r5]) + FzF zq [29, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_31 = true := by decide +kernel
  simp only [chkB29_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 32, r2, r3, r4, r5]) - hH (keyL [29, 32, r2, r3, r4, r5]) +
      hV (keyT [29, 32, r2, r3, r4, r5]) - hV (keyB [29, 32, r2, r3, r4, r5]) + FzF zq [29, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_32 :
    ∀ r2, r2 < 64 → allowed (code3 29 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 32, r2, r3, r4, r5]) - hH (keyL [29, 32, r2, r3, r4, r5]) +
      hV (keyT [29, 32, r2, r3, r4, r5]) - hV (keyB [29, 32, r2, r3, r4, r5]) + FzF zq [29, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_32 = true := by decide +kernel
  simp only [chkB29_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 33, r2, r3, r4, r5]) - hH (keyL [29, 33, r2, r3, r4, r5]) +
      hV (keyT [29, 33, r2, r3, r4, r5]) - hV (keyB [29, 33, r2, r3, r4, r5]) + FzF zq [29, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_33 :
    ∀ r2, r2 < 64 → allowed (code3 29 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 33, r2, r3, r4, r5]) - hH (keyL [29, 33, r2, r3, r4, r5]) +
      hV (keyT [29, 33, r2, r3, r4, r5]) - hV (keyB [29, 33, r2, r3, r4, r5]) + FzF zq [29, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_33 = true := by decide +kernel
  simp only [chkB29_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 34, r2, r3, r4, r5]) - hH (keyL [29, 34, r2, r3, r4, r5]) +
      hV (keyT [29, 34, r2, r3, r4, r5]) - hV (keyB [29, 34, r2, r3, r4, r5]) + FzF zq [29, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_34 :
    ∀ r2, r2 < 64 → allowed (code3 29 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 34, r2, r3, r4, r5]) - hH (keyL [29, 34, r2, r3, r4, r5]) +
      hV (keyT [29, 34, r2, r3, r4, r5]) - hV (keyB [29, 34, r2, r3, r4, r5]) + FzF zq [29, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_34 = true := by decide +kernel
  simp only [chkB29_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 35, r2, r3, r4, r5]) - hH (keyL [29, 35, r2, r3, r4, r5]) +
      hV (keyT [29, 35, r2, r3, r4, r5]) - hV (keyB [29, 35, r2, r3, r4, r5]) + FzF zq [29, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_35 :
    ∀ r2, r2 < 64 → allowed (code3 29 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 35, r2, r3, r4, r5]) - hH (keyL [29, 35, r2, r3, r4, r5]) +
      hV (keyT [29, 35, r2, r3, r4, r5]) - hV (keyB [29, 35, r2, r3, r4, r5]) + FzF zq [29, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_35 = true := by decide +kernel
  simp only [chkB29_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 36, r2, r3, r4, r5]) - hH (keyL [29, 36, r2, r3, r4, r5]) +
      hV (keyT [29, 36, r2, r3, r4, r5]) - hV (keyB [29, 36, r2, r3, r4, r5]) + FzF zq [29, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_36 :
    ∀ r2, r2 < 64 → allowed (code3 29 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 36, r2, r3, r4, r5]) - hH (keyL [29, 36, r2, r3, r4, r5]) +
      hV (keyT [29, 36, r2, r3, r4, r5]) - hV (keyB [29, 36, r2, r3, r4, r5]) + FzF zq [29, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_36 = true := by decide +kernel
  simp only [chkB29_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 37, r2, r3, r4, r5]) - hH (keyL [29, 37, r2, r3, r4, r5]) +
      hV (keyT [29, 37, r2, r3, r4, r5]) - hV (keyB [29, 37, r2, r3, r4, r5]) + FzF zq [29, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_37 :
    ∀ r2, r2 < 64 → allowed (code3 29 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 37, r2, r3, r4, r5]) - hH (keyL [29, 37, r2, r3, r4, r5]) +
      hV (keyT [29, 37, r2, r3, r4, r5]) - hV (keyB [29, 37, r2, r3, r4, r5]) + FzF zq [29, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_37 = true := by decide +kernel
  simp only [chkB29_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 38, r2, r3, r4, r5]) - hH (keyL [29, 38, r2, r3, r4, r5]) +
      hV (keyT [29, 38, r2, r3, r4, r5]) - hV (keyB [29, 38, r2, r3, r4, r5]) + FzF zq [29, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_38 :
    ∀ r2, r2 < 64 → allowed (code3 29 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 38, r2, r3, r4, r5]) - hH (keyL [29, 38, r2, r3, r4, r5]) +
      hV (keyT [29, 38, r2, r3, r4, r5]) - hV (keyB [29, 38, r2, r3, r4, r5]) + FzF zq [29, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_38 = true := by decide +kernel
  simp only [chkB29_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 39, r2, r3, r4, r5]) - hH (keyL [29, 39, r2, r3, r4, r5]) +
      hV (keyT [29, 39, r2, r3, r4, r5]) - hV (keyB [29, 39, r2, r3, r4, r5]) + FzF zq [29, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_39 :
    ∀ r2, r2 < 64 → allowed (code3 29 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 39, r2, r3, r4, r5]) - hH (keyL [29, 39, r2, r3, r4, r5]) +
      hV (keyT [29, 39, r2, r3, r4, r5]) - hV (keyB [29, 39, r2, r3, r4, r5]) + FzF zq [29, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_39 = true := by decide +kernel
  simp only [chkB29_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 40, r2, r3, r4, r5]) - hH (keyL [29, 40, r2, r3, r4, r5]) +
      hV (keyT [29, 40, r2, r3, r4, r5]) - hV (keyB [29, 40, r2, r3, r4, r5]) + FzF zq [29, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_40 :
    ∀ r2, r2 < 64 → allowed (code3 29 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 40, r2, r3, r4, r5]) - hH (keyL [29, 40, r2, r3, r4, r5]) +
      hV (keyT [29, 40, r2, r3, r4, r5]) - hV (keyB [29, 40, r2, r3, r4, r5]) + FzF zq [29, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_40 = true := by decide +kernel
  simp only [chkB29_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 41, r2, r3, r4, r5]) - hH (keyL [29, 41, r2, r3, r4, r5]) +
      hV (keyT [29, 41, r2, r3, r4, r5]) - hV (keyB [29, 41, r2, r3, r4, r5]) + FzF zq [29, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_41 :
    ∀ r2, r2 < 64 → allowed (code3 29 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 41, r2, r3, r4, r5]) - hH (keyL [29, 41, r2, r3, r4, r5]) +
      hV (keyT [29, 41, r2, r3, r4, r5]) - hV (keyB [29, 41, r2, r3, r4, r5]) + FzF zq [29, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_41 = true := by decide +kernel
  simp only [chkB29_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 42, r2, r3, r4, r5]) - hH (keyL [29, 42, r2, r3, r4, r5]) +
      hV (keyT [29, 42, r2, r3, r4, r5]) - hV (keyB [29, 42, r2, r3, r4, r5]) + FzF zq [29, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_42 :
    ∀ r2, r2 < 64 → allowed (code3 29 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 42, r2, r3, r4, r5]) - hH (keyL [29, 42, r2, r3, r4, r5]) +
      hV (keyT [29, 42, r2, r3, r4, r5]) - hV (keyB [29, 42, r2, r3, r4, r5]) + FzF zq [29, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_42 = true := by decide +kernel
  simp only [chkB29_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 43, r2, r3, r4, r5]) - hH (keyL [29, 43, r2, r3, r4, r5]) +
      hV (keyT [29, 43, r2, r3, r4, r5]) - hV (keyB [29, 43, r2, r3, r4, r5]) + FzF zq [29, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_43 :
    ∀ r2, r2 < 64 → allowed (code3 29 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 43, r2, r3, r4, r5]) - hH (keyL [29, 43, r2, r3, r4, r5]) +
      hV (keyT [29, 43, r2, r3, r4, r5]) - hV (keyB [29, 43, r2, r3, r4, r5]) + FzF zq [29, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_43 = true := by decide +kernel
  simp only [chkB29_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 44, r2, r3, r4, r5]) - hH (keyL [29, 44, r2, r3, r4, r5]) +
      hV (keyT [29, 44, r2, r3, r4, r5]) - hV (keyB [29, 44, r2, r3, r4, r5]) + FzF zq [29, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_44 :
    ∀ r2, r2 < 64 → allowed (code3 29 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 44, r2, r3, r4, r5]) - hH (keyL [29, 44, r2, r3, r4, r5]) +
      hV (keyT [29, 44, r2, r3, r4, r5]) - hV (keyB [29, 44, r2, r3, r4, r5]) + FzF zq [29, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_44 = true := by decide +kernel
  simp only [chkB29_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 45, r2, r3, r4, r5]) - hH (keyL [29, 45, r2, r3, r4, r5]) +
      hV (keyT [29, 45, r2, r3, r4, r5]) - hV (keyB [29, 45, r2, r3, r4, r5]) + FzF zq [29, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_45 :
    ∀ r2, r2 < 64 → allowed (code3 29 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 45, r2, r3, r4, r5]) - hH (keyL [29, 45, r2, r3, r4, r5]) +
      hV (keyT [29, 45, r2, r3, r4, r5]) - hV (keyB [29, 45, r2, r3, r4, r5]) + FzF zq [29, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_45 = true := by decide +kernel
  simp only [chkB29_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 46, r2, r3, r4, r5]) - hH (keyL [29, 46, r2, r3, r4, r5]) +
      hV (keyT [29, 46, r2, r3, r4, r5]) - hV (keyB [29, 46, r2, r3, r4, r5]) + FzF zq [29, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_46 :
    ∀ r2, r2 < 64 → allowed (code3 29 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 46, r2, r3, r4, r5]) - hH (keyL [29, 46, r2, r3, r4, r5]) +
      hV (keyT [29, 46, r2, r3, r4, r5]) - hV (keyB [29, 46, r2, r3, r4, r5]) + FzF zq [29, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_46 = true := by decide +kernel
  simp only [chkB29_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 47, r2, r3, r4, r5]) - hH (keyL [29, 47, r2, r3, r4, r5]) +
      hV (keyT [29, 47, r2, r3, r4, r5]) - hV (keyB [29, 47, r2, r3, r4, r5]) + FzF zq [29, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_47 :
    ∀ r2, r2 < 64 → allowed (code3 29 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 47, r2, r3, r4, r5]) - hH (keyL [29, 47, r2, r3, r4, r5]) +
      hV (keyT [29, 47, r2, r3, r4, r5]) - hV (keyB [29, 47, r2, r3, r4, r5]) + FzF zq [29, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_47 = true := by decide +kernel
  simp only [chkB29_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 48, r2, r3, r4, r5]) - hH (keyL [29, 48, r2, r3, r4, r5]) +
      hV (keyT [29, 48, r2, r3, r4, r5]) - hV (keyB [29, 48, r2, r3, r4, r5]) + FzF zq [29, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_48 :
    ∀ r2, r2 < 64 → allowed (code3 29 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 48, r2, r3, r4, r5]) - hH (keyL [29, 48, r2, r3, r4, r5]) +
      hV (keyT [29, 48, r2, r3, r4, r5]) - hV (keyB [29, 48, r2, r3, r4, r5]) + FzF zq [29, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_48 = true := by decide +kernel
  simp only [chkB29_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 49, r2, r3, r4, r5]) - hH (keyL [29, 49, r2, r3, r4, r5]) +
      hV (keyT [29, 49, r2, r3, r4, r5]) - hV (keyB [29, 49, r2, r3, r4, r5]) + FzF zq [29, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_49 :
    ∀ r2, r2 < 64 → allowed (code3 29 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 49, r2, r3, r4, r5]) - hH (keyL [29, 49, r2, r3, r4, r5]) +
      hV (keyT [29, 49, r2, r3, r4, r5]) - hV (keyB [29, 49, r2, r3, r4, r5]) + FzF zq [29, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_49 = true := by decide +kernel
  simp only [chkB29_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 50, r2, r3, r4, r5]) - hH (keyL [29, 50, r2, r3, r4, r5]) +
      hV (keyT [29, 50, r2, r3, r4, r5]) - hV (keyB [29, 50, r2, r3, r4, r5]) + FzF zq [29, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_50 :
    ∀ r2, r2 < 64 → allowed (code3 29 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 50, r2, r3, r4, r5]) - hH (keyL [29, 50, r2, r3, r4, r5]) +
      hV (keyT [29, 50, r2, r3, r4, r5]) - hV (keyB [29, 50, r2, r3, r4, r5]) + FzF zq [29, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_50 = true := by decide +kernel
  simp only [chkB29_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 51, r2, r3, r4, r5]) - hH (keyL [29, 51, r2, r3, r4, r5]) +
      hV (keyT [29, 51, r2, r3, r4, r5]) - hV (keyB [29, 51, r2, r3, r4, r5]) + FzF zq [29, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_51 :
    ∀ r2, r2 < 64 → allowed (code3 29 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 51, r2, r3, r4, r5]) - hH (keyL [29, 51, r2, r3, r4, r5]) +
      hV (keyT [29, 51, r2, r3, r4, r5]) - hV (keyB [29, 51, r2, r3, r4, r5]) + FzF zq [29, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_51 = true := by decide +kernel
  simp only [chkB29_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 52, r2, r3, r4, r5]) - hH (keyL [29, 52, r2, r3, r4, r5]) +
      hV (keyT [29, 52, r2, r3, r4, r5]) - hV (keyB [29, 52, r2, r3, r4, r5]) + FzF zq [29, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_52 :
    ∀ r2, r2 < 64 → allowed (code3 29 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 52, r2, r3, r4, r5]) - hH (keyL [29, 52, r2, r3, r4, r5]) +
      hV (keyT [29, 52, r2, r3, r4, r5]) - hV (keyB [29, 52, r2, r3, r4, r5]) + FzF zq [29, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_52 = true := by decide +kernel
  simp only [chkB29_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 53, r2, r3, r4, r5]) - hH (keyL [29, 53, r2, r3, r4, r5]) +
      hV (keyT [29, 53, r2, r3, r4, r5]) - hV (keyB [29, 53, r2, r3, r4, r5]) + FzF zq [29, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_53 :
    ∀ r2, r2 < 64 → allowed (code3 29 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 53, r2, r3, r4, r5]) - hH (keyL [29, 53, r2, r3, r4, r5]) +
      hV (keyT [29, 53, r2, r3, r4, r5]) - hV (keyB [29, 53, r2, r3, r4, r5]) + FzF zq [29, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_53 = true := by decide +kernel
  simp only [chkB29_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 54, r2, r3, r4, r5]) - hH (keyL [29, 54, r2, r3, r4, r5]) +
      hV (keyT [29, 54, r2, r3, r4, r5]) - hV (keyB [29, 54, r2, r3, r4, r5]) + FzF zq [29, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_54 :
    ∀ r2, r2 < 64 → allowed (code3 29 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 54, r2, r3, r4, r5]) - hH (keyL [29, 54, r2, r3, r4, r5]) +
      hV (keyT [29, 54, r2, r3, r4, r5]) - hV (keyB [29, 54, r2, r3, r4, r5]) + FzF zq [29, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_54 = true := by decide +kernel
  simp only [chkB29_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 55, r2, r3, r4, r5]) - hH (keyL [29, 55, r2, r3, r4, r5]) +
      hV (keyT [29, 55, r2, r3, r4, r5]) - hV (keyB [29, 55, r2, r3, r4, r5]) + FzF zq [29, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_55 :
    ∀ r2, r2 < 64 → allowed (code3 29 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 55, r2, r3, r4, r5]) - hH (keyL [29, 55, r2, r3, r4, r5]) +
      hV (keyT [29, 55, r2, r3, r4, r5]) - hV (keyB [29, 55, r2, r3, r4, r5]) + FzF zq [29, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_55 = true := by decide +kernel
  simp only [chkB29_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 56, r2, r3, r4, r5]) - hH (keyL [29, 56, r2, r3, r4, r5]) +
      hV (keyT [29, 56, r2, r3, r4, r5]) - hV (keyB [29, 56, r2, r3, r4, r5]) + FzF zq [29, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_56 :
    ∀ r2, r2 < 64 → allowed (code3 29 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 56, r2, r3, r4, r5]) - hH (keyL [29, 56, r2, r3, r4, r5]) +
      hV (keyT [29, 56, r2, r3, r4, r5]) - hV (keyB [29, 56, r2, r3, r4, r5]) + FzF zq [29, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_56 = true := by decide +kernel
  simp only [chkB29_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 57, r2, r3, r4, r5]) - hH (keyL [29, 57, r2, r3, r4, r5]) +
      hV (keyT [29, 57, r2, r3, r4, r5]) - hV (keyB [29, 57, r2, r3, r4, r5]) + FzF zq [29, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_57 :
    ∀ r2, r2 < 64 → allowed (code3 29 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 57, r2, r3, r4, r5]) - hH (keyL [29, 57, r2, r3, r4, r5]) +
      hV (keyT [29, 57, r2, r3, r4, r5]) - hV (keyB [29, 57, r2, r3, r4, r5]) + FzF zq [29, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_57 = true := by decide +kernel
  simp only [chkB29_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 58, r2, r3, r4, r5]) - hH (keyL [29, 58, r2, r3, r4, r5]) +
      hV (keyT [29, 58, r2, r3, r4, r5]) - hV (keyB [29, 58, r2, r3, r4, r5]) + FzF zq [29, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_58 :
    ∀ r2, r2 < 64 → allowed (code3 29 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 58, r2, r3, r4, r5]) - hH (keyL [29, 58, r2, r3, r4, r5]) +
      hV (keyT [29, 58, r2, r3, r4, r5]) - hV (keyB [29, 58, r2, r3, r4, r5]) + FzF zq [29, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_58 = true := by decide +kernel
  simp only [chkB29_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 59, r2, r3, r4, r5]) - hH (keyL [29, 59, r2, r3, r4, r5]) +
      hV (keyT [29, 59, r2, r3, r4, r5]) - hV (keyB [29, 59, r2, r3, r4, r5]) + FzF zq [29, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_59 :
    ∀ r2, r2 < 64 → allowed (code3 29 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 59, r2, r3, r4, r5]) - hH (keyL [29, 59, r2, r3, r4, r5]) +
      hV (keyT [29, 59, r2, r3, r4, r5]) - hV (keyB [29, 59, r2, r3, r4, r5]) + FzF zq [29, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_59 = true := by decide +kernel
  simp only [chkB29_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 60, r2, r3, r4, r5]) - hH (keyL [29, 60, r2, r3, r4, r5]) +
      hV (keyT [29, 60, r2, r3, r4, r5]) - hV (keyB [29, 60, r2, r3, r4, r5]) + FzF zq [29, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_60 :
    ∀ r2, r2 < 64 → allowed (code3 29 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 60, r2, r3, r4, r5]) - hH (keyL [29, 60, r2, r3, r4, r5]) +
      hV (keyT [29, 60, r2, r3, r4, r5]) - hV (keyB [29, 60, r2, r3, r4, r5]) + FzF zq [29, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_60 = true := by decide +kernel
  simp only [chkB29_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 61, r2, r3, r4, r5]) - hH (keyL [29, 61, r2, r3, r4, r5]) +
      hV (keyT [29, 61, r2, r3, r4, r5]) - hV (keyB [29, 61, r2, r3, r4, r5]) + FzF zq [29, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_61 :
    ∀ r2, r2 < 64 → allowed (code3 29 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 61, r2, r3, r4, r5]) - hH (keyL [29, 61, r2, r3, r4, r5]) +
      hV (keyT [29, 61, r2, r3, r4, r5]) - hV (keyB [29, 61, r2, r3, r4, r5]) + FzF zq [29, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_61 = true := by decide +kernel
  simp only [chkB29_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 62, r2, r3, r4, r5]) - hH (keyL [29, 62, r2, r3, r4, r5]) +
      hV (keyT [29, 62, r2, r3, r4, r5]) - hV (keyB [29, 62, r2, r3, r4, r5]) + FzF zq [29, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_62 :
    ∀ r2, r2 < 64 → allowed (code3 29 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 62, r2, r3, r4, r5]) - hH (keyL [29, 62, r2, r3, r4, r5]) +
      hV (keyT [29, 62, r2, r3, r4, r5]) - hV (keyB [29, 62, r2, r3, r4, r5]) + FzF zq [29, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_62 = true := by decide +kernel
  simp only [chkB29_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB29_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 29 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [29, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 63, r2, r3, r4, r5]) - hH (keyL [29, 63, r2, r3, r4, r5]) +
      hV (keyT [29, 63, r2, r3, r4, r5]) - hV (keyB [29, 63, r2, r3, r4, r5]) + FzF zq [29, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk29_63 :
    ∀ r2, r2 < 64 → allowed (code3 29 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, 63, r2, r3, r4, r5]) - hH (keyL [29, 63, r2, r3, r4, r5]) +
      hV (keyT [29, 63, r2, r3, r4, r5]) - hV (keyB [29, 63, r2, r3, r4, r5]) + FzF zq [29, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB29_63 = true := by decide +kernel
  simp only [chkB29_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 29 satisfies the certificate inequality. -/
theorem chk29 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 29 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [29, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [29, r1, r2, r3, r4, r5]) - hH (keyL [29, r1, r2, r3, r4, r5]) +
      hV (keyT [29, r1, r2, r3, r4, r5]) - hV (keyB [29, r1, r2, r3, r4, r5]) + FzF zq [29, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk29_0
  · exact chk29_1
  · exact chk29_2
  · exact chk29_3
  · exact chk29_4
  · exact chk29_5
  · exact chk29_6
  · exact chk29_7
  · exact chk29_8
  · exact chk29_9
  · exact chk29_10
  · exact chk29_11
  · exact chk29_12
  · exact chk29_13
  · exact chk29_14
  · exact chk29_15
  · exact chk29_16
  · exact chk29_17
  · exact chk29_18
  · exact chk29_19
  · exact chk29_20
  · exact chk29_21
  · exact chk29_22
  · exact chk29_23
  · exact chk29_24
  · exact chk29_25
  · exact chk29_26
  · exact chk29_27
  · exact chk29_28
  · exact chk29_29
  · exact chk29_30
  · exact chk29_31
  · exact chk29_32
  · exact chk29_33
  · exact chk29_34
  · exact chk29_35
  · exact chk29_36
  · exact chk29_37
  · exact chk29_38
  · exact chk29_39
  · exact chk29_40
  · exact chk29_41
  · exact chk29_42
  · exact chk29_43
  · exact chk29_44
  · exact chk29_45
  · exact chk29_46
  · exact chk29_47
  · exact chk29_48
  · exact chk29_49
  · exact chk29_50
  · exact chk29_51
  · exact chk29_52
  · exact chk29_53
  · exact chk29_54
  · exact chk29_55
  · exact chk29_56
  · exact chk29_57
  · exact chk29_58
  · exact chk29_59
  · exact chk29_60
  · exact chk29_61
  · exact chk29_62
  · exact chk29_63

end ThinCoupled.Proto6
