import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB15_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 0, r2, r3, r4, r5]) - hH (keyL [15, 0, r2, r3, r4, r5]) +
      hV (keyT [15, 0, r2, r3, r4, r5]) - hV (keyB [15, 0, r2, r3, r4, r5]) + FzF zq [15, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_0 :
    ∀ r2, r2 < 64 → allowed (code3 15 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 0, r2, r3, r4, r5]) - hH (keyL [15, 0, r2, r3, r4, r5]) +
      hV (keyT [15, 0, r2, r3, r4, r5]) - hV (keyB [15, 0, r2, r3, r4, r5]) + FzF zq [15, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_0 = true := by decide +kernel
  simp only [chkB15_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 1, r2, r3, r4, r5]) - hH (keyL [15, 1, r2, r3, r4, r5]) +
      hV (keyT [15, 1, r2, r3, r4, r5]) - hV (keyB [15, 1, r2, r3, r4, r5]) + FzF zq [15, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_1 :
    ∀ r2, r2 < 64 → allowed (code3 15 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 1, r2, r3, r4, r5]) - hH (keyL [15, 1, r2, r3, r4, r5]) +
      hV (keyT [15, 1, r2, r3, r4, r5]) - hV (keyB [15, 1, r2, r3, r4, r5]) + FzF zq [15, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_1 = true := by decide +kernel
  simp only [chkB15_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 2, r2, r3, r4, r5]) - hH (keyL [15, 2, r2, r3, r4, r5]) +
      hV (keyT [15, 2, r2, r3, r4, r5]) - hV (keyB [15, 2, r2, r3, r4, r5]) + FzF zq [15, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_2 :
    ∀ r2, r2 < 64 → allowed (code3 15 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 2, r2, r3, r4, r5]) - hH (keyL [15, 2, r2, r3, r4, r5]) +
      hV (keyT [15, 2, r2, r3, r4, r5]) - hV (keyB [15, 2, r2, r3, r4, r5]) + FzF zq [15, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_2 = true := by decide +kernel
  simp only [chkB15_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 3, r2, r3, r4, r5]) - hH (keyL [15, 3, r2, r3, r4, r5]) +
      hV (keyT [15, 3, r2, r3, r4, r5]) - hV (keyB [15, 3, r2, r3, r4, r5]) + FzF zq [15, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_3 :
    ∀ r2, r2 < 64 → allowed (code3 15 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 3, r2, r3, r4, r5]) - hH (keyL [15, 3, r2, r3, r4, r5]) +
      hV (keyT [15, 3, r2, r3, r4, r5]) - hV (keyB [15, 3, r2, r3, r4, r5]) + FzF zq [15, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_3 = true := by decide +kernel
  simp only [chkB15_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 4, r2, r3, r4, r5]) - hH (keyL [15, 4, r2, r3, r4, r5]) +
      hV (keyT [15, 4, r2, r3, r4, r5]) - hV (keyB [15, 4, r2, r3, r4, r5]) + FzF zq [15, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_4 :
    ∀ r2, r2 < 64 → allowed (code3 15 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 4, r2, r3, r4, r5]) - hH (keyL [15, 4, r2, r3, r4, r5]) +
      hV (keyT [15, 4, r2, r3, r4, r5]) - hV (keyB [15, 4, r2, r3, r4, r5]) + FzF zq [15, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_4 = true := by decide +kernel
  simp only [chkB15_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 5, r2, r3, r4, r5]) - hH (keyL [15, 5, r2, r3, r4, r5]) +
      hV (keyT [15, 5, r2, r3, r4, r5]) - hV (keyB [15, 5, r2, r3, r4, r5]) + FzF zq [15, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_5 :
    ∀ r2, r2 < 64 → allowed (code3 15 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 5, r2, r3, r4, r5]) - hH (keyL [15, 5, r2, r3, r4, r5]) +
      hV (keyT [15, 5, r2, r3, r4, r5]) - hV (keyB [15, 5, r2, r3, r4, r5]) + FzF zq [15, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_5 = true := by decide +kernel
  simp only [chkB15_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 6, r2, r3, r4, r5]) - hH (keyL [15, 6, r2, r3, r4, r5]) +
      hV (keyT [15, 6, r2, r3, r4, r5]) - hV (keyB [15, 6, r2, r3, r4, r5]) + FzF zq [15, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_6 :
    ∀ r2, r2 < 64 → allowed (code3 15 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 6, r2, r3, r4, r5]) - hH (keyL [15, 6, r2, r3, r4, r5]) +
      hV (keyT [15, 6, r2, r3, r4, r5]) - hV (keyB [15, 6, r2, r3, r4, r5]) + FzF zq [15, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_6 = true := by decide +kernel
  simp only [chkB15_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 7, r2, r3, r4, r5]) - hH (keyL [15, 7, r2, r3, r4, r5]) +
      hV (keyT [15, 7, r2, r3, r4, r5]) - hV (keyB [15, 7, r2, r3, r4, r5]) + FzF zq [15, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_7 :
    ∀ r2, r2 < 64 → allowed (code3 15 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 7, r2, r3, r4, r5]) - hH (keyL [15, 7, r2, r3, r4, r5]) +
      hV (keyT [15, 7, r2, r3, r4, r5]) - hV (keyB [15, 7, r2, r3, r4, r5]) + FzF zq [15, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_7 = true := by decide +kernel
  simp only [chkB15_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 8, r2, r3, r4, r5]) - hH (keyL [15, 8, r2, r3, r4, r5]) +
      hV (keyT [15, 8, r2, r3, r4, r5]) - hV (keyB [15, 8, r2, r3, r4, r5]) + FzF zq [15, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_8 :
    ∀ r2, r2 < 64 → allowed (code3 15 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 8, r2, r3, r4, r5]) - hH (keyL [15, 8, r2, r3, r4, r5]) +
      hV (keyT [15, 8, r2, r3, r4, r5]) - hV (keyB [15, 8, r2, r3, r4, r5]) + FzF zq [15, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_8 = true := by decide +kernel
  simp only [chkB15_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 9, r2, r3, r4, r5]) - hH (keyL [15, 9, r2, r3, r4, r5]) +
      hV (keyT [15, 9, r2, r3, r4, r5]) - hV (keyB [15, 9, r2, r3, r4, r5]) + FzF zq [15, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_9 :
    ∀ r2, r2 < 64 → allowed (code3 15 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 9, r2, r3, r4, r5]) - hH (keyL [15, 9, r2, r3, r4, r5]) +
      hV (keyT [15, 9, r2, r3, r4, r5]) - hV (keyB [15, 9, r2, r3, r4, r5]) + FzF zq [15, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_9 = true := by decide +kernel
  simp only [chkB15_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 10, r2, r3, r4, r5]) - hH (keyL [15, 10, r2, r3, r4, r5]) +
      hV (keyT [15, 10, r2, r3, r4, r5]) - hV (keyB [15, 10, r2, r3, r4, r5]) + FzF zq [15, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_10 :
    ∀ r2, r2 < 64 → allowed (code3 15 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 10, r2, r3, r4, r5]) - hH (keyL [15, 10, r2, r3, r4, r5]) +
      hV (keyT [15, 10, r2, r3, r4, r5]) - hV (keyB [15, 10, r2, r3, r4, r5]) + FzF zq [15, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_10 = true := by decide +kernel
  simp only [chkB15_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 11, r2, r3, r4, r5]) - hH (keyL [15, 11, r2, r3, r4, r5]) +
      hV (keyT [15, 11, r2, r3, r4, r5]) - hV (keyB [15, 11, r2, r3, r4, r5]) + FzF zq [15, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_11 :
    ∀ r2, r2 < 64 → allowed (code3 15 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 11, r2, r3, r4, r5]) - hH (keyL [15, 11, r2, r3, r4, r5]) +
      hV (keyT [15, 11, r2, r3, r4, r5]) - hV (keyB [15, 11, r2, r3, r4, r5]) + FzF zq [15, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_11 = true := by decide +kernel
  simp only [chkB15_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 12, r2, r3, r4, r5]) - hH (keyL [15, 12, r2, r3, r4, r5]) +
      hV (keyT [15, 12, r2, r3, r4, r5]) - hV (keyB [15, 12, r2, r3, r4, r5]) + FzF zq [15, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_12 :
    ∀ r2, r2 < 64 → allowed (code3 15 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 12, r2, r3, r4, r5]) - hH (keyL [15, 12, r2, r3, r4, r5]) +
      hV (keyT [15, 12, r2, r3, r4, r5]) - hV (keyB [15, 12, r2, r3, r4, r5]) + FzF zq [15, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_12 = true := by decide +kernel
  simp only [chkB15_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 13, r2, r3, r4, r5]) - hH (keyL [15, 13, r2, r3, r4, r5]) +
      hV (keyT [15, 13, r2, r3, r4, r5]) - hV (keyB [15, 13, r2, r3, r4, r5]) + FzF zq [15, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_13 :
    ∀ r2, r2 < 64 → allowed (code3 15 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 13, r2, r3, r4, r5]) - hH (keyL [15, 13, r2, r3, r4, r5]) +
      hV (keyT [15, 13, r2, r3, r4, r5]) - hV (keyB [15, 13, r2, r3, r4, r5]) + FzF zq [15, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_13 = true := by decide +kernel
  simp only [chkB15_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 14, r2, r3, r4, r5]) - hH (keyL [15, 14, r2, r3, r4, r5]) +
      hV (keyT [15, 14, r2, r3, r4, r5]) - hV (keyB [15, 14, r2, r3, r4, r5]) + FzF zq [15, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_14 :
    ∀ r2, r2 < 64 → allowed (code3 15 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 14, r2, r3, r4, r5]) - hH (keyL [15, 14, r2, r3, r4, r5]) +
      hV (keyT [15, 14, r2, r3, r4, r5]) - hV (keyB [15, 14, r2, r3, r4, r5]) + FzF zq [15, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_14 = true := by decide +kernel
  simp only [chkB15_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 15, r2, r3, r4, r5]) - hH (keyL [15, 15, r2, r3, r4, r5]) +
      hV (keyT [15, 15, r2, r3, r4, r5]) - hV (keyB [15, 15, r2, r3, r4, r5]) + FzF zq [15, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_15 :
    ∀ r2, r2 < 64 → allowed (code3 15 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 15, r2, r3, r4, r5]) - hH (keyL [15, 15, r2, r3, r4, r5]) +
      hV (keyT [15, 15, r2, r3, r4, r5]) - hV (keyB [15, 15, r2, r3, r4, r5]) + FzF zq [15, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_15 = true := by decide +kernel
  simp only [chkB15_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 16, r2, r3, r4, r5]) - hH (keyL [15, 16, r2, r3, r4, r5]) +
      hV (keyT [15, 16, r2, r3, r4, r5]) - hV (keyB [15, 16, r2, r3, r4, r5]) + FzF zq [15, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_16 :
    ∀ r2, r2 < 64 → allowed (code3 15 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 16, r2, r3, r4, r5]) - hH (keyL [15, 16, r2, r3, r4, r5]) +
      hV (keyT [15, 16, r2, r3, r4, r5]) - hV (keyB [15, 16, r2, r3, r4, r5]) + FzF zq [15, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_16 = true := by decide +kernel
  simp only [chkB15_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 17, r2, r3, r4, r5]) - hH (keyL [15, 17, r2, r3, r4, r5]) +
      hV (keyT [15, 17, r2, r3, r4, r5]) - hV (keyB [15, 17, r2, r3, r4, r5]) + FzF zq [15, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_17 :
    ∀ r2, r2 < 64 → allowed (code3 15 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 17, r2, r3, r4, r5]) - hH (keyL [15, 17, r2, r3, r4, r5]) +
      hV (keyT [15, 17, r2, r3, r4, r5]) - hV (keyB [15, 17, r2, r3, r4, r5]) + FzF zq [15, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_17 = true := by decide +kernel
  simp only [chkB15_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 18, r2, r3, r4, r5]) - hH (keyL [15, 18, r2, r3, r4, r5]) +
      hV (keyT [15, 18, r2, r3, r4, r5]) - hV (keyB [15, 18, r2, r3, r4, r5]) + FzF zq [15, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_18 :
    ∀ r2, r2 < 64 → allowed (code3 15 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 18, r2, r3, r4, r5]) - hH (keyL [15, 18, r2, r3, r4, r5]) +
      hV (keyT [15, 18, r2, r3, r4, r5]) - hV (keyB [15, 18, r2, r3, r4, r5]) + FzF zq [15, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_18 = true := by decide +kernel
  simp only [chkB15_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 19, r2, r3, r4, r5]) - hH (keyL [15, 19, r2, r3, r4, r5]) +
      hV (keyT [15, 19, r2, r3, r4, r5]) - hV (keyB [15, 19, r2, r3, r4, r5]) + FzF zq [15, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_19 :
    ∀ r2, r2 < 64 → allowed (code3 15 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 19, r2, r3, r4, r5]) - hH (keyL [15, 19, r2, r3, r4, r5]) +
      hV (keyT [15, 19, r2, r3, r4, r5]) - hV (keyB [15, 19, r2, r3, r4, r5]) + FzF zq [15, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_19 = true := by decide +kernel
  simp only [chkB15_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 20, r2, r3, r4, r5]) - hH (keyL [15, 20, r2, r3, r4, r5]) +
      hV (keyT [15, 20, r2, r3, r4, r5]) - hV (keyB [15, 20, r2, r3, r4, r5]) + FzF zq [15, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_20 :
    ∀ r2, r2 < 64 → allowed (code3 15 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 20, r2, r3, r4, r5]) - hH (keyL [15, 20, r2, r3, r4, r5]) +
      hV (keyT [15, 20, r2, r3, r4, r5]) - hV (keyB [15, 20, r2, r3, r4, r5]) + FzF zq [15, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_20 = true := by decide +kernel
  simp only [chkB15_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 21, r2, r3, r4, r5]) - hH (keyL [15, 21, r2, r3, r4, r5]) +
      hV (keyT [15, 21, r2, r3, r4, r5]) - hV (keyB [15, 21, r2, r3, r4, r5]) + FzF zq [15, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_21 :
    ∀ r2, r2 < 64 → allowed (code3 15 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 21, r2, r3, r4, r5]) - hH (keyL [15, 21, r2, r3, r4, r5]) +
      hV (keyT [15, 21, r2, r3, r4, r5]) - hV (keyB [15, 21, r2, r3, r4, r5]) + FzF zq [15, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_21 = true := by decide +kernel
  simp only [chkB15_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 22, r2, r3, r4, r5]) - hH (keyL [15, 22, r2, r3, r4, r5]) +
      hV (keyT [15, 22, r2, r3, r4, r5]) - hV (keyB [15, 22, r2, r3, r4, r5]) + FzF zq [15, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_22 :
    ∀ r2, r2 < 64 → allowed (code3 15 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 22, r2, r3, r4, r5]) - hH (keyL [15, 22, r2, r3, r4, r5]) +
      hV (keyT [15, 22, r2, r3, r4, r5]) - hV (keyB [15, 22, r2, r3, r4, r5]) + FzF zq [15, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_22 = true := by decide +kernel
  simp only [chkB15_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 23, r2, r3, r4, r5]) - hH (keyL [15, 23, r2, r3, r4, r5]) +
      hV (keyT [15, 23, r2, r3, r4, r5]) - hV (keyB [15, 23, r2, r3, r4, r5]) + FzF zq [15, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_23 :
    ∀ r2, r2 < 64 → allowed (code3 15 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 23, r2, r3, r4, r5]) - hH (keyL [15, 23, r2, r3, r4, r5]) +
      hV (keyT [15, 23, r2, r3, r4, r5]) - hV (keyB [15, 23, r2, r3, r4, r5]) + FzF zq [15, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_23 = true := by decide +kernel
  simp only [chkB15_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 24, r2, r3, r4, r5]) - hH (keyL [15, 24, r2, r3, r4, r5]) +
      hV (keyT [15, 24, r2, r3, r4, r5]) - hV (keyB [15, 24, r2, r3, r4, r5]) + FzF zq [15, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_24 :
    ∀ r2, r2 < 64 → allowed (code3 15 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 24, r2, r3, r4, r5]) - hH (keyL [15, 24, r2, r3, r4, r5]) +
      hV (keyT [15, 24, r2, r3, r4, r5]) - hV (keyB [15, 24, r2, r3, r4, r5]) + FzF zq [15, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_24 = true := by decide +kernel
  simp only [chkB15_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 25, r2, r3, r4, r5]) - hH (keyL [15, 25, r2, r3, r4, r5]) +
      hV (keyT [15, 25, r2, r3, r4, r5]) - hV (keyB [15, 25, r2, r3, r4, r5]) + FzF zq [15, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_25 :
    ∀ r2, r2 < 64 → allowed (code3 15 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 25, r2, r3, r4, r5]) - hH (keyL [15, 25, r2, r3, r4, r5]) +
      hV (keyT [15, 25, r2, r3, r4, r5]) - hV (keyB [15, 25, r2, r3, r4, r5]) + FzF zq [15, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_25 = true := by decide +kernel
  simp only [chkB15_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 26, r2, r3, r4, r5]) - hH (keyL [15, 26, r2, r3, r4, r5]) +
      hV (keyT [15, 26, r2, r3, r4, r5]) - hV (keyB [15, 26, r2, r3, r4, r5]) + FzF zq [15, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_26 :
    ∀ r2, r2 < 64 → allowed (code3 15 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 26, r2, r3, r4, r5]) - hH (keyL [15, 26, r2, r3, r4, r5]) +
      hV (keyT [15, 26, r2, r3, r4, r5]) - hV (keyB [15, 26, r2, r3, r4, r5]) + FzF zq [15, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_26 = true := by decide +kernel
  simp only [chkB15_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 27, r2, r3, r4, r5]) - hH (keyL [15, 27, r2, r3, r4, r5]) +
      hV (keyT [15, 27, r2, r3, r4, r5]) - hV (keyB [15, 27, r2, r3, r4, r5]) + FzF zq [15, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_27 :
    ∀ r2, r2 < 64 → allowed (code3 15 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 27, r2, r3, r4, r5]) - hH (keyL [15, 27, r2, r3, r4, r5]) +
      hV (keyT [15, 27, r2, r3, r4, r5]) - hV (keyB [15, 27, r2, r3, r4, r5]) + FzF zq [15, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_27 = true := by decide +kernel
  simp only [chkB15_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 28, r2, r3, r4, r5]) - hH (keyL [15, 28, r2, r3, r4, r5]) +
      hV (keyT [15, 28, r2, r3, r4, r5]) - hV (keyB [15, 28, r2, r3, r4, r5]) + FzF zq [15, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_28 :
    ∀ r2, r2 < 64 → allowed (code3 15 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 28, r2, r3, r4, r5]) - hH (keyL [15, 28, r2, r3, r4, r5]) +
      hV (keyT [15, 28, r2, r3, r4, r5]) - hV (keyB [15, 28, r2, r3, r4, r5]) + FzF zq [15, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_28 = true := by decide +kernel
  simp only [chkB15_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 29, r2, r3, r4, r5]) - hH (keyL [15, 29, r2, r3, r4, r5]) +
      hV (keyT [15, 29, r2, r3, r4, r5]) - hV (keyB [15, 29, r2, r3, r4, r5]) + FzF zq [15, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_29 :
    ∀ r2, r2 < 64 → allowed (code3 15 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 29, r2, r3, r4, r5]) - hH (keyL [15, 29, r2, r3, r4, r5]) +
      hV (keyT [15, 29, r2, r3, r4, r5]) - hV (keyB [15, 29, r2, r3, r4, r5]) + FzF zq [15, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_29 = true := by decide +kernel
  simp only [chkB15_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 30, r2, r3, r4, r5]) - hH (keyL [15, 30, r2, r3, r4, r5]) +
      hV (keyT [15, 30, r2, r3, r4, r5]) - hV (keyB [15, 30, r2, r3, r4, r5]) + FzF zq [15, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_30 :
    ∀ r2, r2 < 64 → allowed (code3 15 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 30, r2, r3, r4, r5]) - hH (keyL [15, 30, r2, r3, r4, r5]) +
      hV (keyT [15, 30, r2, r3, r4, r5]) - hV (keyB [15, 30, r2, r3, r4, r5]) + FzF zq [15, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_30 = true := by decide +kernel
  simp only [chkB15_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 31, r2, r3, r4, r5]) - hH (keyL [15, 31, r2, r3, r4, r5]) +
      hV (keyT [15, 31, r2, r3, r4, r5]) - hV (keyB [15, 31, r2, r3, r4, r5]) + FzF zq [15, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_31 :
    ∀ r2, r2 < 64 → allowed (code3 15 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 31, r2, r3, r4, r5]) - hH (keyL [15, 31, r2, r3, r4, r5]) +
      hV (keyT [15, 31, r2, r3, r4, r5]) - hV (keyB [15, 31, r2, r3, r4, r5]) + FzF zq [15, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_31 = true := by decide +kernel
  simp only [chkB15_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 32, r2, r3, r4, r5]) - hH (keyL [15, 32, r2, r3, r4, r5]) +
      hV (keyT [15, 32, r2, r3, r4, r5]) - hV (keyB [15, 32, r2, r3, r4, r5]) + FzF zq [15, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_32 :
    ∀ r2, r2 < 64 → allowed (code3 15 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 32, r2, r3, r4, r5]) - hH (keyL [15, 32, r2, r3, r4, r5]) +
      hV (keyT [15, 32, r2, r3, r4, r5]) - hV (keyB [15, 32, r2, r3, r4, r5]) + FzF zq [15, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_32 = true := by decide +kernel
  simp only [chkB15_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 33, r2, r3, r4, r5]) - hH (keyL [15, 33, r2, r3, r4, r5]) +
      hV (keyT [15, 33, r2, r3, r4, r5]) - hV (keyB [15, 33, r2, r3, r4, r5]) + FzF zq [15, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_33 :
    ∀ r2, r2 < 64 → allowed (code3 15 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 33, r2, r3, r4, r5]) - hH (keyL [15, 33, r2, r3, r4, r5]) +
      hV (keyT [15, 33, r2, r3, r4, r5]) - hV (keyB [15, 33, r2, r3, r4, r5]) + FzF zq [15, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_33 = true := by decide +kernel
  simp only [chkB15_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 34, r2, r3, r4, r5]) - hH (keyL [15, 34, r2, r3, r4, r5]) +
      hV (keyT [15, 34, r2, r3, r4, r5]) - hV (keyB [15, 34, r2, r3, r4, r5]) + FzF zq [15, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_34 :
    ∀ r2, r2 < 64 → allowed (code3 15 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 34, r2, r3, r4, r5]) - hH (keyL [15, 34, r2, r3, r4, r5]) +
      hV (keyT [15, 34, r2, r3, r4, r5]) - hV (keyB [15, 34, r2, r3, r4, r5]) + FzF zq [15, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_34 = true := by decide +kernel
  simp only [chkB15_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 35, r2, r3, r4, r5]) - hH (keyL [15, 35, r2, r3, r4, r5]) +
      hV (keyT [15, 35, r2, r3, r4, r5]) - hV (keyB [15, 35, r2, r3, r4, r5]) + FzF zq [15, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_35 :
    ∀ r2, r2 < 64 → allowed (code3 15 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 35, r2, r3, r4, r5]) - hH (keyL [15, 35, r2, r3, r4, r5]) +
      hV (keyT [15, 35, r2, r3, r4, r5]) - hV (keyB [15, 35, r2, r3, r4, r5]) + FzF zq [15, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_35 = true := by decide +kernel
  simp only [chkB15_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 36, r2, r3, r4, r5]) - hH (keyL [15, 36, r2, r3, r4, r5]) +
      hV (keyT [15, 36, r2, r3, r4, r5]) - hV (keyB [15, 36, r2, r3, r4, r5]) + FzF zq [15, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_36 :
    ∀ r2, r2 < 64 → allowed (code3 15 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 36, r2, r3, r4, r5]) - hH (keyL [15, 36, r2, r3, r4, r5]) +
      hV (keyT [15, 36, r2, r3, r4, r5]) - hV (keyB [15, 36, r2, r3, r4, r5]) + FzF zq [15, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_36 = true := by decide +kernel
  simp only [chkB15_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 37, r2, r3, r4, r5]) - hH (keyL [15, 37, r2, r3, r4, r5]) +
      hV (keyT [15, 37, r2, r3, r4, r5]) - hV (keyB [15, 37, r2, r3, r4, r5]) + FzF zq [15, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_37 :
    ∀ r2, r2 < 64 → allowed (code3 15 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 37, r2, r3, r4, r5]) - hH (keyL [15, 37, r2, r3, r4, r5]) +
      hV (keyT [15, 37, r2, r3, r4, r5]) - hV (keyB [15, 37, r2, r3, r4, r5]) + FzF zq [15, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_37 = true := by decide +kernel
  simp only [chkB15_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 38, r2, r3, r4, r5]) - hH (keyL [15, 38, r2, r3, r4, r5]) +
      hV (keyT [15, 38, r2, r3, r4, r5]) - hV (keyB [15, 38, r2, r3, r4, r5]) + FzF zq [15, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_38 :
    ∀ r2, r2 < 64 → allowed (code3 15 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 38, r2, r3, r4, r5]) - hH (keyL [15, 38, r2, r3, r4, r5]) +
      hV (keyT [15, 38, r2, r3, r4, r5]) - hV (keyB [15, 38, r2, r3, r4, r5]) + FzF zq [15, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_38 = true := by decide +kernel
  simp only [chkB15_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 39, r2, r3, r4, r5]) - hH (keyL [15, 39, r2, r3, r4, r5]) +
      hV (keyT [15, 39, r2, r3, r4, r5]) - hV (keyB [15, 39, r2, r3, r4, r5]) + FzF zq [15, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_39 :
    ∀ r2, r2 < 64 → allowed (code3 15 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 39, r2, r3, r4, r5]) - hH (keyL [15, 39, r2, r3, r4, r5]) +
      hV (keyT [15, 39, r2, r3, r4, r5]) - hV (keyB [15, 39, r2, r3, r4, r5]) + FzF zq [15, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_39 = true := by decide +kernel
  simp only [chkB15_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 40, r2, r3, r4, r5]) - hH (keyL [15, 40, r2, r3, r4, r5]) +
      hV (keyT [15, 40, r2, r3, r4, r5]) - hV (keyB [15, 40, r2, r3, r4, r5]) + FzF zq [15, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_40 :
    ∀ r2, r2 < 64 → allowed (code3 15 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 40, r2, r3, r4, r5]) - hH (keyL [15, 40, r2, r3, r4, r5]) +
      hV (keyT [15, 40, r2, r3, r4, r5]) - hV (keyB [15, 40, r2, r3, r4, r5]) + FzF zq [15, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_40 = true := by decide +kernel
  simp only [chkB15_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 41, r2, r3, r4, r5]) - hH (keyL [15, 41, r2, r3, r4, r5]) +
      hV (keyT [15, 41, r2, r3, r4, r5]) - hV (keyB [15, 41, r2, r3, r4, r5]) + FzF zq [15, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_41 :
    ∀ r2, r2 < 64 → allowed (code3 15 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 41, r2, r3, r4, r5]) - hH (keyL [15, 41, r2, r3, r4, r5]) +
      hV (keyT [15, 41, r2, r3, r4, r5]) - hV (keyB [15, 41, r2, r3, r4, r5]) + FzF zq [15, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_41 = true := by decide +kernel
  simp only [chkB15_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 42, r2, r3, r4, r5]) - hH (keyL [15, 42, r2, r3, r4, r5]) +
      hV (keyT [15, 42, r2, r3, r4, r5]) - hV (keyB [15, 42, r2, r3, r4, r5]) + FzF zq [15, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_42 :
    ∀ r2, r2 < 64 → allowed (code3 15 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 42, r2, r3, r4, r5]) - hH (keyL [15, 42, r2, r3, r4, r5]) +
      hV (keyT [15, 42, r2, r3, r4, r5]) - hV (keyB [15, 42, r2, r3, r4, r5]) + FzF zq [15, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_42 = true := by decide +kernel
  simp only [chkB15_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 43, r2, r3, r4, r5]) - hH (keyL [15, 43, r2, r3, r4, r5]) +
      hV (keyT [15, 43, r2, r3, r4, r5]) - hV (keyB [15, 43, r2, r3, r4, r5]) + FzF zq [15, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_43 :
    ∀ r2, r2 < 64 → allowed (code3 15 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 43, r2, r3, r4, r5]) - hH (keyL [15, 43, r2, r3, r4, r5]) +
      hV (keyT [15, 43, r2, r3, r4, r5]) - hV (keyB [15, 43, r2, r3, r4, r5]) + FzF zq [15, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_43 = true := by decide +kernel
  simp only [chkB15_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 44, r2, r3, r4, r5]) - hH (keyL [15, 44, r2, r3, r4, r5]) +
      hV (keyT [15, 44, r2, r3, r4, r5]) - hV (keyB [15, 44, r2, r3, r4, r5]) + FzF zq [15, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_44 :
    ∀ r2, r2 < 64 → allowed (code3 15 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 44, r2, r3, r4, r5]) - hH (keyL [15, 44, r2, r3, r4, r5]) +
      hV (keyT [15, 44, r2, r3, r4, r5]) - hV (keyB [15, 44, r2, r3, r4, r5]) + FzF zq [15, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_44 = true := by decide +kernel
  simp only [chkB15_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 45, r2, r3, r4, r5]) - hH (keyL [15, 45, r2, r3, r4, r5]) +
      hV (keyT [15, 45, r2, r3, r4, r5]) - hV (keyB [15, 45, r2, r3, r4, r5]) + FzF zq [15, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_45 :
    ∀ r2, r2 < 64 → allowed (code3 15 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 45, r2, r3, r4, r5]) - hH (keyL [15, 45, r2, r3, r4, r5]) +
      hV (keyT [15, 45, r2, r3, r4, r5]) - hV (keyB [15, 45, r2, r3, r4, r5]) + FzF zq [15, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_45 = true := by decide +kernel
  simp only [chkB15_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 46, r2, r3, r4, r5]) - hH (keyL [15, 46, r2, r3, r4, r5]) +
      hV (keyT [15, 46, r2, r3, r4, r5]) - hV (keyB [15, 46, r2, r3, r4, r5]) + FzF zq [15, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_46 :
    ∀ r2, r2 < 64 → allowed (code3 15 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 46, r2, r3, r4, r5]) - hH (keyL [15, 46, r2, r3, r4, r5]) +
      hV (keyT [15, 46, r2, r3, r4, r5]) - hV (keyB [15, 46, r2, r3, r4, r5]) + FzF zq [15, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_46 = true := by decide +kernel
  simp only [chkB15_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 47, r2, r3, r4, r5]) - hH (keyL [15, 47, r2, r3, r4, r5]) +
      hV (keyT [15, 47, r2, r3, r4, r5]) - hV (keyB [15, 47, r2, r3, r4, r5]) + FzF zq [15, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_47 :
    ∀ r2, r2 < 64 → allowed (code3 15 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 47, r2, r3, r4, r5]) - hH (keyL [15, 47, r2, r3, r4, r5]) +
      hV (keyT [15, 47, r2, r3, r4, r5]) - hV (keyB [15, 47, r2, r3, r4, r5]) + FzF zq [15, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_47 = true := by decide +kernel
  simp only [chkB15_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 48, r2, r3, r4, r5]) - hH (keyL [15, 48, r2, r3, r4, r5]) +
      hV (keyT [15, 48, r2, r3, r4, r5]) - hV (keyB [15, 48, r2, r3, r4, r5]) + FzF zq [15, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_48 :
    ∀ r2, r2 < 64 → allowed (code3 15 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 48, r2, r3, r4, r5]) - hH (keyL [15, 48, r2, r3, r4, r5]) +
      hV (keyT [15, 48, r2, r3, r4, r5]) - hV (keyB [15, 48, r2, r3, r4, r5]) + FzF zq [15, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_48 = true := by decide +kernel
  simp only [chkB15_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 49, r2, r3, r4, r5]) - hH (keyL [15, 49, r2, r3, r4, r5]) +
      hV (keyT [15, 49, r2, r3, r4, r5]) - hV (keyB [15, 49, r2, r3, r4, r5]) + FzF zq [15, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_49 :
    ∀ r2, r2 < 64 → allowed (code3 15 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 49, r2, r3, r4, r5]) - hH (keyL [15, 49, r2, r3, r4, r5]) +
      hV (keyT [15, 49, r2, r3, r4, r5]) - hV (keyB [15, 49, r2, r3, r4, r5]) + FzF zq [15, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_49 = true := by decide +kernel
  simp only [chkB15_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 50, r2, r3, r4, r5]) - hH (keyL [15, 50, r2, r3, r4, r5]) +
      hV (keyT [15, 50, r2, r3, r4, r5]) - hV (keyB [15, 50, r2, r3, r4, r5]) + FzF zq [15, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_50 :
    ∀ r2, r2 < 64 → allowed (code3 15 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 50, r2, r3, r4, r5]) - hH (keyL [15, 50, r2, r3, r4, r5]) +
      hV (keyT [15, 50, r2, r3, r4, r5]) - hV (keyB [15, 50, r2, r3, r4, r5]) + FzF zq [15, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_50 = true := by decide +kernel
  simp only [chkB15_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 51, r2, r3, r4, r5]) - hH (keyL [15, 51, r2, r3, r4, r5]) +
      hV (keyT [15, 51, r2, r3, r4, r5]) - hV (keyB [15, 51, r2, r3, r4, r5]) + FzF zq [15, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_51 :
    ∀ r2, r2 < 64 → allowed (code3 15 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 51, r2, r3, r4, r5]) - hH (keyL [15, 51, r2, r3, r4, r5]) +
      hV (keyT [15, 51, r2, r3, r4, r5]) - hV (keyB [15, 51, r2, r3, r4, r5]) + FzF zq [15, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_51 = true := by decide +kernel
  simp only [chkB15_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 52, r2, r3, r4, r5]) - hH (keyL [15, 52, r2, r3, r4, r5]) +
      hV (keyT [15, 52, r2, r3, r4, r5]) - hV (keyB [15, 52, r2, r3, r4, r5]) + FzF zq [15, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_52 :
    ∀ r2, r2 < 64 → allowed (code3 15 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 52, r2, r3, r4, r5]) - hH (keyL [15, 52, r2, r3, r4, r5]) +
      hV (keyT [15, 52, r2, r3, r4, r5]) - hV (keyB [15, 52, r2, r3, r4, r5]) + FzF zq [15, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_52 = true := by decide +kernel
  simp only [chkB15_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 53, r2, r3, r4, r5]) - hH (keyL [15, 53, r2, r3, r4, r5]) +
      hV (keyT [15, 53, r2, r3, r4, r5]) - hV (keyB [15, 53, r2, r3, r4, r5]) + FzF zq [15, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_53 :
    ∀ r2, r2 < 64 → allowed (code3 15 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 53, r2, r3, r4, r5]) - hH (keyL [15, 53, r2, r3, r4, r5]) +
      hV (keyT [15, 53, r2, r3, r4, r5]) - hV (keyB [15, 53, r2, r3, r4, r5]) + FzF zq [15, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_53 = true := by decide +kernel
  simp only [chkB15_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 54, r2, r3, r4, r5]) - hH (keyL [15, 54, r2, r3, r4, r5]) +
      hV (keyT [15, 54, r2, r3, r4, r5]) - hV (keyB [15, 54, r2, r3, r4, r5]) + FzF zq [15, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_54 :
    ∀ r2, r2 < 64 → allowed (code3 15 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 54, r2, r3, r4, r5]) - hH (keyL [15, 54, r2, r3, r4, r5]) +
      hV (keyT [15, 54, r2, r3, r4, r5]) - hV (keyB [15, 54, r2, r3, r4, r5]) + FzF zq [15, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_54 = true := by decide +kernel
  simp only [chkB15_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 55, r2, r3, r4, r5]) - hH (keyL [15, 55, r2, r3, r4, r5]) +
      hV (keyT [15, 55, r2, r3, r4, r5]) - hV (keyB [15, 55, r2, r3, r4, r5]) + FzF zq [15, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_55 :
    ∀ r2, r2 < 64 → allowed (code3 15 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 55, r2, r3, r4, r5]) - hH (keyL [15, 55, r2, r3, r4, r5]) +
      hV (keyT [15, 55, r2, r3, r4, r5]) - hV (keyB [15, 55, r2, r3, r4, r5]) + FzF zq [15, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_55 = true := by decide +kernel
  simp only [chkB15_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 56, r2, r3, r4, r5]) - hH (keyL [15, 56, r2, r3, r4, r5]) +
      hV (keyT [15, 56, r2, r3, r4, r5]) - hV (keyB [15, 56, r2, r3, r4, r5]) + FzF zq [15, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_56 :
    ∀ r2, r2 < 64 → allowed (code3 15 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 56, r2, r3, r4, r5]) - hH (keyL [15, 56, r2, r3, r4, r5]) +
      hV (keyT [15, 56, r2, r3, r4, r5]) - hV (keyB [15, 56, r2, r3, r4, r5]) + FzF zq [15, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_56 = true := by decide +kernel
  simp only [chkB15_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 57, r2, r3, r4, r5]) - hH (keyL [15, 57, r2, r3, r4, r5]) +
      hV (keyT [15, 57, r2, r3, r4, r5]) - hV (keyB [15, 57, r2, r3, r4, r5]) + FzF zq [15, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_57 :
    ∀ r2, r2 < 64 → allowed (code3 15 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 57, r2, r3, r4, r5]) - hH (keyL [15, 57, r2, r3, r4, r5]) +
      hV (keyT [15, 57, r2, r3, r4, r5]) - hV (keyB [15, 57, r2, r3, r4, r5]) + FzF zq [15, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_57 = true := by decide +kernel
  simp only [chkB15_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 58, r2, r3, r4, r5]) - hH (keyL [15, 58, r2, r3, r4, r5]) +
      hV (keyT [15, 58, r2, r3, r4, r5]) - hV (keyB [15, 58, r2, r3, r4, r5]) + FzF zq [15, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_58 :
    ∀ r2, r2 < 64 → allowed (code3 15 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 58, r2, r3, r4, r5]) - hH (keyL [15, 58, r2, r3, r4, r5]) +
      hV (keyT [15, 58, r2, r3, r4, r5]) - hV (keyB [15, 58, r2, r3, r4, r5]) + FzF zq [15, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_58 = true := by decide +kernel
  simp only [chkB15_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 59, r2, r3, r4, r5]) - hH (keyL [15, 59, r2, r3, r4, r5]) +
      hV (keyT [15, 59, r2, r3, r4, r5]) - hV (keyB [15, 59, r2, r3, r4, r5]) + FzF zq [15, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_59 :
    ∀ r2, r2 < 64 → allowed (code3 15 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 59, r2, r3, r4, r5]) - hH (keyL [15, 59, r2, r3, r4, r5]) +
      hV (keyT [15, 59, r2, r3, r4, r5]) - hV (keyB [15, 59, r2, r3, r4, r5]) + FzF zq [15, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_59 = true := by decide +kernel
  simp only [chkB15_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 60, r2, r3, r4, r5]) - hH (keyL [15, 60, r2, r3, r4, r5]) +
      hV (keyT [15, 60, r2, r3, r4, r5]) - hV (keyB [15, 60, r2, r3, r4, r5]) + FzF zq [15, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_60 :
    ∀ r2, r2 < 64 → allowed (code3 15 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 60, r2, r3, r4, r5]) - hH (keyL [15, 60, r2, r3, r4, r5]) +
      hV (keyT [15, 60, r2, r3, r4, r5]) - hV (keyB [15, 60, r2, r3, r4, r5]) + FzF zq [15, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_60 = true := by decide +kernel
  simp only [chkB15_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 61, r2, r3, r4, r5]) - hH (keyL [15, 61, r2, r3, r4, r5]) +
      hV (keyT [15, 61, r2, r3, r4, r5]) - hV (keyB [15, 61, r2, r3, r4, r5]) + FzF zq [15, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_61 :
    ∀ r2, r2 < 64 → allowed (code3 15 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 61, r2, r3, r4, r5]) - hH (keyL [15, 61, r2, r3, r4, r5]) +
      hV (keyT [15, 61, r2, r3, r4, r5]) - hV (keyB [15, 61, r2, r3, r4, r5]) + FzF zq [15, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_61 = true := by decide +kernel
  simp only [chkB15_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 62, r2, r3, r4, r5]) - hH (keyL [15, 62, r2, r3, r4, r5]) +
      hV (keyT [15, 62, r2, r3, r4, r5]) - hV (keyB [15, 62, r2, r3, r4, r5]) + FzF zq [15, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_62 :
    ∀ r2, r2 < 64 → allowed (code3 15 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 62, r2, r3, r4, r5]) - hH (keyL [15, 62, r2, r3, r4, r5]) +
      hV (keyT [15, 62, r2, r3, r4, r5]) - hV (keyB [15, 62, r2, r3, r4, r5]) + FzF zq [15, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_62 = true := by decide +kernel
  simp only [chkB15_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB15_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 15 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [15, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 63, r2, r3, r4, r5]) - hH (keyL [15, 63, r2, r3, r4, r5]) +
      hV (keyT [15, 63, r2, r3, r4, r5]) - hV (keyB [15, 63, r2, r3, r4, r5]) + FzF zq [15, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk15_63 :
    ∀ r2, r2 < 64 → allowed (code3 15 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, 63, r2, r3, r4, r5]) - hH (keyL [15, 63, r2, r3, r4, r5]) +
      hV (keyT [15, 63, r2, r3, r4, r5]) - hV (keyB [15, 63, r2, r3, r4, r5]) + FzF zq [15, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB15_63 = true := by decide +kernel
  simp only [chkB15_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 15 satisfies the certificate inequality. -/
theorem chk15 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 15 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [15, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [15, r1, r2, r3, r4, r5]) - hH (keyL [15, r1, r2, r3, r4, r5]) +
      hV (keyT [15, r1, r2, r3, r4, r5]) - hV (keyB [15, r1, r2, r3, r4, r5]) + FzF zq [15, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk15_0
  · exact chk15_1
  · exact chk15_2
  · exact chk15_3
  · exact chk15_4
  · exact chk15_5
  · exact chk15_6
  · exact chk15_7
  · exact chk15_8
  · exact chk15_9
  · exact chk15_10
  · exact chk15_11
  · exact chk15_12
  · exact chk15_13
  · exact chk15_14
  · exact chk15_15
  · exact chk15_16
  · exact chk15_17
  · exact chk15_18
  · exact chk15_19
  · exact chk15_20
  · exact chk15_21
  · exact chk15_22
  · exact chk15_23
  · exact chk15_24
  · exact chk15_25
  · exact chk15_26
  · exact chk15_27
  · exact chk15_28
  · exact chk15_29
  · exact chk15_30
  · exact chk15_31
  · exact chk15_32
  · exact chk15_33
  · exact chk15_34
  · exact chk15_35
  · exact chk15_36
  · exact chk15_37
  · exact chk15_38
  · exact chk15_39
  · exact chk15_40
  · exact chk15_41
  · exact chk15_42
  · exact chk15_43
  · exact chk15_44
  · exact chk15_45
  · exact chk15_46
  · exact chk15_47
  · exact chk15_48
  · exact chk15_49
  · exact chk15_50
  · exact chk15_51
  · exact chk15_52
  · exact chk15_53
  · exact chk15_54
  · exact chk15_55
  · exact chk15_56
  · exact chk15_57
  · exact chk15_58
  · exact chk15_59
  · exact chk15_60
  · exact chk15_61
  · exact chk15_62
  · exact chk15_63

end ThinCoupled.Proto6
