import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB6_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 0, r2, r3, r4, r5]) - hH (keyL [6, 0, r2, r3, r4, r5]) +
      hV (keyT [6, 0, r2, r3, r4, r5]) - hV (keyB [6, 0, r2, r3, r4, r5]) + FzF zq [6, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_0 :
    ∀ r2, r2 < 64 → allowed (code3 6 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 0, r2, r3, r4, r5]) - hH (keyL [6, 0, r2, r3, r4, r5]) +
      hV (keyT [6, 0, r2, r3, r4, r5]) - hV (keyB [6, 0, r2, r3, r4, r5]) + FzF zq [6, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_0 = true := by decide +kernel
  simp only [chkB6_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 1, r2, r3, r4, r5]) - hH (keyL [6, 1, r2, r3, r4, r5]) +
      hV (keyT [6, 1, r2, r3, r4, r5]) - hV (keyB [6, 1, r2, r3, r4, r5]) + FzF zq [6, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_1 :
    ∀ r2, r2 < 64 → allowed (code3 6 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 1, r2, r3, r4, r5]) - hH (keyL [6, 1, r2, r3, r4, r5]) +
      hV (keyT [6, 1, r2, r3, r4, r5]) - hV (keyB [6, 1, r2, r3, r4, r5]) + FzF zq [6, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_1 = true := by decide +kernel
  simp only [chkB6_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 2, r2, r3, r4, r5]) - hH (keyL [6, 2, r2, r3, r4, r5]) +
      hV (keyT [6, 2, r2, r3, r4, r5]) - hV (keyB [6, 2, r2, r3, r4, r5]) + FzF zq [6, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_2 :
    ∀ r2, r2 < 64 → allowed (code3 6 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 2, r2, r3, r4, r5]) - hH (keyL [6, 2, r2, r3, r4, r5]) +
      hV (keyT [6, 2, r2, r3, r4, r5]) - hV (keyB [6, 2, r2, r3, r4, r5]) + FzF zq [6, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_2 = true := by decide +kernel
  simp only [chkB6_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 3, r2, r3, r4, r5]) - hH (keyL [6, 3, r2, r3, r4, r5]) +
      hV (keyT [6, 3, r2, r3, r4, r5]) - hV (keyB [6, 3, r2, r3, r4, r5]) + FzF zq [6, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_3 :
    ∀ r2, r2 < 64 → allowed (code3 6 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 3, r2, r3, r4, r5]) - hH (keyL [6, 3, r2, r3, r4, r5]) +
      hV (keyT [6, 3, r2, r3, r4, r5]) - hV (keyB [6, 3, r2, r3, r4, r5]) + FzF zq [6, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_3 = true := by decide +kernel
  simp only [chkB6_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 4, r2, r3, r4, r5]) - hH (keyL [6, 4, r2, r3, r4, r5]) +
      hV (keyT [6, 4, r2, r3, r4, r5]) - hV (keyB [6, 4, r2, r3, r4, r5]) + FzF zq [6, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_4 :
    ∀ r2, r2 < 64 → allowed (code3 6 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 4, r2, r3, r4, r5]) - hH (keyL [6, 4, r2, r3, r4, r5]) +
      hV (keyT [6, 4, r2, r3, r4, r5]) - hV (keyB [6, 4, r2, r3, r4, r5]) + FzF zq [6, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_4 = true := by decide +kernel
  simp only [chkB6_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 5, r2, r3, r4, r5]) - hH (keyL [6, 5, r2, r3, r4, r5]) +
      hV (keyT [6, 5, r2, r3, r4, r5]) - hV (keyB [6, 5, r2, r3, r4, r5]) + FzF zq [6, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_5 :
    ∀ r2, r2 < 64 → allowed (code3 6 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 5, r2, r3, r4, r5]) - hH (keyL [6, 5, r2, r3, r4, r5]) +
      hV (keyT [6, 5, r2, r3, r4, r5]) - hV (keyB [6, 5, r2, r3, r4, r5]) + FzF zq [6, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_5 = true := by decide +kernel
  simp only [chkB6_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 6, r2, r3, r4, r5]) - hH (keyL [6, 6, r2, r3, r4, r5]) +
      hV (keyT [6, 6, r2, r3, r4, r5]) - hV (keyB [6, 6, r2, r3, r4, r5]) + FzF zq [6, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_6 :
    ∀ r2, r2 < 64 → allowed (code3 6 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 6, r2, r3, r4, r5]) - hH (keyL [6, 6, r2, r3, r4, r5]) +
      hV (keyT [6, 6, r2, r3, r4, r5]) - hV (keyB [6, 6, r2, r3, r4, r5]) + FzF zq [6, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_6 = true := by decide +kernel
  simp only [chkB6_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 7, r2, r3, r4, r5]) - hH (keyL [6, 7, r2, r3, r4, r5]) +
      hV (keyT [6, 7, r2, r3, r4, r5]) - hV (keyB [6, 7, r2, r3, r4, r5]) + FzF zq [6, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_7 :
    ∀ r2, r2 < 64 → allowed (code3 6 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 7, r2, r3, r4, r5]) - hH (keyL [6, 7, r2, r3, r4, r5]) +
      hV (keyT [6, 7, r2, r3, r4, r5]) - hV (keyB [6, 7, r2, r3, r4, r5]) + FzF zq [6, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_7 = true := by decide +kernel
  simp only [chkB6_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 8, r2, r3, r4, r5]) - hH (keyL [6, 8, r2, r3, r4, r5]) +
      hV (keyT [6, 8, r2, r3, r4, r5]) - hV (keyB [6, 8, r2, r3, r4, r5]) + FzF zq [6, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_8 :
    ∀ r2, r2 < 64 → allowed (code3 6 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 8, r2, r3, r4, r5]) - hH (keyL [6, 8, r2, r3, r4, r5]) +
      hV (keyT [6, 8, r2, r3, r4, r5]) - hV (keyB [6, 8, r2, r3, r4, r5]) + FzF zq [6, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_8 = true := by decide +kernel
  simp only [chkB6_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 9, r2, r3, r4, r5]) - hH (keyL [6, 9, r2, r3, r4, r5]) +
      hV (keyT [6, 9, r2, r3, r4, r5]) - hV (keyB [6, 9, r2, r3, r4, r5]) + FzF zq [6, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_9 :
    ∀ r2, r2 < 64 → allowed (code3 6 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 9, r2, r3, r4, r5]) - hH (keyL [6, 9, r2, r3, r4, r5]) +
      hV (keyT [6, 9, r2, r3, r4, r5]) - hV (keyB [6, 9, r2, r3, r4, r5]) + FzF zq [6, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_9 = true := by decide +kernel
  simp only [chkB6_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 10, r2, r3, r4, r5]) - hH (keyL [6, 10, r2, r3, r4, r5]) +
      hV (keyT [6, 10, r2, r3, r4, r5]) - hV (keyB [6, 10, r2, r3, r4, r5]) + FzF zq [6, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_10 :
    ∀ r2, r2 < 64 → allowed (code3 6 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 10, r2, r3, r4, r5]) - hH (keyL [6, 10, r2, r3, r4, r5]) +
      hV (keyT [6, 10, r2, r3, r4, r5]) - hV (keyB [6, 10, r2, r3, r4, r5]) + FzF zq [6, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_10 = true := by decide +kernel
  simp only [chkB6_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 11, r2, r3, r4, r5]) - hH (keyL [6, 11, r2, r3, r4, r5]) +
      hV (keyT [6, 11, r2, r3, r4, r5]) - hV (keyB [6, 11, r2, r3, r4, r5]) + FzF zq [6, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_11 :
    ∀ r2, r2 < 64 → allowed (code3 6 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 11, r2, r3, r4, r5]) - hH (keyL [6, 11, r2, r3, r4, r5]) +
      hV (keyT [6, 11, r2, r3, r4, r5]) - hV (keyB [6, 11, r2, r3, r4, r5]) + FzF zq [6, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_11 = true := by decide +kernel
  simp only [chkB6_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 12, r2, r3, r4, r5]) - hH (keyL [6, 12, r2, r3, r4, r5]) +
      hV (keyT [6, 12, r2, r3, r4, r5]) - hV (keyB [6, 12, r2, r3, r4, r5]) + FzF zq [6, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_12 :
    ∀ r2, r2 < 64 → allowed (code3 6 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 12, r2, r3, r4, r5]) - hH (keyL [6, 12, r2, r3, r4, r5]) +
      hV (keyT [6, 12, r2, r3, r4, r5]) - hV (keyB [6, 12, r2, r3, r4, r5]) + FzF zq [6, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_12 = true := by decide +kernel
  simp only [chkB6_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 13, r2, r3, r4, r5]) - hH (keyL [6, 13, r2, r3, r4, r5]) +
      hV (keyT [6, 13, r2, r3, r4, r5]) - hV (keyB [6, 13, r2, r3, r4, r5]) + FzF zq [6, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_13 :
    ∀ r2, r2 < 64 → allowed (code3 6 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 13, r2, r3, r4, r5]) - hH (keyL [6, 13, r2, r3, r4, r5]) +
      hV (keyT [6, 13, r2, r3, r4, r5]) - hV (keyB [6, 13, r2, r3, r4, r5]) + FzF zq [6, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_13 = true := by decide +kernel
  simp only [chkB6_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 14, r2, r3, r4, r5]) - hH (keyL [6, 14, r2, r3, r4, r5]) +
      hV (keyT [6, 14, r2, r3, r4, r5]) - hV (keyB [6, 14, r2, r3, r4, r5]) + FzF zq [6, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_14 :
    ∀ r2, r2 < 64 → allowed (code3 6 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 14, r2, r3, r4, r5]) - hH (keyL [6, 14, r2, r3, r4, r5]) +
      hV (keyT [6, 14, r2, r3, r4, r5]) - hV (keyB [6, 14, r2, r3, r4, r5]) + FzF zq [6, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_14 = true := by decide +kernel
  simp only [chkB6_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 15, r2, r3, r4, r5]) - hH (keyL [6, 15, r2, r3, r4, r5]) +
      hV (keyT [6, 15, r2, r3, r4, r5]) - hV (keyB [6, 15, r2, r3, r4, r5]) + FzF zq [6, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_15 :
    ∀ r2, r2 < 64 → allowed (code3 6 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 15, r2, r3, r4, r5]) - hH (keyL [6, 15, r2, r3, r4, r5]) +
      hV (keyT [6, 15, r2, r3, r4, r5]) - hV (keyB [6, 15, r2, r3, r4, r5]) + FzF zq [6, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_15 = true := by decide +kernel
  simp only [chkB6_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 16, r2, r3, r4, r5]) - hH (keyL [6, 16, r2, r3, r4, r5]) +
      hV (keyT [6, 16, r2, r3, r4, r5]) - hV (keyB [6, 16, r2, r3, r4, r5]) + FzF zq [6, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_16 :
    ∀ r2, r2 < 64 → allowed (code3 6 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 16, r2, r3, r4, r5]) - hH (keyL [6, 16, r2, r3, r4, r5]) +
      hV (keyT [6, 16, r2, r3, r4, r5]) - hV (keyB [6, 16, r2, r3, r4, r5]) + FzF zq [6, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_16 = true := by decide +kernel
  simp only [chkB6_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 17, r2, r3, r4, r5]) - hH (keyL [6, 17, r2, r3, r4, r5]) +
      hV (keyT [6, 17, r2, r3, r4, r5]) - hV (keyB [6, 17, r2, r3, r4, r5]) + FzF zq [6, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_17 :
    ∀ r2, r2 < 64 → allowed (code3 6 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 17, r2, r3, r4, r5]) - hH (keyL [6, 17, r2, r3, r4, r5]) +
      hV (keyT [6, 17, r2, r3, r4, r5]) - hV (keyB [6, 17, r2, r3, r4, r5]) + FzF zq [6, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_17 = true := by decide +kernel
  simp only [chkB6_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 18, r2, r3, r4, r5]) - hH (keyL [6, 18, r2, r3, r4, r5]) +
      hV (keyT [6, 18, r2, r3, r4, r5]) - hV (keyB [6, 18, r2, r3, r4, r5]) + FzF zq [6, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_18 :
    ∀ r2, r2 < 64 → allowed (code3 6 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 18, r2, r3, r4, r5]) - hH (keyL [6, 18, r2, r3, r4, r5]) +
      hV (keyT [6, 18, r2, r3, r4, r5]) - hV (keyB [6, 18, r2, r3, r4, r5]) + FzF zq [6, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_18 = true := by decide +kernel
  simp only [chkB6_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 19, r2, r3, r4, r5]) - hH (keyL [6, 19, r2, r3, r4, r5]) +
      hV (keyT [6, 19, r2, r3, r4, r5]) - hV (keyB [6, 19, r2, r3, r4, r5]) + FzF zq [6, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_19 :
    ∀ r2, r2 < 64 → allowed (code3 6 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 19, r2, r3, r4, r5]) - hH (keyL [6, 19, r2, r3, r4, r5]) +
      hV (keyT [6, 19, r2, r3, r4, r5]) - hV (keyB [6, 19, r2, r3, r4, r5]) + FzF zq [6, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_19 = true := by decide +kernel
  simp only [chkB6_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 20, r2, r3, r4, r5]) - hH (keyL [6, 20, r2, r3, r4, r5]) +
      hV (keyT [6, 20, r2, r3, r4, r5]) - hV (keyB [6, 20, r2, r3, r4, r5]) + FzF zq [6, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_20 :
    ∀ r2, r2 < 64 → allowed (code3 6 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 20, r2, r3, r4, r5]) - hH (keyL [6, 20, r2, r3, r4, r5]) +
      hV (keyT [6, 20, r2, r3, r4, r5]) - hV (keyB [6, 20, r2, r3, r4, r5]) + FzF zq [6, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_20 = true := by decide +kernel
  simp only [chkB6_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 21, r2, r3, r4, r5]) - hH (keyL [6, 21, r2, r3, r4, r5]) +
      hV (keyT [6, 21, r2, r3, r4, r5]) - hV (keyB [6, 21, r2, r3, r4, r5]) + FzF zq [6, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_21 :
    ∀ r2, r2 < 64 → allowed (code3 6 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 21, r2, r3, r4, r5]) - hH (keyL [6, 21, r2, r3, r4, r5]) +
      hV (keyT [6, 21, r2, r3, r4, r5]) - hV (keyB [6, 21, r2, r3, r4, r5]) + FzF zq [6, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_21 = true := by decide +kernel
  simp only [chkB6_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 22, r2, r3, r4, r5]) - hH (keyL [6, 22, r2, r3, r4, r5]) +
      hV (keyT [6, 22, r2, r3, r4, r5]) - hV (keyB [6, 22, r2, r3, r4, r5]) + FzF zq [6, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_22 :
    ∀ r2, r2 < 64 → allowed (code3 6 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 22, r2, r3, r4, r5]) - hH (keyL [6, 22, r2, r3, r4, r5]) +
      hV (keyT [6, 22, r2, r3, r4, r5]) - hV (keyB [6, 22, r2, r3, r4, r5]) + FzF zq [6, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_22 = true := by decide +kernel
  simp only [chkB6_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 23, r2, r3, r4, r5]) - hH (keyL [6, 23, r2, r3, r4, r5]) +
      hV (keyT [6, 23, r2, r3, r4, r5]) - hV (keyB [6, 23, r2, r3, r4, r5]) + FzF zq [6, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_23 :
    ∀ r2, r2 < 64 → allowed (code3 6 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 23, r2, r3, r4, r5]) - hH (keyL [6, 23, r2, r3, r4, r5]) +
      hV (keyT [6, 23, r2, r3, r4, r5]) - hV (keyB [6, 23, r2, r3, r4, r5]) + FzF zq [6, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_23 = true := by decide +kernel
  simp only [chkB6_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 24, r2, r3, r4, r5]) - hH (keyL [6, 24, r2, r3, r4, r5]) +
      hV (keyT [6, 24, r2, r3, r4, r5]) - hV (keyB [6, 24, r2, r3, r4, r5]) + FzF zq [6, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_24 :
    ∀ r2, r2 < 64 → allowed (code3 6 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 24, r2, r3, r4, r5]) - hH (keyL [6, 24, r2, r3, r4, r5]) +
      hV (keyT [6, 24, r2, r3, r4, r5]) - hV (keyB [6, 24, r2, r3, r4, r5]) + FzF zq [6, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_24 = true := by decide +kernel
  simp only [chkB6_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 25, r2, r3, r4, r5]) - hH (keyL [6, 25, r2, r3, r4, r5]) +
      hV (keyT [6, 25, r2, r3, r4, r5]) - hV (keyB [6, 25, r2, r3, r4, r5]) + FzF zq [6, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_25 :
    ∀ r2, r2 < 64 → allowed (code3 6 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 25, r2, r3, r4, r5]) - hH (keyL [6, 25, r2, r3, r4, r5]) +
      hV (keyT [6, 25, r2, r3, r4, r5]) - hV (keyB [6, 25, r2, r3, r4, r5]) + FzF zq [6, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_25 = true := by decide +kernel
  simp only [chkB6_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 26, r2, r3, r4, r5]) - hH (keyL [6, 26, r2, r3, r4, r5]) +
      hV (keyT [6, 26, r2, r3, r4, r5]) - hV (keyB [6, 26, r2, r3, r4, r5]) + FzF zq [6, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_26 :
    ∀ r2, r2 < 64 → allowed (code3 6 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 26, r2, r3, r4, r5]) - hH (keyL [6, 26, r2, r3, r4, r5]) +
      hV (keyT [6, 26, r2, r3, r4, r5]) - hV (keyB [6, 26, r2, r3, r4, r5]) + FzF zq [6, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_26 = true := by decide +kernel
  simp only [chkB6_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 27, r2, r3, r4, r5]) - hH (keyL [6, 27, r2, r3, r4, r5]) +
      hV (keyT [6, 27, r2, r3, r4, r5]) - hV (keyB [6, 27, r2, r3, r4, r5]) + FzF zq [6, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_27 :
    ∀ r2, r2 < 64 → allowed (code3 6 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 27, r2, r3, r4, r5]) - hH (keyL [6, 27, r2, r3, r4, r5]) +
      hV (keyT [6, 27, r2, r3, r4, r5]) - hV (keyB [6, 27, r2, r3, r4, r5]) + FzF zq [6, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_27 = true := by decide +kernel
  simp only [chkB6_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 28, r2, r3, r4, r5]) - hH (keyL [6, 28, r2, r3, r4, r5]) +
      hV (keyT [6, 28, r2, r3, r4, r5]) - hV (keyB [6, 28, r2, r3, r4, r5]) + FzF zq [6, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_28 :
    ∀ r2, r2 < 64 → allowed (code3 6 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 28, r2, r3, r4, r5]) - hH (keyL [6, 28, r2, r3, r4, r5]) +
      hV (keyT [6, 28, r2, r3, r4, r5]) - hV (keyB [6, 28, r2, r3, r4, r5]) + FzF zq [6, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_28 = true := by decide +kernel
  simp only [chkB6_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 29, r2, r3, r4, r5]) - hH (keyL [6, 29, r2, r3, r4, r5]) +
      hV (keyT [6, 29, r2, r3, r4, r5]) - hV (keyB [6, 29, r2, r3, r4, r5]) + FzF zq [6, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_29 :
    ∀ r2, r2 < 64 → allowed (code3 6 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 29, r2, r3, r4, r5]) - hH (keyL [6, 29, r2, r3, r4, r5]) +
      hV (keyT [6, 29, r2, r3, r4, r5]) - hV (keyB [6, 29, r2, r3, r4, r5]) + FzF zq [6, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_29 = true := by decide +kernel
  simp only [chkB6_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 30, r2, r3, r4, r5]) - hH (keyL [6, 30, r2, r3, r4, r5]) +
      hV (keyT [6, 30, r2, r3, r4, r5]) - hV (keyB [6, 30, r2, r3, r4, r5]) + FzF zq [6, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_30 :
    ∀ r2, r2 < 64 → allowed (code3 6 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 30, r2, r3, r4, r5]) - hH (keyL [6, 30, r2, r3, r4, r5]) +
      hV (keyT [6, 30, r2, r3, r4, r5]) - hV (keyB [6, 30, r2, r3, r4, r5]) + FzF zq [6, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_30 = true := by decide +kernel
  simp only [chkB6_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 31, r2, r3, r4, r5]) - hH (keyL [6, 31, r2, r3, r4, r5]) +
      hV (keyT [6, 31, r2, r3, r4, r5]) - hV (keyB [6, 31, r2, r3, r4, r5]) + FzF zq [6, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_31 :
    ∀ r2, r2 < 64 → allowed (code3 6 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 31, r2, r3, r4, r5]) - hH (keyL [6, 31, r2, r3, r4, r5]) +
      hV (keyT [6, 31, r2, r3, r4, r5]) - hV (keyB [6, 31, r2, r3, r4, r5]) + FzF zq [6, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_31 = true := by decide +kernel
  simp only [chkB6_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 32, r2, r3, r4, r5]) - hH (keyL [6, 32, r2, r3, r4, r5]) +
      hV (keyT [6, 32, r2, r3, r4, r5]) - hV (keyB [6, 32, r2, r3, r4, r5]) + FzF zq [6, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_32 :
    ∀ r2, r2 < 64 → allowed (code3 6 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 32, r2, r3, r4, r5]) - hH (keyL [6, 32, r2, r3, r4, r5]) +
      hV (keyT [6, 32, r2, r3, r4, r5]) - hV (keyB [6, 32, r2, r3, r4, r5]) + FzF zq [6, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_32 = true := by decide +kernel
  simp only [chkB6_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 33, r2, r3, r4, r5]) - hH (keyL [6, 33, r2, r3, r4, r5]) +
      hV (keyT [6, 33, r2, r3, r4, r5]) - hV (keyB [6, 33, r2, r3, r4, r5]) + FzF zq [6, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_33 :
    ∀ r2, r2 < 64 → allowed (code3 6 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 33, r2, r3, r4, r5]) - hH (keyL [6, 33, r2, r3, r4, r5]) +
      hV (keyT [6, 33, r2, r3, r4, r5]) - hV (keyB [6, 33, r2, r3, r4, r5]) + FzF zq [6, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_33 = true := by decide +kernel
  simp only [chkB6_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 34, r2, r3, r4, r5]) - hH (keyL [6, 34, r2, r3, r4, r5]) +
      hV (keyT [6, 34, r2, r3, r4, r5]) - hV (keyB [6, 34, r2, r3, r4, r5]) + FzF zq [6, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_34 :
    ∀ r2, r2 < 64 → allowed (code3 6 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 34, r2, r3, r4, r5]) - hH (keyL [6, 34, r2, r3, r4, r5]) +
      hV (keyT [6, 34, r2, r3, r4, r5]) - hV (keyB [6, 34, r2, r3, r4, r5]) + FzF zq [6, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_34 = true := by decide +kernel
  simp only [chkB6_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 35, r2, r3, r4, r5]) - hH (keyL [6, 35, r2, r3, r4, r5]) +
      hV (keyT [6, 35, r2, r3, r4, r5]) - hV (keyB [6, 35, r2, r3, r4, r5]) + FzF zq [6, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_35 :
    ∀ r2, r2 < 64 → allowed (code3 6 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 35, r2, r3, r4, r5]) - hH (keyL [6, 35, r2, r3, r4, r5]) +
      hV (keyT [6, 35, r2, r3, r4, r5]) - hV (keyB [6, 35, r2, r3, r4, r5]) + FzF zq [6, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_35 = true := by decide +kernel
  simp only [chkB6_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 36, r2, r3, r4, r5]) - hH (keyL [6, 36, r2, r3, r4, r5]) +
      hV (keyT [6, 36, r2, r3, r4, r5]) - hV (keyB [6, 36, r2, r3, r4, r5]) + FzF zq [6, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_36 :
    ∀ r2, r2 < 64 → allowed (code3 6 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 36, r2, r3, r4, r5]) - hH (keyL [6, 36, r2, r3, r4, r5]) +
      hV (keyT [6, 36, r2, r3, r4, r5]) - hV (keyB [6, 36, r2, r3, r4, r5]) + FzF zq [6, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_36 = true := by decide +kernel
  simp only [chkB6_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 37, r2, r3, r4, r5]) - hH (keyL [6, 37, r2, r3, r4, r5]) +
      hV (keyT [6, 37, r2, r3, r4, r5]) - hV (keyB [6, 37, r2, r3, r4, r5]) + FzF zq [6, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_37 :
    ∀ r2, r2 < 64 → allowed (code3 6 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 37, r2, r3, r4, r5]) - hH (keyL [6, 37, r2, r3, r4, r5]) +
      hV (keyT [6, 37, r2, r3, r4, r5]) - hV (keyB [6, 37, r2, r3, r4, r5]) + FzF zq [6, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_37 = true := by decide +kernel
  simp only [chkB6_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 38, r2, r3, r4, r5]) - hH (keyL [6, 38, r2, r3, r4, r5]) +
      hV (keyT [6, 38, r2, r3, r4, r5]) - hV (keyB [6, 38, r2, r3, r4, r5]) + FzF zq [6, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_38 :
    ∀ r2, r2 < 64 → allowed (code3 6 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 38, r2, r3, r4, r5]) - hH (keyL [6, 38, r2, r3, r4, r5]) +
      hV (keyT [6, 38, r2, r3, r4, r5]) - hV (keyB [6, 38, r2, r3, r4, r5]) + FzF zq [6, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_38 = true := by decide +kernel
  simp only [chkB6_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 39, r2, r3, r4, r5]) - hH (keyL [6, 39, r2, r3, r4, r5]) +
      hV (keyT [6, 39, r2, r3, r4, r5]) - hV (keyB [6, 39, r2, r3, r4, r5]) + FzF zq [6, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_39 :
    ∀ r2, r2 < 64 → allowed (code3 6 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 39, r2, r3, r4, r5]) - hH (keyL [6, 39, r2, r3, r4, r5]) +
      hV (keyT [6, 39, r2, r3, r4, r5]) - hV (keyB [6, 39, r2, r3, r4, r5]) + FzF zq [6, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_39 = true := by decide +kernel
  simp only [chkB6_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 40, r2, r3, r4, r5]) - hH (keyL [6, 40, r2, r3, r4, r5]) +
      hV (keyT [6, 40, r2, r3, r4, r5]) - hV (keyB [6, 40, r2, r3, r4, r5]) + FzF zq [6, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_40 :
    ∀ r2, r2 < 64 → allowed (code3 6 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 40, r2, r3, r4, r5]) - hH (keyL [6, 40, r2, r3, r4, r5]) +
      hV (keyT [6, 40, r2, r3, r4, r5]) - hV (keyB [6, 40, r2, r3, r4, r5]) + FzF zq [6, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_40 = true := by decide +kernel
  simp only [chkB6_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 41, r2, r3, r4, r5]) - hH (keyL [6, 41, r2, r3, r4, r5]) +
      hV (keyT [6, 41, r2, r3, r4, r5]) - hV (keyB [6, 41, r2, r3, r4, r5]) + FzF zq [6, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_41 :
    ∀ r2, r2 < 64 → allowed (code3 6 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 41, r2, r3, r4, r5]) - hH (keyL [6, 41, r2, r3, r4, r5]) +
      hV (keyT [6, 41, r2, r3, r4, r5]) - hV (keyB [6, 41, r2, r3, r4, r5]) + FzF zq [6, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_41 = true := by decide +kernel
  simp only [chkB6_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 42, r2, r3, r4, r5]) - hH (keyL [6, 42, r2, r3, r4, r5]) +
      hV (keyT [6, 42, r2, r3, r4, r5]) - hV (keyB [6, 42, r2, r3, r4, r5]) + FzF zq [6, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_42 :
    ∀ r2, r2 < 64 → allowed (code3 6 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 42, r2, r3, r4, r5]) - hH (keyL [6, 42, r2, r3, r4, r5]) +
      hV (keyT [6, 42, r2, r3, r4, r5]) - hV (keyB [6, 42, r2, r3, r4, r5]) + FzF zq [6, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_42 = true := by decide +kernel
  simp only [chkB6_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 43, r2, r3, r4, r5]) - hH (keyL [6, 43, r2, r3, r4, r5]) +
      hV (keyT [6, 43, r2, r3, r4, r5]) - hV (keyB [6, 43, r2, r3, r4, r5]) + FzF zq [6, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_43 :
    ∀ r2, r2 < 64 → allowed (code3 6 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 43, r2, r3, r4, r5]) - hH (keyL [6, 43, r2, r3, r4, r5]) +
      hV (keyT [6, 43, r2, r3, r4, r5]) - hV (keyB [6, 43, r2, r3, r4, r5]) + FzF zq [6, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_43 = true := by decide +kernel
  simp only [chkB6_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 44, r2, r3, r4, r5]) - hH (keyL [6, 44, r2, r3, r4, r5]) +
      hV (keyT [6, 44, r2, r3, r4, r5]) - hV (keyB [6, 44, r2, r3, r4, r5]) + FzF zq [6, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_44 :
    ∀ r2, r2 < 64 → allowed (code3 6 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 44, r2, r3, r4, r5]) - hH (keyL [6, 44, r2, r3, r4, r5]) +
      hV (keyT [6, 44, r2, r3, r4, r5]) - hV (keyB [6, 44, r2, r3, r4, r5]) + FzF zq [6, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_44 = true := by decide +kernel
  simp only [chkB6_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 45, r2, r3, r4, r5]) - hH (keyL [6, 45, r2, r3, r4, r5]) +
      hV (keyT [6, 45, r2, r3, r4, r5]) - hV (keyB [6, 45, r2, r3, r4, r5]) + FzF zq [6, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_45 :
    ∀ r2, r2 < 64 → allowed (code3 6 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 45, r2, r3, r4, r5]) - hH (keyL [6, 45, r2, r3, r4, r5]) +
      hV (keyT [6, 45, r2, r3, r4, r5]) - hV (keyB [6, 45, r2, r3, r4, r5]) + FzF zq [6, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_45 = true := by decide +kernel
  simp only [chkB6_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 46, r2, r3, r4, r5]) - hH (keyL [6, 46, r2, r3, r4, r5]) +
      hV (keyT [6, 46, r2, r3, r4, r5]) - hV (keyB [6, 46, r2, r3, r4, r5]) + FzF zq [6, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_46 :
    ∀ r2, r2 < 64 → allowed (code3 6 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 46, r2, r3, r4, r5]) - hH (keyL [6, 46, r2, r3, r4, r5]) +
      hV (keyT [6, 46, r2, r3, r4, r5]) - hV (keyB [6, 46, r2, r3, r4, r5]) + FzF zq [6, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_46 = true := by decide +kernel
  simp only [chkB6_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 47, r2, r3, r4, r5]) - hH (keyL [6, 47, r2, r3, r4, r5]) +
      hV (keyT [6, 47, r2, r3, r4, r5]) - hV (keyB [6, 47, r2, r3, r4, r5]) + FzF zq [6, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_47 :
    ∀ r2, r2 < 64 → allowed (code3 6 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 47, r2, r3, r4, r5]) - hH (keyL [6, 47, r2, r3, r4, r5]) +
      hV (keyT [6, 47, r2, r3, r4, r5]) - hV (keyB [6, 47, r2, r3, r4, r5]) + FzF zq [6, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_47 = true := by decide +kernel
  simp only [chkB6_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 48, r2, r3, r4, r5]) - hH (keyL [6, 48, r2, r3, r4, r5]) +
      hV (keyT [6, 48, r2, r3, r4, r5]) - hV (keyB [6, 48, r2, r3, r4, r5]) + FzF zq [6, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_48 :
    ∀ r2, r2 < 64 → allowed (code3 6 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 48, r2, r3, r4, r5]) - hH (keyL [6, 48, r2, r3, r4, r5]) +
      hV (keyT [6, 48, r2, r3, r4, r5]) - hV (keyB [6, 48, r2, r3, r4, r5]) + FzF zq [6, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_48 = true := by decide +kernel
  simp only [chkB6_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 49, r2, r3, r4, r5]) - hH (keyL [6, 49, r2, r3, r4, r5]) +
      hV (keyT [6, 49, r2, r3, r4, r5]) - hV (keyB [6, 49, r2, r3, r4, r5]) + FzF zq [6, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_49 :
    ∀ r2, r2 < 64 → allowed (code3 6 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 49, r2, r3, r4, r5]) - hH (keyL [6, 49, r2, r3, r4, r5]) +
      hV (keyT [6, 49, r2, r3, r4, r5]) - hV (keyB [6, 49, r2, r3, r4, r5]) + FzF zq [6, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_49 = true := by decide +kernel
  simp only [chkB6_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 50, r2, r3, r4, r5]) - hH (keyL [6, 50, r2, r3, r4, r5]) +
      hV (keyT [6, 50, r2, r3, r4, r5]) - hV (keyB [6, 50, r2, r3, r4, r5]) + FzF zq [6, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_50 :
    ∀ r2, r2 < 64 → allowed (code3 6 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 50, r2, r3, r4, r5]) - hH (keyL [6, 50, r2, r3, r4, r5]) +
      hV (keyT [6, 50, r2, r3, r4, r5]) - hV (keyB [6, 50, r2, r3, r4, r5]) + FzF zq [6, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_50 = true := by decide +kernel
  simp only [chkB6_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 51, r2, r3, r4, r5]) - hH (keyL [6, 51, r2, r3, r4, r5]) +
      hV (keyT [6, 51, r2, r3, r4, r5]) - hV (keyB [6, 51, r2, r3, r4, r5]) + FzF zq [6, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_51 :
    ∀ r2, r2 < 64 → allowed (code3 6 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 51, r2, r3, r4, r5]) - hH (keyL [6, 51, r2, r3, r4, r5]) +
      hV (keyT [6, 51, r2, r3, r4, r5]) - hV (keyB [6, 51, r2, r3, r4, r5]) + FzF zq [6, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_51 = true := by decide +kernel
  simp only [chkB6_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 52, r2, r3, r4, r5]) - hH (keyL [6, 52, r2, r3, r4, r5]) +
      hV (keyT [6, 52, r2, r3, r4, r5]) - hV (keyB [6, 52, r2, r3, r4, r5]) + FzF zq [6, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_52 :
    ∀ r2, r2 < 64 → allowed (code3 6 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 52, r2, r3, r4, r5]) - hH (keyL [6, 52, r2, r3, r4, r5]) +
      hV (keyT [6, 52, r2, r3, r4, r5]) - hV (keyB [6, 52, r2, r3, r4, r5]) + FzF zq [6, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_52 = true := by decide +kernel
  simp only [chkB6_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 53, r2, r3, r4, r5]) - hH (keyL [6, 53, r2, r3, r4, r5]) +
      hV (keyT [6, 53, r2, r3, r4, r5]) - hV (keyB [6, 53, r2, r3, r4, r5]) + FzF zq [6, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_53 :
    ∀ r2, r2 < 64 → allowed (code3 6 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 53, r2, r3, r4, r5]) - hH (keyL [6, 53, r2, r3, r4, r5]) +
      hV (keyT [6, 53, r2, r3, r4, r5]) - hV (keyB [6, 53, r2, r3, r4, r5]) + FzF zq [6, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_53 = true := by decide +kernel
  simp only [chkB6_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 54, r2, r3, r4, r5]) - hH (keyL [6, 54, r2, r3, r4, r5]) +
      hV (keyT [6, 54, r2, r3, r4, r5]) - hV (keyB [6, 54, r2, r3, r4, r5]) + FzF zq [6, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_54 :
    ∀ r2, r2 < 64 → allowed (code3 6 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 54, r2, r3, r4, r5]) - hH (keyL [6, 54, r2, r3, r4, r5]) +
      hV (keyT [6, 54, r2, r3, r4, r5]) - hV (keyB [6, 54, r2, r3, r4, r5]) + FzF zq [6, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_54 = true := by decide +kernel
  simp only [chkB6_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 55, r2, r3, r4, r5]) - hH (keyL [6, 55, r2, r3, r4, r5]) +
      hV (keyT [6, 55, r2, r3, r4, r5]) - hV (keyB [6, 55, r2, r3, r4, r5]) + FzF zq [6, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_55 :
    ∀ r2, r2 < 64 → allowed (code3 6 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 55, r2, r3, r4, r5]) - hH (keyL [6, 55, r2, r3, r4, r5]) +
      hV (keyT [6, 55, r2, r3, r4, r5]) - hV (keyB [6, 55, r2, r3, r4, r5]) + FzF zq [6, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_55 = true := by decide +kernel
  simp only [chkB6_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 56, r2, r3, r4, r5]) - hH (keyL [6, 56, r2, r3, r4, r5]) +
      hV (keyT [6, 56, r2, r3, r4, r5]) - hV (keyB [6, 56, r2, r3, r4, r5]) + FzF zq [6, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_56 :
    ∀ r2, r2 < 64 → allowed (code3 6 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 56, r2, r3, r4, r5]) - hH (keyL [6, 56, r2, r3, r4, r5]) +
      hV (keyT [6, 56, r2, r3, r4, r5]) - hV (keyB [6, 56, r2, r3, r4, r5]) + FzF zq [6, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_56 = true := by decide +kernel
  simp only [chkB6_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 57, r2, r3, r4, r5]) - hH (keyL [6, 57, r2, r3, r4, r5]) +
      hV (keyT [6, 57, r2, r3, r4, r5]) - hV (keyB [6, 57, r2, r3, r4, r5]) + FzF zq [6, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_57 :
    ∀ r2, r2 < 64 → allowed (code3 6 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 57, r2, r3, r4, r5]) - hH (keyL [6, 57, r2, r3, r4, r5]) +
      hV (keyT [6, 57, r2, r3, r4, r5]) - hV (keyB [6, 57, r2, r3, r4, r5]) + FzF zq [6, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_57 = true := by decide +kernel
  simp only [chkB6_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 58, r2, r3, r4, r5]) - hH (keyL [6, 58, r2, r3, r4, r5]) +
      hV (keyT [6, 58, r2, r3, r4, r5]) - hV (keyB [6, 58, r2, r3, r4, r5]) + FzF zq [6, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_58 :
    ∀ r2, r2 < 64 → allowed (code3 6 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 58, r2, r3, r4, r5]) - hH (keyL [6, 58, r2, r3, r4, r5]) +
      hV (keyT [6, 58, r2, r3, r4, r5]) - hV (keyB [6, 58, r2, r3, r4, r5]) + FzF zq [6, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_58 = true := by decide +kernel
  simp only [chkB6_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 59, r2, r3, r4, r5]) - hH (keyL [6, 59, r2, r3, r4, r5]) +
      hV (keyT [6, 59, r2, r3, r4, r5]) - hV (keyB [6, 59, r2, r3, r4, r5]) + FzF zq [6, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_59 :
    ∀ r2, r2 < 64 → allowed (code3 6 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 59, r2, r3, r4, r5]) - hH (keyL [6, 59, r2, r3, r4, r5]) +
      hV (keyT [6, 59, r2, r3, r4, r5]) - hV (keyB [6, 59, r2, r3, r4, r5]) + FzF zq [6, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_59 = true := by decide +kernel
  simp only [chkB6_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 60, r2, r3, r4, r5]) - hH (keyL [6, 60, r2, r3, r4, r5]) +
      hV (keyT [6, 60, r2, r3, r4, r5]) - hV (keyB [6, 60, r2, r3, r4, r5]) + FzF zq [6, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_60 :
    ∀ r2, r2 < 64 → allowed (code3 6 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 60, r2, r3, r4, r5]) - hH (keyL [6, 60, r2, r3, r4, r5]) +
      hV (keyT [6, 60, r2, r3, r4, r5]) - hV (keyB [6, 60, r2, r3, r4, r5]) + FzF zq [6, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_60 = true := by decide +kernel
  simp only [chkB6_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 61, r2, r3, r4, r5]) - hH (keyL [6, 61, r2, r3, r4, r5]) +
      hV (keyT [6, 61, r2, r3, r4, r5]) - hV (keyB [6, 61, r2, r3, r4, r5]) + FzF zq [6, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_61 :
    ∀ r2, r2 < 64 → allowed (code3 6 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 61, r2, r3, r4, r5]) - hH (keyL [6, 61, r2, r3, r4, r5]) +
      hV (keyT [6, 61, r2, r3, r4, r5]) - hV (keyB [6, 61, r2, r3, r4, r5]) + FzF zq [6, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_61 = true := by decide +kernel
  simp only [chkB6_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 62, r2, r3, r4, r5]) - hH (keyL [6, 62, r2, r3, r4, r5]) +
      hV (keyT [6, 62, r2, r3, r4, r5]) - hV (keyB [6, 62, r2, r3, r4, r5]) + FzF zq [6, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_62 :
    ∀ r2, r2 < 64 → allowed (code3 6 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 62, r2, r3, r4, r5]) - hH (keyL [6, 62, r2, r3, r4, r5]) +
      hV (keyT [6, 62, r2, r3, r4, r5]) - hV (keyB [6, 62, r2, r3, r4, r5]) + FzF zq [6, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_62 = true := by decide +kernel
  simp only [chkB6_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB6_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 6 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [6, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 63, r2, r3, r4, r5]) - hH (keyL [6, 63, r2, r3, r4, r5]) +
      hV (keyT [6, 63, r2, r3, r4, r5]) - hV (keyB [6, 63, r2, r3, r4, r5]) + FzF zq [6, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk6_63 :
    ∀ r2, r2 < 64 → allowed (code3 6 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, 63, r2, r3, r4, r5]) - hH (keyL [6, 63, r2, r3, r4, r5]) +
      hV (keyT [6, 63, r2, r3, r4, r5]) - hV (keyB [6, 63, r2, r3, r4, r5]) + FzF zq [6, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB6_63 = true := by decide +kernel
  simp only [chkB6_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 6 satisfies the certificate inequality. -/
theorem chk6 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 6 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [6, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [6, r1, r2, r3, r4, r5]) - hH (keyL [6, r1, r2, r3, r4, r5]) +
      hV (keyT [6, r1, r2, r3, r4, r5]) - hV (keyB [6, r1, r2, r3, r4, r5]) + FzF zq [6, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk6_0
  · exact chk6_1
  · exact chk6_2
  · exact chk6_3
  · exact chk6_4
  · exact chk6_5
  · exact chk6_6
  · exact chk6_7
  · exact chk6_8
  · exact chk6_9
  · exact chk6_10
  · exact chk6_11
  · exact chk6_12
  · exact chk6_13
  · exact chk6_14
  · exact chk6_15
  · exact chk6_16
  · exact chk6_17
  · exact chk6_18
  · exact chk6_19
  · exact chk6_20
  · exact chk6_21
  · exact chk6_22
  · exact chk6_23
  · exact chk6_24
  · exact chk6_25
  · exact chk6_26
  · exact chk6_27
  · exact chk6_28
  · exact chk6_29
  · exact chk6_30
  · exact chk6_31
  · exact chk6_32
  · exact chk6_33
  · exact chk6_34
  · exact chk6_35
  · exact chk6_36
  · exact chk6_37
  · exact chk6_38
  · exact chk6_39
  · exact chk6_40
  · exact chk6_41
  · exact chk6_42
  · exact chk6_43
  · exact chk6_44
  · exact chk6_45
  · exact chk6_46
  · exact chk6_47
  · exact chk6_48
  · exact chk6_49
  · exact chk6_50
  · exact chk6_51
  · exact chk6_52
  · exact chk6_53
  · exact chk6_54
  · exact chk6_55
  · exact chk6_56
  · exact chk6_57
  · exact chk6_58
  · exact chk6_59
  · exact chk6_60
  · exact chk6_61
  · exact chk6_62
  · exact chk6_63

end ThinCoupled.Proto6
