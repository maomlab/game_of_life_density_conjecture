import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB58_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 0, r2, r3, r4, r5]) - hH (keyL [58, 0, r2, r3, r4, r5]) +
      hV (keyT [58, 0, r2, r3, r4, r5]) - hV (keyB [58, 0, r2, r3, r4, r5]) + FzF zq [58, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_0 :
    ∀ r2, r2 < 64 → allowed (code3 58 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 0, r2, r3, r4, r5]) - hH (keyL [58, 0, r2, r3, r4, r5]) +
      hV (keyT [58, 0, r2, r3, r4, r5]) - hV (keyB [58, 0, r2, r3, r4, r5]) + FzF zq [58, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_0 = true := by decide +kernel
  simp only [chkB58_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 1, r2, r3, r4, r5]) - hH (keyL [58, 1, r2, r3, r4, r5]) +
      hV (keyT [58, 1, r2, r3, r4, r5]) - hV (keyB [58, 1, r2, r3, r4, r5]) + FzF zq [58, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_1 :
    ∀ r2, r2 < 64 → allowed (code3 58 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 1, r2, r3, r4, r5]) - hH (keyL [58, 1, r2, r3, r4, r5]) +
      hV (keyT [58, 1, r2, r3, r4, r5]) - hV (keyB [58, 1, r2, r3, r4, r5]) + FzF zq [58, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_1 = true := by decide +kernel
  simp only [chkB58_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 2, r2, r3, r4, r5]) - hH (keyL [58, 2, r2, r3, r4, r5]) +
      hV (keyT [58, 2, r2, r3, r4, r5]) - hV (keyB [58, 2, r2, r3, r4, r5]) + FzF zq [58, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_2 :
    ∀ r2, r2 < 64 → allowed (code3 58 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 2, r2, r3, r4, r5]) - hH (keyL [58, 2, r2, r3, r4, r5]) +
      hV (keyT [58, 2, r2, r3, r4, r5]) - hV (keyB [58, 2, r2, r3, r4, r5]) + FzF zq [58, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_2 = true := by decide +kernel
  simp only [chkB58_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 3, r2, r3, r4, r5]) - hH (keyL [58, 3, r2, r3, r4, r5]) +
      hV (keyT [58, 3, r2, r3, r4, r5]) - hV (keyB [58, 3, r2, r3, r4, r5]) + FzF zq [58, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_3 :
    ∀ r2, r2 < 64 → allowed (code3 58 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 3, r2, r3, r4, r5]) - hH (keyL [58, 3, r2, r3, r4, r5]) +
      hV (keyT [58, 3, r2, r3, r4, r5]) - hV (keyB [58, 3, r2, r3, r4, r5]) + FzF zq [58, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_3 = true := by decide +kernel
  simp only [chkB58_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 4, r2, r3, r4, r5]) - hH (keyL [58, 4, r2, r3, r4, r5]) +
      hV (keyT [58, 4, r2, r3, r4, r5]) - hV (keyB [58, 4, r2, r3, r4, r5]) + FzF zq [58, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_4 :
    ∀ r2, r2 < 64 → allowed (code3 58 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 4, r2, r3, r4, r5]) - hH (keyL [58, 4, r2, r3, r4, r5]) +
      hV (keyT [58, 4, r2, r3, r4, r5]) - hV (keyB [58, 4, r2, r3, r4, r5]) + FzF zq [58, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_4 = true := by decide +kernel
  simp only [chkB58_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 5, r2, r3, r4, r5]) - hH (keyL [58, 5, r2, r3, r4, r5]) +
      hV (keyT [58, 5, r2, r3, r4, r5]) - hV (keyB [58, 5, r2, r3, r4, r5]) + FzF zq [58, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_5 :
    ∀ r2, r2 < 64 → allowed (code3 58 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 5, r2, r3, r4, r5]) - hH (keyL [58, 5, r2, r3, r4, r5]) +
      hV (keyT [58, 5, r2, r3, r4, r5]) - hV (keyB [58, 5, r2, r3, r4, r5]) + FzF zq [58, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_5 = true := by decide +kernel
  simp only [chkB58_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 6, r2, r3, r4, r5]) - hH (keyL [58, 6, r2, r3, r4, r5]) +
      hV (keyT [58, 6, r2, r3, r4, r5]) - hV (keyB [58, 6, r2, r3, r4, r5]) + FzF zq [58, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_6 :
    ∀ r2, r2 < 64 → allowed (code3 58 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 6, r2, r3, r4, r5]) - hH (keyL [58, 6, r2, r3, r4, r5]) +
      hV (keyT [58, 6, r2, r3, r4, r5]) - hV (keyB [58, 6, r2, r3, r4, r5]) + FzF zq [58, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_6 = true := by decide +kernel
  simp only [chkB58_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 7, r2, r3, r4, r5]) - hH (keyL [58, 7, r2, r3, r4, r5]) +
      hV (keyT [58, 7, r2, r3, r4, r5]) - hV (keyB [58, 7, r2, r3, r4, r5]) + FzF zq [58, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_7 :
    ∀ r2, r2 < 64 → allowed (code3 58 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 7, r2, r3, r4, r5]) - hH (keyL [58, 7, r2, r3, r4, r5]) +
      hV (keyT [58, 7, r2, r3, r4, r5]) - hV (keyB [58, 7, r2, r3, r4, r5]) + FzF zq [58, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_7 = true := by decide +kernel
  simp only [chkB58_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 8, r2, r3, r4, r5]) - hH (keyL [58, 8, r2, r3, r4, r5]) +
      hV (keyT [58, 8, r2, r3, r4, r5]) - hV (keyB [58, 8, r2, r3, r4, r5]) + FzF zq [58, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_8 :
    ∀ r2, r2 < 64 → allowed (code3 58 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 8, r2, r3, r4, r5]) - hH (keyL [58, 8, r2, r3, r4, r5]) +
      hV (keyT [58, 8, r2, r3, r4, r5]) - hV (keyB [58, 8, r2, r3, r4, r5]) + FzF zq [58, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_8 = true := by decide +kernel
  simp only [chkB58_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 9, r2, r3, r4, r5]) - hH (keyL [58, 9, r2, r3, r4, r5]) +
      hV (keyT [58, 9, r2, r3, r4, r5]) - hV (keyB [58, 9, r2, r3, r4, r5]) + FzF zq [58, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_9 :
    ∀ r2, r2 < 64 → allowed (code3 58 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 9, r2, r3, r4, r5]) - hH (keyL [58, 9, r2, r3, r4, r5]) +
      hV (keyT [58, 9, r2, r3, r4, r5]) - hV (keyB [58, 9, r2, r3, r4, r5]) + FzF zq [58, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_9 = true := by decide +kernel
  simp only [chkB58_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 10, r2, r3, r4, r5]) - hH (keyL [58, 10, r2, r3, r4, r5]) +
      hV (keyT [58, 10, r2, r3, r4, r5]) - hV (keyB [58, 10, r2, r3, r4, r5]) + FzF zq [58, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_10 :
    ∀ r2, r2 < 64 → allowed (code3 58 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 10, r2, r3, r4, r5]) - hH (keyL [58, 10, r2, r3, r4, r5]) +
      hV (keyT [58, 10, r2, r3, r4, r5]) - hV (keyB [58, 10, r2, r3, r4, r5]) + FzF zq [58, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_10 = true := by decide +kernel
  simp only [chkB58_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 11, r2, r3, r4, r5]) - hH (keyL [58, 11, r2, r3, r4, r5]) +
      hV (keyT [58, 11, r2, r3, r4, r5]) - hV (keyB [58, 11, r2, r3, r4, r5]) + FzF zq [58, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_11 :
    ∀ r2, r2 < 64 → allowed (code3 58 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 11, r2, r3, r4, r5]) - hH (keyL [58, 11, r2, r3, r4, r5]) +
      hV (keyT [58, 11, r2, r3, r4, r5]) - hV (keyB [58, 11, r2, r3, r4, r5]) + FzF zq [58, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_11 = true := by decide +kernel
  simp only [chkB58_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 12, r2, r3, r4, r5]) - hH (keyL [58, 12, r2, r3, r4, r5]) +
      hV (keyT [58, 12, r2, r3, r4, r5]) - hV (keyB [58, 12, r2, r3, r4, r5]) + FzF zq [58, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_12 :
    ∀ r2, r2 < 64 → allowed (code3 58 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 12, r2, r3, r4, r5]) - hH (keyL [58, 12, r2, r3, r4, r5]) +
      hV (keyT [58, 12, r2, r3, r4, r5]) - hV (keyB [58, 12, r2, r3, r4, r5]) + FzF zq [58, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_12 = true := by decide +kernel
  simp only [chkB58_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 13, r2, r3, r4, r5]) - hH (keyL [58, 13, r2, r3, r4, r5]) +
      hV (keyT [58, 13, r2, r3, r4, r5]) - hV (keyB [58, 13, r2, r3, r4, r5]) + FzF zq [58, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_13 :
    ∀ r2, r2 < 64 → allowed (code3 58 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 13, r2, r3, r4, r5]) - hH (keyL [58, 13, r2, r3, r4, r5]) +
      hV (keyT [58, 13, r2, r3, r4, r5]) - hV (keyB [58, 13, r2, r3, r4, r5]) + FzF zq [58, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_13 = true := by decide +kernel
  simp only [chkB58_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 14, r2, r3, r4, r5]) - hH (keyL [58, 14, r2, r3, r4, r5]) +
      hV (keyT [58, 14, r2, r3, r4, r5]) - hV (keyB [58, 14, r2, r3, r4, r5]) + FzF zq [58, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_14 :
    ∀ r2, r2 < 64 → allowed (code3 58 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 14, r2, r3, r4, r5]) - hH (keyL [58, 14, r2, r3, r4, r5]) +
      hV (keyT [58, 14, r2, r3, r4, r5]) - hV (keyB [58, 14, r2, r3, r4, r5]) + FzF zq [58, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_14 = true := by decide +kernel
  simp only [chkB58_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 15, r2, r3, r4, r5]) - hH (keyL [58, 15, r2, r3, r4, r5]) +
      hV (keyT [58, 15, r2, r3, r4, r5]) - hV (keyB [58, 15, r2, r3, r4, r5]) + FzF zq [58, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_15 :
    ∀ r2, r2 < 64 → allowed (code3 58 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 15, r2, r3, r4, r5]) - hH (keyL [58, 15, r2, r3, r4, r5]) +
      hV (keyT [58, 15, r2, r3, r4, r5]) - hV (keyB [58, 15, r2, r3, r4, r5]) + FzF zq [58, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_15 = true := by decide +kernel
  simp only [chkB58_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 16, r2, r3, r4, r5]) - hH (keyL [58, 16, r2, r3, r4, r5]) +
      hV (keyT [58, 16, r2, r3, r4, r5]) - hV (keyB [58, 16, r2, r3, r4, r5]) + FzF zq [58, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_16 :
    ∀ r2, r2 < 64 → allowed (code3 58 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 16, r2, r3, r4, r5]) - hH (keyL [58, 16, r2, r3, r4, r5]) +
      hV (keyT [58, 16, r2, r3, r4, r5]) - hV (keyB [58, 16, r2, r3, r4, r5]) + FzF zq [58, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_16 = true := by decide +kernel
  simp only [chkB58_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 17, r2, r3, r4, r5]) - hH (keyL [58, 17, r2, r3, r4, r5]) +
      hV (keyT [58, 17, r2, r3, r4, r5]) - hV (keyB [58, 17, r2, r3, r4, r5]) + FzF zq [58, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_17 :
    ∀ r2, r2 < 64 → allowed (code3 58 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 17, r2, r3, r4, r5]) - hH (keyL [58, 17, r2, r3, r4, r5]) +
      hV (keyT [58, 17, r2, r3, r4, r5]) - hV (keyB [58, 17, r2, r3, r4, r5]) + FzF zq [58, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_17 = true := by decide +kernel
  simp only [chkB58_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 18, r2, r3, r4, r5]) - hH (keyL [58, 18, r2, r3, r4, r5]) +
      hV (keyT [58, 18, r2, r3, r4, r5]) - hV (keyB [58, 18, r2, r3, r4, r5]) + FzF zq [58, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_18 :
    ∀ r2, r2 < 64 → allowed (code3 58 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 18, r2, r3, r4, r5]) - hH (keyL [58, 18, r2, r3, r4, r5]) +
      hV (keyT [58, 18, r2, r3, r4, r5]) - hV (keyB [58, 18, r2, r3, r4, r5]) + FzF zq [58, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_18 = true := by decide +kernel
  simp only [chkB58_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 19, r2, r3, r4, r5]) - hH (keyL [58, 19, r2, r3, r4, r5]) +
      hV (keyT [58, 19, r2, r3, r4, r5]) - hV (keyB [58, 19, r2, r3, r4, r5]) + FzF zq [58, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_19 :
    ∀ r2, r2 < 64 → allowed (code3 58 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 19, r2, r3, r4, r5]) - hH (keyL [58, 19, r2, r3, r4, r5]) +
      hV (keyT [58, 19, r2, r3, r4, r5]) - hV (keyB [58, 19, r2, r3, r4, r5]) + FzF zq [58, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_19 = true := by decide +kernel
  simp only [chkB58_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 20, r2, r3, r4, r5]) - hH (keyL [58, 20, r2, r3, r4, r5]) +
      hV (keyT [58, 20, r2, r3, r4, r5]) - hV (keyB [58, 20, r2, r3, r4, r5]) + FzF zq [58, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_20 :
    ∀ r2, r2 < 64 → allowed (code3 58 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 20, r2, r3, r4, r5]) - hH (keyL [58, 20, r2, r3, r4, r5]) +
      hV (keyT [58, 20, r2, r3, r4, r5]) - hV (keyB [58, 20, r2, r3, r4, r5]) + FzF zq [58, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_20 = true := by decide +kernel
  simp only [chkB58_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 21, r2, r3, r4, r5]) - hH (keyL [58, 21, r2, r3, r4, r5]) +
      hV (keyT [58, 21, r2, r3, r4, r5]) - hV (keyB [58, 21, r2, r3, r4, r5]) + FzF zq [58, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_21 :
    ∀ r2, r2 < 64 → allowed (code3 58 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 21, r2, r3, r4, r5]) - hH (keyL [58, 21, r2, r3, r4, r5]) +
      hV (keyT [58, 21, r2, r3, r4, r5]) - hV (keyB [58, 21, r2, r3, r4, r5]) + FzF zq [58, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_21 = true := by decide +kernel
  simp only [chkB58_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 22, r2, r3, r4, r5]) - hH (keyL [58, 22, r2, r3, r4, r5]) +
      hV (keyT [58, 22, r2, r3, r4, r5]) - hV (keyB [58, 22, r2, r3, r4, r5]) + FzF zq [58, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_22 :
    ∀ r2, r2 < 64 → allowed (code3 58 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 22, r2, r3, r4, r5]) - hH (keyL [58, 22, r2, r3, r4, r5]) +
      hV (keyT [58, 22, r2, r3, r4, r5]) - hV (keyB [58, 22, r2, r3, r4, r5]) + FzF zq [58, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_22 = true := by decide +kernel
  simp only [chkB58_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 23, r2, r3, r4, r5]) - hH (keyL [58, 23, r2, r3, r4, r5]) +
      hV (keyT [58, 23, r2, r3, r4, r5]) - hV (keyB [58, 23, r2, r3, r4, r5]) + FzF zq [58, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_23 :
    ∀ r2, r2 < 64 → allowed (code3 58 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 23, r2, r3, r4, r5]) - hH (keyL [58, 23, r2, r3, r4, r5]) +
      hV (keyT [58, 23, r2, r3, r4, r5]) - hV (keyB [58, 23, r2, r3, r4, r5]) + FzF zq [58, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_23 = true := by decide +kernel
  simp only [chkB58_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 24, r2, r3, r4, r5]) - hH (keyL [58, 24, r2, r3, r4, r5]) +
      hV (keyT [58, 24, r2, r3, r4, r5]) - hV (keyB [58, 24, r2, r3, r4, r5]) + FzF zq [58, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_24 :
    ∀ r2, r2 < 64 → allowed (code3 58 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 24, r2, r3, r4, r5]) - hH (keyL [58, 24, r2, r3, r4, r5]) +
      hV (keyT [58, 24, r2, r3, r4, r5]) - hV (keyB [58, 24, r2, r3, r4, r5]) + FzF zq [58, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_24 = true := by decide +kernel
  simp only [chkB58_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 25, r2, r3, r4, r5]) - hH (keyL [58, 25, r2, r3, r4, r5]) +
      hV (keyT [58, 25, r2, r3, r4, r5]) - hV (keyB [58, 25, r2, r3, r4, r5]) + FzF zq [58, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_25 :
    ∀ r2, r2 < 64 → allowed (code3 58 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 25, r2, r3, r4, r5]) - hH (keyL [58, 25, r2, r3, r4, r5]) +
      hV (keyT [58, 25, r2, r3, r4, r5]) - hV (keyB [58, 25, r2, r3, r4, r5]) + FzF zq [58, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_25 = true := by decide +kernel
  simp only [chkB58_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 26, r2, r3, r4, r5]) - hH (keyL [58, 26, r2, r3, r4, r5]) +
      hV (keyT [58, 26, r2, r3, r4, r5]) - hV (keyB [58, 26, r2, r3, r4, r5]) + FzF zq [58, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_26 :
    ∀ r2, r2 < 64 → allowed (code3 58 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 26, r2, r3, r4, r5]) - hH (keyL [58, 26, r2, r3, r4, r5]) +
      hV (keyT [58, 26, r2, r3, r4, r5]) - hV (keyB [58, 26, r2, r3, r4, r5]) + FzF zq [58, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_26 = true := by decide +kernel
  simp only [chkB58_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 27, r2, r3, r4, r5]) - hH (keyL [58, 27, r2, r3, r4, r5]) +
      hV (keyT [58, 27, r2, r3, r4, r5]) - hV (keyB [58, 27, r2, r3, r4, r5]) + FzF zq [58, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_27 :
    ∀ r2, r2 < 64 → allowed (code3 58 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 27, r2, r3, r4, r5]) - hH (keyL [58, 27, r2, r3, r4, r5]) +
      hV (keyT [58, 27, r2, r3, r4, r5]) - hV (keyB [58, 27, r2, r3, r4, r5]) + FzF zq [58, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_27 = true := by decide +kernel
  simp only [chkB58_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 28, r2, r3, r4, r5]) - hH (keyL [58, 28, r2, r3, r4, r5]) +
      hV (keyT [58, 28, r2, r3, r4, r5]) - hV (keyB [58, 28, r2, r3, r4, r5]) + FzF zq [58, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_28 :
    ∀ r2, r2 < 64 → allowed (code3 58 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 28, r2, r3, r4, r5]) - hH (keyL [58, 28, r2, r3, r4, r5]) +
      hV (keyT [58, 28, r2, r3, r4, r5]) - hV (keyB [58, 28, r2, r3, r4, r5]) + FzF zq [58, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_28 = true := by decide +kernel
  simp only [chkB58_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 29, r2, r3, r4, r5]) - hH (keyL [58, 29, r2, r3, r4, r5]) +
      hV (keyT [58, 29, r2, r3, r4, r5]) - hV (keyB [58, 29, r2, r3, r4, r5]) + FzF zq [58, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_29 :
    ∀ r2, r2 < 64 → allowed (code3 58 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 29, r2, r3, r4, r5]) - hH (keyL [58, 29, r2, r3, r4, r5]) +
      hV (keyT [58, 29, r2, r3, r4, r5]) - hV (keyB [58, 29, r2, r3, r4, r5]) + FzF zq [58, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_29 = true := by decide +kernel
  simp only [chkB58_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 30, r2, r3, r4, r5]) - hH (keyL [58, 30, r2, r3, r4, r5]) +
      hV (keyT [58, 30, r2, r3, r4, r5]) - hV (keyB [58, 30, r2, r3, r4, r5]) + FzF zq [58, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_30 :
    ∀ r2, r2 < 64 → allowed (code3 58 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 30, r2, r3, r4, r5]) - hH (keyL [58, 30, r2, r3, r4, r5]) +
      hV (keyT [58, 30, r2, r3, r4, r5]) - hV (keyB [58, 30, r2, r3, r4, r5]) + FzF zq [58, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_30 = true := by decide +kernel
  simp only [chkB58_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 31, r2, r3, r4, r5]) - hH (keyL [58, 31, r2, r3, r4, r5]) +
      hV (keyT [58, 31, r2, r3, r4, r5]) - hV (keyB [58, 31, r2, r3, r4, r5]) + FzF zq [58, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_31 :
    ∀ r2, r2 < 64 → allowed (code3 58 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 31, r2, r3, r4, r5]) - hH (keyL [58, 31, r2, r3, r4, r5]) +
      hV (keyT [58, 31, r2, r3, r4, r5]) - hV (keyB [58, 31, r2, r3, r4, r5]) + FzF zq [58, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_31 = true := by decide +kernel
  simp only [chkB58_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 32, r2, r3, r4, r5]) - hH (keyL [58, 32, r2, r3, r4, r5]) +
      hV (keyT [58, 32, r2, r3, r4, r5]) - hV (keyB [58, 32, r2, r3, r4, r5]) + FzF zq [58, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_32 :
    ∀ r2, r2 < 64 → allowed (code3 58 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 32, r2, r3, r4, r5]) - hH (keyL [58, 32, r2, r3, r4, r5]) +
      hV (keyT [58, 32, r2, r3, r4, r5]) - hV (keyB [58, 32, r2, r3, r4, r5]) + FzF zq [58, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_32 = true := by decide +kernel
  simp only [chkB58_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 33, r2, r3, r4, r5]) - hH (keyL [58, 33, r2, r3, r4, r5]) +
      hV (keyT [58, 33, r2, r3, r4, r5]) - hV (keyB [58, 33, r2, r3, r4, r5]) + FzF zq [58, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_33 :
    ∀ r2, r2 < 64 → allowed (code3 58 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 33, r2, r3, r4, r5]) - hH (keyL [58, 33, r2, r3, r4, r5]) +
      hV (keyT [58, 33, r2, r3, r4, r5]) - hV (keyB [58, 33, r2, r3, r4, r5]) + FzF zq [58, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_33 = true := by decide +kernel
  simp only [chkB58_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 34, r2, r3, r4, r5]) - hH (keyL [58, 34, r2, r3, r4, r5]) +
      hV (keyT [58, 34, r2, r3, r4, r5]) - hV (keyB [58, 34, r2, r3, r4, r5]) + FzF zq [58, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_34 :
    ∀ r2, r2 < 64 → allowed (code3 58 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 34, r2, r3, r4, r5]) - hH (keyL [58, 34, r2, r3, r4, r5]) +
      hV (keyT [58, 34, r2, r3, r4, r5]) - hV (keyB [58, 34, r2, r3, r4, r5]) + FzF zq [58, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_34 = true := by decide +kernel
  simp only [chkB58_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 35, r2, r3, r4, r5]) - hH (keyL [58, 35, r2, r3, r4, r5]) +
      hV (keyT [58, 35, r2, r3, r4, r5]) - hV (keyB [58, 35, r2, r3, r4, r5]) + FzF zq [58, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_35 :
    ∀ r2, r2 < 64 → allowed (code3 58 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 35, r2, r3, r4, r5]) - hH (keyL [58, 35, r2, r3, r4, r5]) +
      hV (keyT [58, 35, r2, r3, r4, r5]) - hV (keyB [58, 35, r2, r3, r4, r5]) + FzF zq [58, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_35 = true := by decide +kernel
  simp only [chkB58_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 36, r2, r3, r4, r5]) - hH (keyL [58, 36, r2, r3, r4, r5]) +
      hV (keyT [58, 36, r2, r3, r4, r5]) - hV (keyB [58, 36, r2, r3, r4, r5]) + FzF zq [58, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_36 :
    ∀ r2, r2 < 64 → allowed (code3 58 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 36, r2, r3, r4, r5]) - hH (keyL [58, 36, r2, r3, r4, r5]) +
      hV (keyT [58, 36, r2, r3, r4, r5]) - hV (keyB [58, 36, r2, r3, r4, r5]) + FzF zq [58, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_36 = true := by decide +kernel
  simp only [chkB58_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 37, r2, r3, r4, r5]) - hH (keyL [58, 37, r2, r3, r4, r5]) +
      hV (keyT [58, 37, r2, r3, r4, r5]) - hV (keyB [58, 37, r2, r3, r4, r5]) + FzF zq [58, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_37 :
    ∀ r2, r2 < 64 → allowed (code3 58 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 37, r2, r3, r4, r5]) - hH (keyL [58, 37, r2, r3, r4, r5]) +
      hV (keyT [58, 37, r2, r3, r4, r5]) - hV (keyB [58, 37, r2, r3, r4, r5]) + FzF zq [58, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_37 = true := by decide +kernel
  simp only [chkB58_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 38, r2, r3, r4, r5]) - hH (keyL [58, 38, r2, r3, r4, r5]) +
      hV (keyT [58, 38, r2, r3, r4, r5]) - hV (keyB [58, 38, r2, r3, r4, r5]) + FzF zq [58, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_38 :
    ∀ r2, r2 < 64 → allowed (code3 58 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 38, r2, r3, r4, r5]) - hH (keyL [58, 38, r2, r3, r4, r5]) +
      hV (keyT [58, 38, r2, r3, r4, r5]) - hV (keyB [58, 38, r2, r3, r4, r5]) + FzF zq [58, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_38 = true := by decide +kernel
  simp only [chkB58_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 39, r2, r3, r4, r5]) - hH (keyL [58, 39, r2, r3, r4, r5]) +
      hV (keyT [58, 39, r2, r3, r4, r5]) - hV (keyB [58, 39, r2, r3, r4, r5]) + FzF zq [58, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_39 :
    ∀ r2, r2 < 64 → allowed (code3 58 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 39, r2, r3, r4, r5]) - hH (keyL [58, 39, r2, r3, r4, r5]) +
      hV (keyT [58, 39, r2, r3, r4, r5]) - hV (keyB [58, 39, r2, r3, r4, r5]) + FzF zq [58, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_39 = true := by decide +kernel
  simp only [chkB58_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 40, r2, r3, r4, r5]) - hH (keyL [58, 40, r2, r3, r4, r5]) +
      hV (keyT [58, 40, r2, r3, r4, r5]) - hV (keyB [58, 40, r2, r3, r4, r5]) + FzF zq [58, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_40 :
    ∀ r2, r2 < 64 → allowed (code3 58 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 40, r2, r3, r4, r5]) - hH (keyL [58, 40, r2, r3, r4, r5]) +
      hV (keyT [58, 40, r2, r3, r4, r5]) - hV (keyB [58, 40, r2, r3, r4, r5]) + FzF zq [58, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_40 = true := by decide +kernel
  simp only [chkB58_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 41, r2, r3, r4, r5]) - hH (keyL [58, 41, r2, r3, r4, r5]) +
      hV (keyT [58, 41, r2, r3, r4, r5]) - hV (keyB [58, 41, r2, r3, r4, r5]) + FzF zq [58, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_41 :
    ∀ r2, r2 < 64 → allowed (code3 58 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 41, r2, r3, r4, r5]) - hH (keyL [58, 41, r2, r3, r4, r5]) +
      hV (keyT [58, 41, r2, r3, r4, r5]) - hV (keyB [58, 41, r2, r3, r4, r5]) + FzF zq [58, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_41 = true := by decide +kernel
  simp only [chkB58_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 42, r2, r3, r4, r5]) - hH (keyL [58, 42, r2, r3, r4, r5]) +
      hV (keyT [58, 42, r2, r3, r4, r5]) - hV (keyB [58, 42, r2, r3, r4, r5]) + FzF zq [58, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_42 :
    ∀ r2, r2 < 64 → allowed (code3 58 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 42, r2, r3, r4, r5]) - hH (keyL [58, 42, r2, r3, r4, r5]) +
      hV (keyT [58, 42, r2, r3, r4, r5]) - hV (keyB [58, 42, r2, r3, r4, r5]) + FzF zq [58, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_42 = true := by decide +kernel
  simp only [chkB58_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 43, r2, r3, r4, r5]) - hH (keyL [58, 43, r2, r3, r4, r5]) +
      hV (keyT [58, 43, r2, r3, r4, r5]) - hV (keyB [58, 43, r2, r3, r4, r5]) + FzF zq [58, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_43 :
    ∀ r2, r2 < 64 → allowed (code3 58 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 43, r2, r3, r4, r5]) - hH (keyL [58, 43, r2, r3, r4, r5]) +
      hV (keyT [58, 43, r2, r3, r4, r5]) - hV (keyB [58, 43, r2, r3, r4, r5]) + FzF zq [58, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_43 = true := by decide +kernel
  simp only [chkB58_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 44, r2, r3, r4, r5]) - hH (keyL [58, 44, r2, r3, r4, r5]) +
      hV (keyT [58, 44, r2, r3, r4, r5]) - hV (keyB [58, 44, r2, r3, r4, r5]) + FzF zq [58, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_44 :
    ∀ r2, r2 < 64 → allowed (code3 58 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 44, r2, r3, r4, r5]) - hH (keyL [58, 44, r2, r3, r4, r5]) +
      hV (keyT [58, 44, r2, r3, r4, r5]) - hV (keyB [58, 44, r2, r3, r4, r5]) + FzF zq [58, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_44 = true := by decide +kernel
  simp only [chkB58_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 45, r2, r3, r4, r5]) - hH (keyL [58, 45, r2, r3, r4, r5]) +
      hV (keyT [58, 45, r2, r3, r4, r5]) - hV (keyB [58, 45, r2, r3, r4, r5]) + FzF zq [58, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_45 :
    ∀ r2, r2 < 64 → allowed (code3 58 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 45, r2, r3, r4, r5]) - hH (keyL [58, 45, r2, r3, r4, r5]) +
      hV (keyT [58, 45, r2, r3, r4, r5]) - hV (keyB [58, 45, r2, r3, r4, r5]) + FzF zq [58, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_45 = true := by decide +kernel
  simp only [chkB58_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 46, r2, r3, r4, r5]) - hH (keyL [58, 46, r2, r3, r4, r5]) +
      hV (keyT [58, 46, r2, r3, r4, r5]) - hV (keyB [58, 46, r2, r3, r4, r5]) + FzF zq [58, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_46 :
    ∀ r2, r2 < 64 → allowed (code3 58 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 46, r2, r3, r4, r5]) - hH (keyL [58, 46, r2, r3, r4, r5]) +
      hV (keyT [58, 46, r2, r3, r4, r5]) - hV (keyB [58, 46, r2, r3, r4, r5]) + FzF zq [58, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_46 = true := by decide +kernel
  simp only [chkB58_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 47, r2, r3, r4, r5]) - hH (keyL [58, 47, r2, r3, r4, r5]) +
      hV (keyT [58, 47, r2, r3, r4, r5]) - hV (keyB [58, 47, r2, r3, r4, r5]) + FzF zq [58, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_47 :
    ∀ r2, r2 < 64 → allowed (code3 58 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 47, r2, r3, r4, r5]) - hH (keyL [58, 47, r2, r3, r4, r5]) +
      hV (keyT [58, 47, r2, r3, r4, r5]) - hV (keyB [58, 47, r2, r3, r4, r5]) + FzF zq [58, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_47 = true := by decide +kernel
  simp only [chkB58_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 48, r2, r3, r4, r5]) - hH (keyL [58, 48, r2, r3, r4, r5]) +
      hV (keyT [58, 48, r2, r3, r4, r5]) - hV (keyB [58, 48, r2, r3, r4, r5]) + FzF zq [58, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_48 :
    ∀ r2, r2 < 64 → allowed (code3 58 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 48, r2, r3, r4, r5]) - hH (keyL [58, 48, r2, r3, r4, r5]) +
      hV (keyT [58, 48, r2, r3, r4, r5]) - hV (keyB [58, 48, r2, r3, r4, r5]) + FzF zq [58, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_48 = true := by decide +kernel
  simp only [chkB58_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 49, r2, r3, r4, r5]) - hH (keyL [58, 49, r2, r3, r4, r5]) +
      hV (keyT [58, 49, r2, r3, r4, r5]) - hV (keyB [58, 49, r2, r3, r4, r5]) + FzF zq [58, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_49 :
    ∀ r2, r2 < 64 → allowed (code3 58 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 49, r2, r3, r4, r5]) - hH (keyL [58, 49, r2, r3, r4, r5]) +
      hV (keyT [58, 49, r2, r3, r4, r5]) - hV (keyB [58, 49, r2, r3, r4, r5]) + FzF zq [58, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_49 = true := by decide +kernel
  simp only [chkB58_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 50, r2, r3, r4, r5]) - hH (keyL [58, 50, r2, r3, r4, r5]) +
      hV (keyT [58, 50, r2, r3, r4, r5]) - hV (keyB [58, 50, r2, r3, r4, r5]) + FzF zq [58, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_50 :
    ∀ r2, r2 < 64 → allowed (code3 58 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 50, r2, r3, r4, r5]) - hH (keyL [58, 50, r2, r3, r4, r5]) +
      hV (keyT [58, 50, r2, r3, r4, r5]) - hV (keyB [58, 50, r2, r3, r4, r5]) + FzF zq [58, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_50 = true := by decide +kernel
  simp only [chkB58_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 51, r2, r3, r4, r5]) - hH (keyL [58, 51, r2, r3, r4, r5]) +
      hV (keyT [58, 51, r2, r3, r4, r5]) - hV (keyB [58, 51, r2, r3, r4, r5]) + FzF zq [58, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_51 :
    ∀ r2, r2 < 64 → allowed (code3 58 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 51, r2, r3, r4, r5]) - hH (keyL [58, 51, r2, r3, r4, r5]) +
      hV (keyT [58, 51, r2, r3, r4, r5]) - hV (keyB [58, 51, r2, r3, r4, r5]) + FzF zq [58, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_51 = true := by decide +kernel
  simp only [chkB58_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 52, r2, r3, r4, r5]) - hH (keyL [58, 52, r2, r3, r4, r5]) +
      hV (keyT [58, 52, r2, r3, r4, r5]) - hV (keyB [58, 52, r2, r3, r4, r5]) + FzF zq [58, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_52 :
    ∀ r2, r2 < 64 → allowed (code3 58 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 52, r2, r3, r4, r5]) - hH (keyL [58, 52, r2, r3, r4, r5]) +
      hV (keyT [58, 52, r2, r3, r4, r5]) - hV (keyB [58, 52, r2, r3, r4, r5]) + FzF zq [58, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_52 = true := by decide +kernel
  simp only [chkB58_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 53, r2, r3, r4, r5]) - hH (keyL [58, 53, r2, r3, r4, r5]) +
      hV (keyT [58, 53, r2, r3, r4, r5]) - hV (keyB [58, 53, r2, r3, r4, r5]) + FzF zq [58, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_53 :
    ∀ r2, r2 < 64 → allowed (code3 58 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 53, r2, r3, r4, r5]) - hH (keyL [58, 53, r2, r3, r4, r5]) +
      hV (keyT [58, 53, r2, r3, r4, r5]) - hV (keyB [58, 53, r2, r3, r4, r5]) + FzF zq [58, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_53 = true := by decide +kernel
  simp only [chkB58_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 54, r2, r3, r4, r5]) - hH (keyL [58, 54, r2, r3, r4, r5]) +
      hV (keyT [58, 54, r2, r3, r4, r5]) - hV (keyB [58, 54, r2, r3, r4, r5]) + FzF zq [58, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_54 :
    ∀ r2, r2 < 64 → allowed (code3 58 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 54, r2, r3, r4, r5]) - hH (keyL [58, 54, r2, r3, r4, r5]) +
      hV (keyT [58, 54, r2, r3, r4, r5]) - hV (keyB [58, 54, r2, r3, r4, r5]) + FzF zq [58, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_54 = true := by decide +kernel
  simp only [chkB58_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 55, r2, r3, r4, r5]) - hH (keyL [58, 55, r2, r3, r4, r5]) +
      hV (keyT [58, 55, r2, r3, r4, r5]) - hV (keyB [58, 55, r2, r3, r4, r5]) + FzF zq [58, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_55 :
    ∀ r2, r2 < 64 → allowed (code3 58 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 55, r2, r3, r4, r5]) - hH (keyL [58, 55, r2, r3, r4, r5]) +
      hV (keyT [58, 55, r2, r3, r4, r5]) - hV (keyB [58, 55, r2, r3, r4, r5]) + FzF zq [58, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_55 = true := by decide +kernel
  simp only [chkB58_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 56, r2, r3, r4, r5]) - hH (keyL [58, 56, r2, r3, r4, r5]) +
      hV (keyT [58, 56, r2, r3, r4, r5]) - hV (keyB [58, 56, r2, r3, r4, r5]) + FzF zq [58, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_56 :
    ∀ r2, r2 < 64 → allowed (code3 58 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 56, r2, r3, r4, r5]) - hH (keyL [58, 56, r2, r3, r4, r5]) +
      hV (keyT [58, 56, r2, r3, r4, r5]) - hV (keyB [58, 56, r2, r3, r4, r5]) + FzF zq [58, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_56 = true := by decide +kernel
  simp only [chkB58_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 57, r2, r3, r4, r5]) - hH (keyL [58, 57, r2, r3, r4, r5]) +
      hV (keyT [58, 57, r2, r3, r4, r5]) - hV (keyB [58, 57, r2, r3, r4, r5]) + FzF zq [58, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_57 :
    ∀ r2, r2 < 64 → allowed (code3 58 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 57, r2, r3, r4, r5]) - hH (keyL [58, 57, r2, r3, r4, r5]) +
      hV (keyT [58, 57, r2, r3, r4, r5]) - hV (keyB [58, 57, r2, r3, r4, r5]) + FzF zq [58, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_57 = true := by decide +kernel
  simp only [chkB58_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 58, r2, r3, r4, r5]) - hH (keyL [58, 58, r2, r3, r4, r5]) +
      hV (keyT [58, 58, r2, r3, r4, r5]) - hV (keyB [58, 58, r2, r3, r4, r5]) + FzF zq [58, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_58 :
    ∀ r2, r2 < 64 → allowed (code3 58 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 58, r2, r3, r4, r5]) - hH (keyL [58, 58, r2, r3, r4, r5]) +
      hV (keyT [58, 58, r2, r3, r4, r5]) - hV (keyB [58, 58, r2, r3, r4, r5]) + FzF zq [58, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_58 = true := by decide +kernel
  simp only [chkB58_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 59, r2, r3, r4, r5]) - hH (keyL [58, 59, r2, r3, r4, r5]) +
      hV (keyT [58, 59, r2, r3, r4, r5]) - hV (keyB [58, 59, r2, r3, r4, r5]) + FzF zq [58, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_59 :
    ∀ r2, r2 < 64 → allowed (code3 58 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 59, r2, r3, r4, r5]) - hH (keyL [58, 59, r2, r3, r4, r5]) +
      hV (keyT [58, 59, r2, r3, r4, r5]) - hV (keyB [58, 59, r2, r3, r4, r5]) + FzF zq [58, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_59 = true := by decide +kernel
  simp only [chkB58_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 60, r2, r3, r4, r5]) - hH (keyL [58, 60, r2, r3, r4, r5]) +
      hV (keyT [58, 60, r2, r3, r4, r5]) - hV (keyB [58, 60, r2, r3, r4, r5]) + FzF zq [58, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_60 :
    ∀ r2, r2 < 64 → allowed (code3 58 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 60, r2, r3, r4, r5]) - hH (keyL [58, 60, r2, r3, r4, r5]) +
      hV (keyT [58, 60, r2, r3, r4, r5]) - hV (keyB [58, 60, r2, r3, r4, r5]) + FzF zq [58, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_60 = true := by decide +kernel
  simp only [chkB58_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 61, r2, r3, r4, r5]) - hH (keyL [58, 61, r2, r3, r4, r5]) +
      hV (keyT [58, 61, r2, r3, r4, r5]) - hV (keyB [58, 61, r2, r3, r4, r5]) + FzF zq [58, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_61 :
    ∀ r2, r2 < 64 → allowed (code3 58 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 61, r2, r3, r4, r5]) - hH (keyL [58, 61, r2, r3, r4, r5]) +
      hV (keyT [58, 61, r2, r3, r4, r5]) - hV (keyB [58, 61, r2, r3, r4, r5]) + FzF zq [58, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_61 = true := by decide +kernel
  simp only [chkB58_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 62, r2, r3, r4, r5]) - hH (keyL [58, 62, r2, r3, r4, r5]) +
      hV (keyT [58, 62, r2, r3, r4, r5]) - hV (keyB [58, 62, r2, r3, r4, r5]) + FzF zq [58, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_62 :
    ∀ r2, r2 < 64 → allowed (code3 58 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 62, r2, r3, r4, r5]) - hH (keyL [58, 62, r2, r3, r4, r5]) +
      hV (keyT [58, 62, r2, r3, r4, r5]) - hV (keyB [58, 62, r2, r3, r4, r5]) + FzF zq [58, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_62 = true := by decide +kernel
  simp only [chkB58_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB58_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 58 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [58, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 63, r2, r3, r4, r5]) - hH (keyL [58, 63, r2, r3, r4, r5]) +
      hV (keyT [58, 63, r2, r3, r4, r5]) - hV (keyB [58, 63, r2, r3, r4, r5]) + FzF zq [58, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk58_63 :
    ∀ r2, r2 < 64 → allowed (code3 58 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, 63, r2, r3, r4, r5]) - hH (keyL [58, 63, r2, r3, r4, r5]) +
      hV (keyT [58, 63, r2, r3, r4, r5]) - hV (keyB [58, 63, r2, r3, r4, r5]) + FzF zq [58, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB58_63 = true := by decide +kernel
  simp only [chkB58_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 58 satisfies the certificate inequality. -/
theorem chk58 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 58 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [58, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [58, r1, r2, r3, r4, r5]) - hH (keyL [58, r1, r2, r3, r4, r5]) +
      hV (keyT [58, r1, r2, r3, r4, r5]) - hV (keyB [58, r1, r2, r3, r4, r5]) + FzF zq [58, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk58_0
  · exact chk58_1
  · exact chk58_2
  · exact chk58_3
  · exact chk58_4
  · exact chk58_5
  · exact chk58_6
  · exact chk58_7
  · exact chk58_8
  · exact chk58_9
  · exact chk58_10
  · exact chk58_11
  · exact chk58_12
  · exact chk58_13
  · exact chk58_14
  · exact chk58_15
  · exact chk58_16
  · exact chk58_17
  · exact chk58_18
  · exact chk58_19
  · exact chk58_20
  · exact chk58_21
  · exact chk58_22
  · exact chk58_23
  · exact chk58_24
  · exact chk58_25
  · exact chk58_26
  · exact chk58_27
  · exact chk58_28
  · exact chk58_29
  · exact chk58_30
  · exact chk58_31
  · exact chk58_32
  · exact chk58_33
  · exact chk58_34
  · exact chk58_35
  · exact chk58_36
  · exact chk58_37
  · exact chk58_38
  · exact chk58_39
  · exact chk58_40
  · exact chk58_41
  · exact chk58_42
  · exact chk58_43
  · exact chk58_44
  · exact chk58_45
  · exact chk58_46
  · exact chk58_47
  · exact chk58_48
  · exact chk58_49
  · exact chk58_50
  · exact chk58_51
  · exact chk58_52
  · exact chk58_53
  · exact chk58_54
  · exact chk58_55
  · exact chk58_56
  · exact chk58_57
  · exact chk58_58
  · exact chk58_59
  · exact chk58_60
  · exact chk58_61
  · exact chk58_62
  · exact chk58_63

end ThinCoupled.Proto6
