import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB24_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 0, r2, r3, r4, r5]) - hH (keyL [24, 0, r2, r3, r4, r5]) +
      hV (keyT [24, 0, r2, r3, r4, r5]) - hV (keyB [24, 0, r2, r3, r4, r5]) + FzF zq [24, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_0 :
    ∀ r2, r2 < 64 → allowed (code3 24 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 0, r2, r3, r4, r5]) - hH (keyL [24, 0, r2, r3, r4, r5]) +
      hV (keyT [24, 0, r2, r3, r4, r5]) - hV (keyB [24, 0, r2, r3, r4, r5]) + FzF zq [24, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_0 = true := by decide +kernel
  simp only [chkB24_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 1, r2, r3, r4, r5]) - hH (keyL [24, 1, r2, r3, r4, r5]) +
      hV (keyT [24, 1, r2, r3, r4, r5]) - hV (keyB [24, 1, r2, r3, r4, r5]) + FzF zq [24, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_1 :
    ∀ r2, r2 < 64 → allowed (code3 24 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 1, r2, r3, r4, r5]) - hH (keyL [24, 1, r2, r3, r4, r5]) +
      hV (keyT [24, 1, r2, r3, r4, r5]) - hV (keyB [24, 1, r2, r3, r4, r5]) + FzF zq [24, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_1 = true := by decide +kernel
  simp only [chkB24_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 2, r2, r3, r4, r5]) - hH (keyL [24, 2, r2, r3, r4, r5]) +
      hV (keyT [24, 2, r2, r3, r4, r5]) - hV (keyB [24, 2, r2, r3, r4, r5]) + FzF zq [24, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_2 :
    ∀ r2, r2 < 64 → allowed (code3 24 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 2, r2, r3, r4, r5]) - hH (keyL [24, 2, r2, r3, r4, r5]) +
      hV (keyT [24, 2, r2, r3, r4, r5]) - hV (keyB [24, 2, r2, r3, r4, r5]) + FzF zq [24, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_2 = true := by decide +kernel
  simp only [chkB24_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 3, r2, r3, r4, r5]) - hH (keyL [24, 3, r2, r3, r4, r5]) +
      hV (keyT [24, 3, r2, r3, r4, r5]) - hV (keyB [24, 3, r2, r3, r4, r5]) + FzF zq [24, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_3 :
    ∀ r2, r2 < 64 → allowed (code3 24 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 3, r2, r3, r4, r5]) - hH (keyL [24, 3, r2, r3, r4, r5]) +
      hV (keyT [24, 3, r2, r3, r4, r5]) - hV (keyB [24, 3, r2, r3, r4, r5]) + FzF zq [24, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_3 = true := by decide +kernel
  simp only [chkB24_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 4, r2, r3, r4, r5]) - hH (keyL [24, 4, r2, r3, r4, r5]) +
      hV (keyT [24, 4, r2, r3, r4, r5]) - hV (keyB [24, 4, r2, r3, r4, r5]) + FzF zq [24, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_4 :
    ∀ r2, r2 < 64 → allowed (code3 24 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 4, r2, r3, r4, r5]) - hH (keyL [24, 4, r2, r3, r4, r5]) +
      hV (keyT [24, 4, r2, r3, r4, r5]) - hV (keyB [24, 4, r2, r3, r4, r5]) + FzF zq [24, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_4 = true := by decide +kernel
  simp only [chkB24_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 5, r2, r3, r4, r5]) - hH (keyL [24, 5, r2, r3, r4, r5]) +
      hV (keyT [24, 5, r2, r3, r4, r5]) - hV (keyB [24, 5, r2, r3, r4, r5]) + FzF zq [24, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_5 :
    ∀ r2, r2 < 64 → allowed (code3 24 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 5, r2, r3, r4, r5]) - hH (keyL [24, 5, r2, r3, r4, r5]) +
      hV (keyT [24, 5, r2, r3, r4, r5]) - hV (keyB [24, 5, r2, r3, r4, r5]) + FzF zq [24, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_5 = true := by decide +kernel
  simp only [chkB24_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 6, r2, r3, r4, r5]) - hH (keyL [24, 6, r2, r3, r4, r5]) +
      hV (keyT [24, 6, r2, r3, r4, r5]) - hV (keyB [24, 6, r2, r3, r4, r5]) + FzF zq [24, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_6 :
    ∀ r2, r2 < 64 → allowed (code3 24 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 6, r2, r3, r4, r5]) - hH (keyL [24, 6, r2, r3, r4, r5]) +
      hV (keyT [24, 6, r2, r3, r4, r5]) - hV (keyB [24, 6, r2, r3, r4, r5]) + FzF zq [24, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_6 = true := by decide +kernel
  simp only [chkB24_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 7, r2, r3, r4, r5]) - hH (keyL [24, 7, r2, r3, r4, r5]) +
      hV (keyT [24, 7, r2, r3, r4, r5]) - hV (keyB [24, 7, r2, r3, r4, r5]) + FzF zq [24, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_7 :
    ∀ r2, r2 < 64 → allowed (code3 24 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 7, r2, r3, r4, r5]) - hH (keyL [24, 7, r2, r3, r4, r5]) +
      hV (keyT [24, 7, r2, r3, r4, r5]) - hV (keyB [24, 7, r2, r3, r4, r5]) + FzF zq [24, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_7 = true := by decide +kernel
  simp only [chkB24_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 8, r2, r3, r4, r5]) - hH (keyL [24, 8, r2, r3, r4, r5]) +
      hV (keyT [24, 8, r2, r3, r4, r5]) - hV (keyB [24, 8, r2, r3, r4, r5]) + FzF zq [24, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_8 :
    ∀ r2, r2 < 64 → allowed (code3 24 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 8, r2, r3, r4, r5]) - hH (keyL [24, 8, r2, r3, r4, r5]) +
      hV (keyT [24, 8, r2, r3, r4, r5]) - hV (keyB [24, 8, r2, r3, r4, r5]) + FzF zq [24, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_8 = true := by decide +kernel
  simp only [chkB24_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 9, r2, r3, r4, r5]) - hH (keyL [24, 9, r2, r3, r4, r5]) +
      hV (keyT [24, 9, r2, r3, r4, r5]) - hV (keyB [24, 9, r2, r3, r4, r5]) + FzF zq [24, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_9 :
    ∀ r2, r2 < 64 → allowed (code3 24 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 9, r2, r3, r4, r5]) - hH (keyL [24, 9, r2, r3, r4, r5]) +
      hV (keyT [24, 9, r2, r3, r4, r5]) - hV (keyB [24, 9, r2, r3, r4, r5]) + FzF zq [24, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_9 = true := by decide +kernel
  simp only [chkB24_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 10, r2, r3, r4, r5]) - hH (keyL [24, 10, r2, r3, r4, r5]) +
      hV (keyT [24, 10, r2, r3, r4, r5]) - hV (keyB [24, 10, r2, r3, r4, r5]) + FzF zq [24, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_10 :
    ∀ r2, r2 < 64 → allowed (code3 24 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 10, r2, r3, r4, r5]) - hH (keyL [24, 10, r2, r3, r4, r5]) +
      hV (keyT [24, 10, r2, r3, r4, r5]) - hV (keyB [24, 10, r2, r3, r4, r5]) + FzF zq [24, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_10 = true := by decide +kernel
  simp only [chkB24_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 11, r2, r3, r4, r5]) - hH (keyL [24, 11, r2, r3, r4, r5]) +
      hV (keyT [24, 11, r2, r3, r4, r5]) - hV (keyB [24, 11, r2, r3, r4, r5]) + FzF zq [24, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_11 :
    ∀ r2, r2 < 64 → allowed (code3 24 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 11, r2, r3, r4, r5]) - hH (keyL [24, 11, r2, r3, r4, r5]) +
      hV (keyT [24, 11, r2, r3, r4, r5]) - hV (keyB [24, 11, r2, r3, r4, r5]) + FzF zq [24, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_11 = true := by decide +kernel
  simp only [chkB24_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 12, r2, r3, r4, r5]) - hH (keyL [24, 12, r2, r3, r4, r5]) +
      hV (keyT [24, 12, r2, r3, r4, r5]) - hV (keyB [24, 12, r2, r3, r4, r5]) + FzF zq [24, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_12 :
    ∀ r2, r2 < 64 → allowed (code3 24 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 12, r2, r3, r4, r5]) - hH (keyL [24, 12, r2, r3, r4, r5]) +
      hV (keyT [24, 12, r2, r3, r4, r5]) - hV (keyB [24, 12, r2, r3, r4, r5]) + FzF zq [24, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_12 = true := by decide +kernel
  simp only [chkB24_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 13, r2, r3, r4, r5]) - hH (keyL [24, 13, r2, r3, r4, r5]) +
      hV (keyT [24, 13, r2, r3, r4, r5]) - hV (keyB [24, 13, r2, r3, r4, r5]) + FzF zq [24, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_13 :
    ∀ r2, r2 < 64 → allowed (code3 24 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 13, r2, r3, r4, r5]) - hH (keyL [24, 13, r2, r3, r4, r5]) +
      hV (keyT [24, 13, r2, r3, r4, r5]) - hV (keyB [24, 13, r2, r3, r4, r5]) + FzF zq [24, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_13 = true := by decide +kernel
  simp only [chkB24_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 14, r2, r3, r4, r5]) - hH (keyL [24, 14, r2, r3, r4, r5]) +
      hV (keyT [24, 14, r2, r3, r4, r5]) - hV (keyB [24, 14, r2, r3, r4, r5]) + FzF zq [24, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_14 :
    ∀ r2, r2 < 64 → allowed (code3 24 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 14, r2, r3, r4, r5]) - hH (keyL [24, 14, r2, r3, r4, r5]) +
      hV (keyT [24, 14, r2, r3, r4, r5]) - hV (keyB [24, 14, r2, r3, r4, r5]) + FzF zq [24, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_14 = true := by decide +kernel
  simp only [chkB24_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 15, r2, r3, r4, r5]) - hH (keyL [24, 15, r2, r3, r4, r5]) +
      hV (keyT [24, 15, r2, r3, r4, r5]) - hV (keyB [24, 15, r2, r3, r4, r5]) + FzF zq [24, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_15 :
    ∀ r2, r2 < 64 → allowed (code3 24 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 15, r2, r3, r4, r5]) - hH (keyL [24, 15, r2, r3, r4, r5]) +
      hV (keyT [24, 15, r2, r3, r4, r5]) - hV (keyB [24, 15, r2, r3, r4, r5]) + FzF zq [24, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_15 = true := by decide +kernel
  simp only [chkB24_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 16, r2, r3, r4, r5]) - hH (keyL [24, 16, r2, r3, r4, r5]) +
      hV (keyT [24, 16, r2, r3, r4, r5]) - hV (keyB [24, 16, r2, r3, r4, r5]) + FzF zq [24, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_16 :
    ∀ r2, r2 < 64 → allowed (code3 24 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 16, r2, r3, r4, r5]) - hH (keyL [24, 16, r2, r3, r4, r5]) +
      hV (keyT [24, 16, r2, r3, r4, r5]) - hV (keyB [24, 16, r2, r3, r4, r5]) + FzF zq [24, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_16 = true := by decide +kernel
  simp only [chkB24_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 17, r2, r3, r4, r5]) - hH (keyL [24, 17, r2, r3, r4, r5]) +
      hV (keyT [24, 17, r2, r3, r4, r5]) - hV (keyB [24, 17, r2, r3, r4, r5]) + FzF zq [24, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_17 :
    ∀ r2, r2 < 64 → allowed (code3 24 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 17, r2, r3, r4, r5]) - hH (keyL [24, 17, r2, r3, r4, r5]) +
      hV (keyT [24, 17, r2, r3, r4, r5]) - hV (keyB [24, 17, r2, r3, r4, r5]) + FzF zq [24, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_17 = true := by decide +kernel
  simp only [chkB24_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 18, r2, r3, r4, r5]) - hH (keyL [24, 18, r2, r3, r4, r5]) +
      hV (keyT [24, 18, r2, r3, r4, r5]) - hV (keyB [24, 18, r2, r3, r4, r5]) + FzF zq [24, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_18 :
    ∀ r2, r2 < 64 → allowed (code3 24 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 18, r2, r3, r4, r5]) - hH (keyL [24, 18, r2, r3, r4, r5]) +
      hV (keyT [24, 18, r2, r3, r4, r5]) - hV (keyB [24, 18, r2, r3, r4, r5]) + FzF zq [24, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_18 = true := by decide +kernel
  simp only [chkB24_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 19, r2, r3, r4, r5]) - hH (keyL [24, 19, r2, r3, r4, r5]) +
      hV (keyT [24, 19, r2, r3, r4, r5]) - hV (keyB [24, 19, r2, r3, r4, r5]) + FzF zq [24, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_19 :
    ∀ r2, r2 < 64 → allowed (code3 24 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 19, r2, r3, r4, r5]) - hH (keyL [24, 19, r2, r3, r4, r5]) +
      hV (keyT [24, 19, r2, r3, r4, r5]) - hV (keyB [24, 19, r2, r3, r4, r5]) + FzF zq [24, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_19 = true := by decide +kernel
  simp only [chkB24_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 20, r2, r3, r4, r5]) - hH (keyL [24, 20, r2, r3, r4, r5]) +
      hV (keyT [24, 20, r2, r3, r4, r5]) - hV (keyB [24, 20, r2, r3, r4, r5]) + FzF zq [24, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_20 :
    ∀ r2, r2 < 64 → allowed (code3 24 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 20, r2, r3, r4, r5]) - hH (keyL [24, 20, r2, r3, r4, r5]) +
      hV (keyT [24, 20, r2, r3, r4, r5]) - hV (keyB [24, 20, r2, r3, r4, r5]) + FzF zq [24, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_20 = true := by decide +kernel
  simp only [chkB24_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 21, r2, r3, r4, r5]) - hH (keyL [24, 21, r2, r3, r4, r5]) +
      hV (keyT [24, 21, r2, r3, r4, r5]) - hV (keyB [24, 21, r2, r3, r4, r5]) + FzF zq [24, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_21 :
    ∀ r2, r2 < 64 → allowed (code3 24 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 21, r2, r3, r4, r5]) - hH (keyL [24, 21, r2, r3, r4, r5]) +
      hV (keyT [24, 21, r2, r3, r4, r5]) - hV (keyB [24, 21, r2, r3, r4, r5]) + FzF zq [24, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_21 = true := by decide +kernel
  simp only [chkB24_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 22, r2, r3, r4, r5]) - hH (keyL [24, 22, r2, r3, r4, r5]) +
      hV (keyT [24, 22, r2, r3, r4, r5]) - hV (keyB [24, 22, r2, r3, r4, r5]) + FzF zq [24, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_22 :
    ∀ r2, r2 < 64 → allowed (code3 24 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 22, r2, r3, r4, r5]) - hH (keyL [24, 22, r2, r3, r4, r5]) +
      hV (keyT [24, 22, r2, r3, r4, r5]) - hV (keyB [24, 22, r2, r3, r4, r5]) + FzF zq [24, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_22 = true := by decide +kernel
  simp only [chkB24_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 23, r2, r3, r4, r5]) - hH (keyL [24, 23, r2, r3, r4, r5]) +
      hV (keyT [24, 23, r2, r3, r4, r5]) - hV (keyB [24, 23, r2, r3, r4, r5]) + FzF zq [24, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_23 :
    ∀ r2, r2 < 64 → allowed (code3 24 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 23, r2, r3, r4, r5]) - hH (keyL [24, 23, r2, r3, r4, r5]) +
      hV (keyT [24, 23, r2, r3, r4, r5]) - hV (keyB [24, 23, r2, r3, r4, r5]) + FzF zq [24, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_23 = true := by decide +kernel
  simp only [chkB24_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 24, r2, r3, r4, r5]) - hH (keyL [24, 24, r2, r3, r4, r5]) +
      hV (keyT [24, 24, r2, r3, r4, r5]) - hV (keyB [24, 24, r2, r3, r4, r5]) + FzF zq [24, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_24 :
    ∀ r2, r2 < 64 → allowed (code3 24 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 24, r2, r3, r4, r5]) - hH (keyL [24, 24, r2, r3, r4, r5]) +
      hV (keyT [24, 24, r2, r3, r4, r5]) - hV (keyB [24, 24, r2, r3, r4, r5]) + FzF zq [24, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_24 = true := by decide +kernel
  simp only [chkB24_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 25, r2, r3, r4, r5]) - hH (keyL [24, 25, r2, r3, r4, r5]) +
      hV (keyT [24, 25, r2, r3, r4, r5]) - hV (keyB [24, 25, r2, r3, r4, r5]) + FzF zq [24, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_25 :
    ∀ r2, r2 < 64 → allowed (code3 24 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 25, r2, r3, r4, r5]) - hH (keyL [24, 25, r2, r3, r4, r5]) +
      hV (keyT [24, 25, r2, r3, r4, r5]) - hV (keyB [24, 25, r2, r3, r4, r5]) + FzF zq [24, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_25 = true := by decide +kernel
  simp only [chkB24_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 26, r2, r3, r4, r5]) - hH (keyL [24, 26, r2, r3, r4, r5]) +
      hV (keyT [24, 26, r2, r3, r4, r5]) - hV (keyB [24, 26, r2, r3, r4, r5]) + FzF zq [24, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_26 :
    ∀ r2, r2 < 64 → allowed (code3 24 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 26, r2, r3, r4, r5]) - hH (keyL [24, 26, r2, r3, r4, r5]) +
      hV (keyT [24, 26, r2, r3, r4, r5]) - hV (keyB [24, 26, r2, r3, r4, r5]) + FzF zq [24, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_26 = true := by decide +kernel
  simp only [chkB24_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 27, r2, r3, r4, r5]) - hH (keyL [24, 27, r2, r3, r4, r5]) +
      hV (keyT [24, 27, r2, r3, r4, r5]) - hV (keyB [24, 27, r2, r3, r4, r5]) + FzF zq [24, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_27 :
    ∀ r2, r2 < 64 → allowed (code3 24 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 27, r2, r3, r4, r5]) - hH (keyL [24, 27, r2, r3, r4, r5]) +
      hV (keyT [24, 27, r2, r3, r4, r5]) - hV (keyB [24, 27, r2, r3, r4, r5]) + FzF zq [24, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_27 = true := by decide +kernel
  simp only [chkB24_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 28, r2, r3, r4, r5]) - hH (keyL [24, 28, r2, r3, r4, r5]) +
      hV (keyT [24, 28, r2, r3, r4, r5]) - hV (keyB [24, 28, r2, r3, r4, r5]) + FzF zq [24, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_28 :
    ∀ r2, r2 < 64 → allowed (code3 24 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 28, r2, r3, r4, r5]) - hH (keyL [24, 28, r2, r3, r4, r5]) +
      hV (keyT [24, 28, r2, r3, r4, r5]) - hV (keyB [24, 28, r2, r3, r4, r5]) + FzF zq [24, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_28 = true := by decide +kernel
  simp only [chkB24_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 29, r2, r3, r4, r5]) - hH (keyL [24, 29, r2, r3, r4, r5]) +
      hV (keyT [24, 29, r2, r3, r4, r5]) - hV (keyB [24, 29, r2, r3, r4, r5]) + FzF zq [24, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_29 :
    ∀ r2, r2 < 64 → allowed (code3 24 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 29, r2, r3, r4, r5]) - hH (keyL [24, 29, r2, r3, r4, r5]) +
      hV (keyT [24, 29, r2, r3, r4, r5]) - hV (keyB [24, 29, r2, r3, r4, r5]) + FzF zq [24, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_29 = true := by decide +kernel
  simp only [chkB24_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 30, r2, r3, r4, r5]) - hH (keyL [24, 30, r2, r3, r4, r5]) +
      hV (keyT [24, 30, r2, r3, r4, r5]) - hV (keyB [24, 30, r2, r3, r4, r5]) + FzF zq [24, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_30 :
    ∀ r2, r2 < 64 → allowed (code3 24 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 30, r2, r3, r4, r5]) - hH (keyL [24, 30, r2, r3, r4, r5]) +
      hV (keyT [24, 30, r2, r3, r4, r5]) - hV (keyB [24, 30, r2, r3, r4, r5]) + FzF zq [24, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_30 = true := by decide +kernel
  simp only [chkB24_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 31, r2, r3, r4, r5]) - hH (keyL [24, 31, r2, r3, r4, r5]) +
      hV (keyT [24, 31, r2, r3, r4, r5]) - hV (keyB [24, 31, r2, r3, r4, r5]) + FzF zq [24, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_31 :
    ∀ r2, r2 < 64 → allowed (code3 24 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 31, r2, r3, r4, r5]) - hH (keyL [24, 31, r2, r3, r4, r5]) +
      hV (keyT [24, 31, r2, r3, r4, r5]) - hV (keyB [24, 31, r2, r3, r4, r5]) + FzF zq [24, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_31 = true := by decide +kernel
  simp only [chkB24_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 32, r2, r3, r4, r5]) - hH (keyL [24, 32, r2, r3, r4, r5]) +
      hV (keyT [24, 32, r2, r3, r4, r5]) - hV (keyB [24, 32, r2, r3, r4, r5]) + FzF zq [24, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_32 :
    ∀ r2, r2 < 64 → allowed (code3 24 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 32, r2, r3, r4, r5]) - hH (keyL [24, 32, r2, r3, r4, r5]) +
      hV (keyT [24, 32, r2, r3, r4, r5]) - hV (keyB [24, 32, r2, r3, r4, r5]) + FzF zq [24, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_32 = true := by decide +kernel
  simp only [chkB24_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 33, r2, r3, r4, r5]) - hH (keyL [24, 33, r2, r3, r4, r5]) +
      hV (keyT [24, 33, r2, r3, r4, r5]) - hV (keyB [24, 33, r2, r3, r4, r5]) + FzF zq [24, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_33 :
    ∀ r2, r2 < 64 → allowed (code3 24 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 33, r2, r3, r4, r5]) - hH (keyL [24, 33, r2, r3, r4, r5]) +
      hV (keyT [24, 33, r2, r3, r4, r5]) - hV (keyB [24, 33, r2, r3, r4, r5]) + FzF zq [24, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_33 = true := by decide +kernel
  simp only [chkB24_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 34, r2, r3, r4, r5]) - hH (keyL [24, 34, r2, r3, r4, r5]) +
      hV (keyT [24, 34, r2, r3, r4, r5]) - hV (keyB [24, 34, r2, r3, r4, r5]) + FzF zq [24, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_34 :
    ∀ r2, r2 < 64 → allowed (code3 24 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 34, r2, r3, r4, r5]) - hH (keyL [24, 34, r2, r3, r4, r5]) +
      hV (keyT [24, 34, r2, r3, r4, r5]) - hV (keyB [24, 34, r2, r3, r4, r5]) + FzF zq [24, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_34 = true := by decide +kernel
  simp only [chkB24_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 35, r2, r3, r4, r5]) - hH (keyL [24, 35, r2, r3, r4, r5]) +
      hV (keyT [24, 35, r2, r3, r4, r5]) - hV (keyB [24, 35, r2, r3, r4, r5]) + FzF zq [24, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_35 :
    ∀ r2, r2 < 64 → allowed (code3 24 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 35, r2, r3, r4, r5]) - hH (keyL [24, 35, r2, r3, r4, r5]) +
      hV (keyT [24, 35, r2, r3, r4, r5]) - hV (keyB [24, 35, r2, r3, r4, r5]) + FzF zq [24, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_35 = true := by decide +kernel
  simp only [chkB24_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 36, r2, r3, r4, r5]) - hH (keyL [24, 36, r2, r3, r4, r5]) +
      hV (keyT [24, 36, r2, r3, r4, r5]) - hV (keyB [24, 36, r2, r3, r4, r5]) + FzF zq [24, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_36 :
    ∀ r2, r2 < 64 → allowed (code3 24 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 36, r2, r3, r4, r5]) - hH (keyL [24, 36, r2, r3, r4, r5]) +
      hV (keyT [24, 36, r2, r3, r4, r5]) - hV (keyB [24, 36, r2, r3, r4, r5]) + FzF zq [24, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_36 = true := by decide +kernel
  simp only [chkB24_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 37, r2, r3, r4, r5]) - hH (keyL [24, 37, r2, r3, r4, r5]) +
      hV (keyT [24, 37, r2, r3, r4, r5]) - hV (keyB [24, 37, r2, r3, r4, r5]) + FzF zq [24, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_37 :
    ∀ r2, r2 < 64 → allowed (code3 24 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 37, r2, r3, r4, r5]) - hH (keyL [24, 37, r2, r3, r4, r5]) +
      hV (keyT [24, 37, r2, r3, r4, r5]) - hV (keyB [24, 37, r2, r3, r4, r5]) + FzF zq [24, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_37 = true := by decide +kernel
  simp only [chkB24_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 38, r2, r3, r4, r5]) - hH (keyL [24, 38, r2, r3, r4, r5]) +
      hV (keyT [24, 38, r2, r3, r4, r5]) - hV (keyB [24, 38, r2, r3, r4, r5]) + FzF zq [24, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_38 :
    ∀ r2, r2 < 64 → allowed (code3 24 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 38, r2, r3, r4, r5]) - hH (keyL [24, 38, r2, r3, r4, r5]) +
      hV (keyT [24, 38, r2, r3, r4, r5]) - hV (keyB [24, 38, r2, r3, r4, r5]) + FzF zq [24, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_38 = true := by decide +kernel
  simp only [chkB24_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 39, r2, r3, r4, r5]) - hH (keyL [24, 39, r2, r3, r4, r5]) +
      hV (keyT [24, 39, r2, r3, r4, r5]) - hV (keyB [24, 39, r2, r3, r4, r5]) + FzF zq [24, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_39 :
    ∀ r2, r2 < 64 → allowed (code3 24 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 39, r2, r3, r4, r5]) - hH (keyL [24, 39, r2, r3, r4, r5]) +
      hV (keyT [24, 39, r2, r3, r4, r5]) - hV (keyB [24, 39, r2, r3, r4, r5]) + FzF zq [24, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_39 = true := by decide +kernel
  simp only [chkB24_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 40, r2, r3, r4, r5]) - hH (keyL [24, 40, r2, r3, r4, r5]) +
      hV (keyT [24, 40, r2, r3, r4, r5]) - hV (keyB [24, 40, r2, r3, r4, r5]) + FzF zq [24, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_40 :
    ∀ r2, r2 < 64 → allowed (code3 24 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 40, r2, r3, r4, r5]) - hH (keyL [24, 40, r2, r3, r4, r5]) +
      hV (keyT [24, 40, r2, r3, r4, r5]) - hV (keyB [24, 40, r2, r3, r4, r5]) + FzF zq [24, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_40 = true := by decide +kernel
  simp only [chkB24_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 41, r2, r3, r4, r5]) - hH (keyL [24, 41, r2, r3, r4, r5]) +
      hV (keyT [24, 41, r2, r3, r4, r5]) - hV (keyB [24, 41, r2, r3, r4, r5]) + FzF zq [24, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_41 :
    ∀ r2, r2 < 64 → allowed (code3 24 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 41, r2, r3, r4, r5]) - hH (keyL [24, 41, r2, r3, r4, r5]) +
      hV (keyT [24, 41, r2, r3, r4, r5]) - hV (keyB [24, 41, r2, r3, r4, r5]) + FzF zq [24, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_41 = true := by decide +kernel
  simp only [chkB24_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 42, r2, r3, r4, r5]) - hH (keyL [24, 42, r2, r3, r4, r5]) +
      hV (keyT [24, 42, r2, r3, r4, r5]) - hV (keyB [24, 42, r2, r3, r4, r5]) + FzF zq [24, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_42 :
    ∀ r2, r2 < 64 → allowed (code3 24 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 42, r2, r3, r4, r5]) - hH (keyL [24, 42, r2, r3, r4, r5]) +
      hV (keyT [24, 42, r2, r3, r4, r5]) - hV (keyB [24, 42, r2, r3, r4, r5]) + FzF zq [24, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_42 = true := by decide +kernel
  simp only [chkB24_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 43, r2, r3, r4, r5]) - hH (keyL [24, 43, r2, r3, r4, r5]) +
      hV (keyT [24, 43, r2, r3, r4, r5]) - hV (keyB [24, 43, r2, r3, r4, r5]) + FzF zq [24, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_43 :
    ∀ r2, r2 < 64 → allowed (code3 24 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 43, r2, r3, r4, r5]) - hH (keyL [24, 43, r2, r3, r4, r5]) +
      hV (keyT [24, 43, r2, r3, r4, r5]) - hV (keyB [24, 43, r2, r3, r4, r5]) + FzF zq [24, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_43 = true := by decide +kernel
  simp only [chkB24_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 44, r2, r3, r4, r5]) - hH (keyL [24, 44, r2, r3, r4, r5]) +
      hV (keyT [24, 44, r2, r3, r4, r5]) - hV (keyB [24, 44, r2, r3, r4, r5]) + FzF zq [24, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_44 :
    ∀ r2, r2 < 64 → allowed (code3 24 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 44, r2, r3, r4, r5]) - hH (keyL [24, 44, r2, r3, r4, r5]) +
      hV (keyT [24, 44, r2, r3, r4, r5]) - hV (keyB [24, 44, r2, r3, r4, r5]) + FzF zq [24, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_44 = true := by decide +kernel
  simp only [chkB24_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 45, r2, r3, r4, r5]) - hH (keyL [24, 45, r2, r3, r4, r5]) +
      hV (keyT [24, 45, r2, r3, r4, r5]) - hV (keyB [24, 45, r2, r3, r4, r5]) + FzF zq [24, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_45 :
    ∀ r2, r2 < 64 → allowed (code3 24 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 45, r2, r3, r4, r5]) - hH (keyL [24, 45, r2, r3, r4, r5]) +
      hV (keyT [24, 45, r2, r3, r4, r5]) - hV (keyB [24, 45, r2, r3, r4, r5]) + FzF zq [24, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_45 = true := by decide +kernel
  simp only [chkB24_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 46, r2, r3, r4, r5]) - hH (keyL [24, 46, r2, r3, r4, r5]) +
      hV (keyT [24, 46, r2, r3, r4, r5]) - hV (keyB [24, 46, r2, r3, r4, r5]) + FzF zq [24, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_46 :
    ∀ r2, r2 < 64 → allowed (code3 24 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 46, r2, r3, r4, r5]) - hH (keyL [24, 46, r2, r3, r4, r5]) +
      hV (keyT [24, 46, r2, r3, r4, r5]) - hV (keyB [24, 46, r2, r3, r4, r5]) + FzF zq [24, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_46 = true := by decide +kernel
  simp only [chkB24_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 47, r2, r3, r4, r5]) - hH (keyL [24, 47, r2, r3, r4, r5]) +
      hV (keyT [24, 47, r2, r3, r4, r5]) - hV (keyB [24, 47, r2, r3, r4, r5]) + FzF zq [24, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_47 :
    ∀ r2, r2 < 64 → allowed (code3 24 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 47, r2, r3, r4, r5]) - hH (keyL [24, 47, r2, r3, r4, r5]) +
      hV (keyT [24, 47, r2, r3, r4, r5]) - hV (keyB [24, 47, r2, r3, r4, r5]) + FzF zq [24, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_47 = true := by decide +kernel
  simp only [chkB24_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 48, r2, r3, r4, r5]) - hH (keyL [24, 48, r2, r3, r4, r5]) +
      hV (keyT [24, 48, r2, r3, r4, r5]) - hV (keyB [24, 48, r2, r3, r4, r5]) + FzF zq [24, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_48 :
    ∀ r2, r2 < 64 → allowed (code3 24 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 48, r2, r3, r4, r5]) - hH (keyL [24, 48, r2, r3, r4, r5]) +
      hV (keyT [24, 48, r2, r3, r4, r5]) - hV (keyB [24, 48, r2, r3, r4, r5]) + FzF zq [24, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_48 = true := by decide +kernel
  simp only [chkB24_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 49, r2, r3, r4, r5]) - hH (keyL [24, 49, r2, r3, r4, r5]) +
      hV (keyT [24, 49, r2, r3, r4, r5]) - hV (keyB [24, 49, r2, r3, r4, r5]) + FzF zq [24, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_49 :
    ∀ r2, r2 < 64 → allowed (code3 24 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 49, r2, r3, r4, r5]) - hH (keyL [24, 49, r2, r3, r4, r5]) +
      hV (keyT [24, 49, r2, r3, r4, r5]) - hV (keyB [24, 49, r2, r3, r4, r5]) + FzF zq [24, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_49 = true := by decide +kernel
  simp only [chkB24_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 50, r2, r3, r4, r5]) - hH (keyL [24, 50, r2, r3, r4, r5]) +
      hV (keyT [24, 50, r2, r3, r4, r5]) - hV (keyB [24, 50, r2, r3, r4, r5]) + FzF zq [24, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_50 :
    ∀ r2, r2 < 64 → allowed (code3 24 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 50, r2, r3, r4, r5]) - hH (keyL [24, 50, r2, r3, r4, r5]) +
      hV (keyT [24, 50, r2, r3, r4, r5]) - hV (keyB [24, 50, r2, r3, r4, r5]) + FzF zq [24, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_50 = true := by decide +kernel
  simp only [chkB24_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 51, r2, r3, r4, r5]) - hH (keyL [24, 51, r2, r3, r4, r5]) +
      hV (keyT [24, 51, r2, r3, r4, r5]) - hV (keyB [24, 51, r2, r3, r4, r5]) + FzF zq [24, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_51 :
    ∀ r2, r2 < 64 → allowed (code3 24 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 51, r2, r3, r4, r5]) - hH (keyL [24, 51, r2, r3, r4, r5]) +
      hV (keyT [24, 51, r2, r3, r4, r5]) - hV (keyB [24, 51, r2, r3, r4, r5]) + FzF zq [24, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_51 = true := by decide +kernel
  simp only [chkB24_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 52, r2, r3, r4, r5]) - hH (keyL [24, 52, r2, r3, r4, r5]) +
      hV (keyT [24, 52, r2, r3, r4, r5]) - hV (keyB [24, 52, r2, r3, r4, r5]) + FzF zq [24, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_52 :
    ∀ r2, r2 < 64 → allowed (code3 24 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 52, r2, r3, r4, r5]) - hH (keyL [24, 52, r2, r3, r4, r5]) +
      hV (keyT [24, 52, r2, r3, r4, r5]) - hV (keyB [24, 52, r2, r3, r4, r5]) + FzF zq [24, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_52 = true := by decide +kernel
  simp only [chkB24_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 53, r2, r3, r4, r5]) - hH (keyL [24, 53, r2, r3, r4, r5]) +
      hV (keyT [24, 53, r2, r3, r4, r5]) - hV (keyB [24, 53, r2, r3, r4, r5]) + FzF zq [24, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_53 :
    ∀ r2, r2 < 64 → allowed (code3 24 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 53, r2, r3, r4, r5]) - hH (keyL [24, 53, r2, r3, r4, r5]) +
      hV (keyT [24, 53, r2, r3, r4, r5]) - hV (keyB [24, 53, r2, r3, r4, r5]) + FzF zq [24, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_53 = true := by decide +kernel
  simp only [chkB24_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 54, r2, r3, r4, r5]) - hH (keyL [24, 54, r2, r3, r4, r5]) +
      hV (keyT [24, 54, r2, r3, r4, r5]) - hV (keyB [24, 54, r2, r3, r4, r5]) + FzF zq [24, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_54 :
    ∀ r2, r2 < 64 → allowed (code3 24 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 54, r2, r3, r4, r5]) - hH (keyL [24, 54, r2, r3, r4, r5]) +
      hV (keyT [24, 54, r2, r3, r4, r5]) - hV (keyB [24, 54, r2, r3, r4, r5]) + FzF zq [24, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_54 = true := by decide +kernel
  simp only [chkB24_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 55, r2, r3, r4, r5]) - hH (keyL [24, 55, r2, r3, r4, r5]) +
      hV (keyT [24, 55, r2, r3, r4, r5]) - hV (keyB [24, 55, r2, r3, r4, r5]) + FzF zq [24, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_55 :
    ∀ r2, r2 < 64 → allowed (code3 24 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 55, r2, r3, r4, r5]) - hH (keyL [24, 55, r2, r3, r4, r5]) +
      hV (keyT [24, 55, r2, r3, r4, r5]) - hV (keyB [24, 55, r2, r3, r4, r5]) + FzF zq [24, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_55 = true := by decide +kernel
  simp only [chkB24_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 56, r2, r3, r4, r5]) - hH (keyL [24, 56, r2, r3, r4, r5]) +
      hV (keyT [24, 56, r2, r3, r4, r5]) - hV (keyB [24, 56, r2, r3, r4, r5]) + FzF zq [24, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_56 :
    ∀ r2, r2 < 64 → allowed (code3 24 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 56, r2, r3, r4, r5]) - hH (keyL [24, 56, r2, r3, r4, r5]) +
      hV (keyT [24, 56, r2, r3, r4, r5]) - hV (keyB [24, 56, r2, r3, r4, r5]) + FzF zq [24, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_56 = true := by decide +kernel
  simp only [chkB24_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 57, r2, r3, r4, r5]) - hH (keyL [24, 57, r2, r3, r4, r5]) +
      hV (keyT [24, 57, r2, r3, r4, r5]) - hV (keyB [24, 57, r2, r3, r4, r5]) + FzF zq [24, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_57 :
    ∀ r2, r2 < 64 → allowed (code3 24 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 57, r2, r3, r4, r5]) - hH (keyL [24, 57, r2, r3, r4, r5]) +
      hV (keyT [24, 57, r2, r3, r4, r5]) - hV (keyB [24, 57, r2, r3, r4, r5]) + FzF zq [24, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_57 = true := by decide +kernel
  simp only [chkB24_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 58, r2, r3, r4, r5]) - hH (keyL [24, 58, r2, r3, r4, r5]) +
      hV (keyT [24, 58, r2, r3, r4, r5]) - hV (keyB [24, 58, r2, r3, r4, r5]) + FzF zq [24, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_58 :
    ∀ r2, r2 < 64 → allowed (code3 24 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 58, r2, r3, r4, r5]) - hH (keyL [24, 58, r2, r3, r4, r5]) +
      hV (keyT [24, 58, r2, r3, r4, r5]) - hV (keyB [24, 58, r2, r3, r4, r5]) + FzF zq [24, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_58 = true := by decide +kernel
  simp only [chkB24_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 59, r2, r3, r4, r5]) - hH (keyL [24, 59, r2, r3, r4, r5]) +
      hV (keyT [24, 59, r2, r3, r4, r5]) - hV (keyB [24, 59, r2, r3, r4, r5]) + FzF zq [24, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_59 :
    ∀ r2, r2 < 64 → allowed (code3 24 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 59, r2, r3, r4, r5]) - hH (keyL [24, 59, r2, r3, r4, r5]) +
      hV (keyT [24, 59, r2, r3, r4, r5]) - hV (keyB [24, 59, r2, r3, r4, r5]) + FzF zq [24, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_59 = true := by decide +kernel
  simp only [chkB24_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 60, r2, r3, r4, r5]) - hH (keyL [24, 60, r2, r3, r4, r5]) +
      hV (keyT [24, 60, r2, r3, r4, r5]) - hV (keyB [24, 60, r2, r3, r4, r5]) + FzF zq [24, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_60 :
    ∀ r2, r2 < 64 → allowed (code3 24 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 60, r2, r3, r4, r5]) - hH (keyL [24, 60, r2, r3, r4, r5]) +
      hV (keyT [24, 60, r2, r3, r4, r5]) - hV (keyB [24, 60, r2, r3, r4, r5]) + FzF zq [24, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_60 = true := by decide +kernel
  simp only [chkB24_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 61, r2, r3, r4, r5]) - hH (keyL [24, 61, r2, r3, r4, r5]) +
      hV (keyT [24, 61, r2, r3, r4, r5]) - hV (keyB [24, 61, r2, r3, r4, r5]) + FzF zq [24, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_61 :
    ∀ r2, r2 < 64 → allowed (code3 24 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 61, r2, r3, r4, r5]) - hH (keyL [24, 61, r2, r3, r4, r5]) +
      hV (keyT [24, 61, r2, r3, r4, r5]) - hV (keyB [24, 61, r2, r3, r4, r5]) + FzF zq [24, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_61 = true := by decide +kernel
  simp only [chkB24_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 62, r2, r3, r4, r5]) - hH (keyL [24, 62, r2, r3, r4, r5]) +
      hV (keyT [24, 62, r2, r3, r4, r5]) - hV (keyB [24, 62, r2, r3, r4, r5]) + FzF zq [24, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_62 :
    ∀ r2, r2 < 64 → allowed (code3 24 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 62, r2, r3, r4, r5]) - hH (keyL [24, 62, r2, r3, r4, r5]) +
      hV (keyT [24, 62, r2, r3, r4, r5]) - hV (keyB [24, 62, r2, r3, r4, r5]) + FzF zq [24, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_62 = true := by decide +kernel
  simp only [chkB24_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB24_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 24 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [24, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 63, r2, r3, r4, r5]) - hH (keyL [24, 63, r2, r3, r4, r5]) +
      hV (keyT [24, 63, r2, r3, r4, r5]) - hV (keyB [24, 63, r2, r3, r4, r5]) + FzF zq [24, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk24_63 :
    ∀ r2, r2 < 64 → allowed (code3 24 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, 63, r2, r3, r4, r5]) - hH (keyL [24, 63, r2, r3, r4, r5]) +
      hV (keyT [24, 63, r2, r3, r4, r5]) - hV (keyB [24, 63, r2, r3, r4, r5]) + FzF zq [24, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB24_63 = true := by decide +kernel
  simp only [chkB24_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 24 satisfies the certificate inequality. -/
theorem chk24 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 24 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [24, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [24, r1, r2, r3, r4, r5]) - hH (keyL [24, r1, r2, r3, r4, r5]) +
      hV (keyT [24, r1, r2, r3, r4, r5]) - hV (keyB [24, r1, r2, r3, r4, r5]) + FzF zq [24, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk24_0
  · exact chk24_1
  · exact chk24_2
  · exact chk24_3
  · exact chk24_4
  · exact chk24_5
  · exact chk24_6
  · exact chk24_7
  · exact chk24_8
  · exact chk24_9
  · exact chk24_10
  · exact chk24_11
  · exact chk24_12
  · exact chk24_13
  · exact chk24_14
  · exact chk24_15
  · exact chk24_16
  · exact chk24_17
  · exact chk24_18
  · exact chk24_19
  · exact chk24_20
  · exact chk24_21
  · exact chk24_22
  · exact chk24_23
  · exact chk24_24
  · exact chk24_25
  · exact chk24_26
  · exact chk24_27
  · exact chk24_28
  · exact chk24_29
  · exact chk24_30
  · exact chk24_31
  · exact chk24_32
  · exact chk24_33
  · exact chk24_34
  · exact chk24_35
  · exact chk24_36
  · exact chk24_37
  · exact chk24_38
  · exact chk24_39
  · exact chk24_40
  · exact chk24_41
  · exact chk24_42
  · exact chk24_43
  · exact chk24_44
  · exact chk24_45
  · exact chk24_46
  · exact chk24_47
  · exact chk24_48
  · exact chk24_49
  · exact chk24_50
  · exact chk24_51
  · exact chk24_52
  · exact chk24_53
  · exact chk24_54
  · exact chk24_55
  · exact chk24_56
  · exact chk24_57
  · exact chk24_58
  · exact chk24_59
  · exact chk24_60
  · exact chk24_61
  · exact chk24_62
  · exact chk24_63

end ThinCoupled.Proto6
