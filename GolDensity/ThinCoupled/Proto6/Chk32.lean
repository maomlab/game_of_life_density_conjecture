import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB32_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 0, r2, r3, r4, r5]) - hH (keyL [32, 0, r2, r3, r4, r5]) +
      hV (keyT [32, 0, r2, r3, r4, r5]) - hV (keyB [32, 0, r2, r3, r4, r5]) + FzF zq [32, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_0 :
    ∀ r2, r2 < 64 → allowed (code3 32 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 0, r2, r3, r4, r5]) - hH (keyL [32, 0, r2, r3, r4, r5]) +
      hV (keyT [32, 0, r2, r3, r4, r5]) - hV (keyB [32, 0, r2, r3, r4, r5]) + FzF zq [32, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_0 = true := by decide +kernel
  simp only [chkB32_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 1, r2, r3, r4, r5]) - hH (keyL [32, 1, r2, r3, r4, r5]) +
      hV (keyT [32, 1, r2, r3, r4, r5]) - hV (keyB [32, 1, r2, r3, r4, r5]) + FzF zq [32, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_1 :
    ∀ r2, r2 < 64 → allowed (code3 32 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 1, r2, r3, r4, r5]) - hH (keyL [32, 1, r2, r3, r4, r5]) +
      hV (keyT [32, 1, r2, r3, r4, r5]) - hV (keyB [32, 1, r2, r3, r4, r5]) + FzF zq [32, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_1 = true := by decide +kernel
  simp only [chkB32_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 2, r2, r3, r4, r5]) - hH (keyL [32, 2, r2, r3, r4, r5]) +
      hV (keyT [32, 2, r2, r3, r4, r5]) - hV (keyB [32, 2, r2, r3, r4, r5]) + FzF zq [32, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_2 :
    ∀ r2, r2 < 64 → allowed (code3 32 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 2, r2, r3, r4, r5]) - hH (keyL [32, 2, r2, r3, r4, r5]) +
      hV (keyT [32, 2, r2, r3, r4, r5]) - hV (keyB [32, 2, r2, r3, r4, r5]) + FzF zq [32, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_2 = true := by decide +kernel
  simp only [chkB32_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 3, r2, r3, r4, r5]) - hH (keyL [32, 3, r2, r3, r4, r5]) +
      hV (keyT [32, 3, r2, r3, r4, r5]) - hV (keyB [32, 3, r2, r3, r4, r5]) + FzF zq [32, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_3 :
    ∀ r2, r2 < 64 → allowed (code3 32 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 3, r2, r3, r4, r5]) - hH (keyL [32, 3, r2, r3, r4, r5]) +
      hV (keyT [32, 3, r2, r3, r4, r5]) - hV (keyB [32, 3, r2, r3, r4, r5]) + FzF zq [32, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_3 = true := by decide +kernel
  simp only [chkB32_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 4, r2, r3, r4, r5]) - hH (keyL [32, 4, r2, r3, r4, r5]) +
      hV (keyT [32, 4, r2, r3, r4, r5]) - hV (keyB [32, 4, r2, r3, r4, r5]) + FzF zq [32, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_4 :
    ∀ r2, r2 < 64 → allowed (code3 32 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 4, r2, r3, r4, r5]) - hH (keyL [32, 4, r2, r3, r4, r5]) +
      hV (keyT [32, 4, r2, r3, r4, r5]) - hV (keyB [32, 4, r2, r3, r4, r5]) + FzF zq [32, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_4 = true := by decide +kernel
  simp only [chkB32_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 5, r2, r3, r4, r5]) - hH (keyL [32, 5, r2, r3, r4, r5]) +
      hV (keyT [32, 5, r2, r3, r4, r5]) - hV (keyB [32, 5, r2, r3, r4, r5]) + FzF zq [32, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_5 :
    ∀ r2, r2 < 64 → allowed (code3 32 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 5, r2, r3, r4, r5]) - hH (keyL [32, 5, r2, r3, r4, r5]) +
      hV (keyT [32, 5, r2, r3, r4, r5]) - hV (keyB [32, 5, r2, r3, r4, r5]) + FzF zq [32, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_5 = true := by decide +kernel
  simp only [chkB32_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 6, r2, r3, r4, r5]) - hH (keyL [32, 6, r2, r3, r4, r5]) +
      hV (keyT [32, 6, r2, r3, r4, r5]) - hV (keyB [32, 6, r2, r3, r4, r5]) + FzF zq [32, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_6 :
    ∀ r2, r2 < 64 → allowed (code3 32 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 6, r2, r3, r4, r5]) - hH (keyL [32, 6, r2, r3, r4, r5]) +
      hV (keyT [32, 6, r2, r3, r4, r5]) - hV (keyB [32, 6, r2, r3, r4, r5]) + FzF zq [32, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_6 = true := by decide +kernel
  simp only [chkB32_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 7, r2, r3, r4, r5]) - hH (keyL [32, 7, r2, r3, r4, r5]) +
      hV (keyT [32, 7, r2, r3, r4, r5]) - hV (keyB [32, 7, r2, r3, r4, r5]) + FzF zq [32, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_7 :
    ∀ r2, r2 < 64 → allowed (code3 32 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 7, r2, r3, r4, r5]) - hH (keyL [32, 7, r2, r3, r4, r5]) +
      hV (keyT [32, 7, r2, r3, r4, r5]) - hV (keyB [32, 7, r2, r3, r4, r5]) + FzF zq [32, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_7 = true := by decide +kernel
  simp only [chkB32_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 8, r2, r3, r4, r5]) - hH (keyL [32, 8, r2, r3, r4, r5]) +
      hV (keyT [32, 8, r2, r3, r4, r5]) - hV (keyB [32, 8, r2, r3, r4, r5]) + FzF zq [32, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_8 :
    ∀ r2, r2 < 64 → allowed (code3 32 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 8, r2, r3, r4, r5]) - hH (keyL [32, 8, r2, r3, r4, r5]) +
      hV (keyT [32, 8, r2, r3, r4, r5]) - hV (keyB [32, 8, r2, r3, r4, r5]) + FzF zq [32, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_8 = true := by decide +kernel
  simp only [chkB32_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 9, r2, r3, r4, r5]) - hH (keyL [32, 9, r2, r3, r4, r5]) +
      hV (keyT [32, 9, r2, r3, r4, r5]) - hV (keyB [32, 9, r2, r3, r4, r5]) + FzF zq [32, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_9 :
    ∀ r2, r2 < 64 → allowed (code3 32 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 9, r2, r3, r4, r5]) - hH (keyL [32, 9, r2, r3, r4, r5]) +
      hV (keyT [32, 9, r2, r3, r4, r5]) - hV (keyB [32, 9, r2, r3, r4, r5]) + FzF zq [32, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_9 = true := by decide +kernel
  simp only [chkB32_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 10, r2, r3, r4, r5]) - hH (keyL [32, 10, r2, r3, r4, r5]) +
      hV (keyT [32, 10, r2, r3, r4, r5]) - hV (keyB [32, 10, r2, r3, r4, r5]) + FzF zq [32, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_10 :
    ∀ r2, r2 < 64 → allowed (code3 32 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 10, r2, r3, r4, r5]) - hH (keyL [32, 10, r2, r3, r4, r5]) +
      hV (keyT [32, 10, r2, r3, r4, r5]) - hV (keyB [32, 10, r2, r3, r4, r5]) + FzF zq [32, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_10 = true := by decide +kernel
  simp only [chkB32_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 11, r2, r3, r4, r5]) - hH (keyL [32, 11, r2, r3, r4, r5]) +
      hV (keyT [32, 11, r2, r3, r4, r5]) - hV (keyB [32, 11, r2, r3, r4, r5]) + FzF zq [32, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_11 :
    ∀ r2, r2 < 64 → allowed (code3 32 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 11, r2, r3, r4, r5]) - hH (keyL [32, 11, r2, r3, r4, r5]) +
      hV (keyT [32, 11, r2, r3, r4, r5]) - hV (keyB [32, 11, r2, r3, r4, r5]) + FzF zq [32, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_11 = true := by decide +kernel
  simp only [chkB32_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 12, r2, r3, r4, r5]) - hH (keyL [32, 12, r2, r3, r4, r5]) +
      hV (keyT [32, 12, r2, r3, r4, r5]) - hV (keyB [32, 12, r2, r3, r4, r5]) + FzF zq [32, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_12 :
    ∀ r2, r2 < 64 → allowed (code3 32 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 12, r2, r3, r4, r5]) - hH (keyL [32, 12, r2, r3, r4, r5]) +
      hV (keyT [32, 12, r2, r3, r4, r5]) - hV (keyB [32, 12, r2, r3, r4, r5]) + FzF zq [32, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_12 = true := by decide +kernel
  simp only [chkB32_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 13, r2, r3, r4, r5]) - hH (keyL [32, 13, r2, r3, r4, r5]) +
      hV (keyT [32, 13, r2, r3, r4, r5]) - hV (keyB [32, 13, r2, r3, r4, r5]) + FzF zq [32, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_13 :
    ∀ r2, r2 < 64 → allowed (code3 32 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 13, r2, r3, r4, r5]) - hH (keyL [32, 13, r2, r3, r4, r5]) +
      hV (keyT [32, 13, r2, r3, r4, r5]) - hV (keyB [32, 13, r2, r3, r4, r5]) + FzF zq [32, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_13 = true := by decide +kernel
  simp only [chkB32_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 14, r2, r3, r4, r5]) - hH (keyL [32, 14, r2, r3, r4, r5]) +
      hV (keyT [32, 14, r2, r3, r4, r5]) - hV (keyB [32, 14, r2, r3, r4, r5]) + FzF zq [32, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_14 :
    ∀ r2, r2 < 64 → allowed (code3 32 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 14, r2, r3, r4, r5]) - hH (keyL [32, 14, r2, r3, r4, r5]) +
      hV (keyT [32, 14, r2, r3, r4, r5]) - hV (keyB [32, 14, r2, r3, r4, r5]) + FzF zq [32, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_14 = true := by decide +kernel
  simp only [chkB32_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 15, r2, r3, r4, r5]) - hH (keyL [32, 15, r2, r3, r4, r5]) +
      hV (keyT [32, 15, r2, r3, r4, r5]) - hV (keyB [32, 15, r2, r3, r4, r5]) + FzF zq [32, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_15 :
    ∀ r2, r2 < 64 → allowed (code3 32 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 15, r2, r3, r4, r5]) - hH (keyL [32, 15, r2, r3, r4, r5]) +
      hV (keyT [32, 15, r2, r3, r4, r5]) - hV (keyB [32, 15, r2, r3, r4, r5]) + FzF zq [32, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_15 = true := by decide +kernel
  simp only [chkB32_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 16, r2, r3, r4, r5]) - hH (keyL [32, 16, r2, r3, r4, r5]) +
      hV (keyT [32, 16, r2, r3, r4, r5]) - hV (keyB [32, 16, r2, r3, r4, r5]) + FzF zq [32, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_16 :
    ∀ r2, r2 < 64 → allowed (code3 32 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 16, r2, r3, r4, r5]) - hH (keyL [32, 16, r2, r3, r4, r5]) +
      hV (keyT [32, 16, r2, r3, r4, r5]) - hV (keyB [32, 16, r2, r3, r4, r5]) + FzF zq [32, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_16 = true := by decide +kernel
  simp only [chkB32_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 17, r2, r3, r4, r5]) - hH (keyL [32, 17, r2, r3, r4, r5]) +
      hV (keyT [32, 17, r2, r3, r4, r5]) - hV (keyB [32, 17, r2, r3, r4, r5]) + FzF zq [32, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_17 :
    ∀ r2, r2 < 64 → allowed (code3 32 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 17, r2, r3, r4, r5]) - hH (keyL [32, 17, r2, r3, r4, r5]) +
      hV (keyT [32, 17, r2, r3, r4, r5]) - hV (keyB [32, 17, r2, r3, r4, r5]) + FzF zq [32, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_17 = true := by decide +kernel
  simp only [chkB32_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 18, r2, r3, r4, r5]) - hH (keyL [32, 18, r2, r3, r4, r5]) +
      hV (keyT [32, 18, r2, r3, r4, r5]) - hV (keyB [32, 18, r2, r3, r4, r5]) + FzF zq [32, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_18 :
    ∀ r2, r2 < 64 → allowed (code3 32 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 18, r2, r3, r4, r5]) - hH (keyL [32, 18, r2, r3, r4, r5]) +
      hV (keyT [32, 18, r2, r3, r4, r5]) - hV (keyB [32, 18, r2, r3, r4, r5]) + FzF zq [32, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_18 = true := by decide +kernel
  simp only [chkB32_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 19, r2, r3, r4, r5]) - hH (keyL [32, 19, r2, r3, r4, r5]) +
      hV (keyT [32, 19, r2, r3, r4, r5]) - hV (keyB [32, 19, r2, r3, r4, r5]) + FzF zq [32, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_19 :
    ∀ r2, r2 < 64 → allowed (code3 32 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 19, r2, r3, r4, r5]) - hH (keyL [32, 19, r2, r3, r4, r5]) +
      hV (keyT [32, 19, r2, r3, r4, r5]) - hV (keyB [32, 19, r2, r3, r4, r5]) + FzF zq [32, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_19 = true := by decide +kernel
  simp only [chkB32_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 20, r2, r3, r4, r5]) - hH (keyL [32, 20, r2, r3, r4, r5]) +
      hV (keyT [32, 20, r2, r3, r4, r5]) - hV (keyB [32, 20, r2, r3, r4, r5]) + FzF zq [32, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_20 :
    ∀ r2, r2 < 64 → allowed (code3 32 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 20, r2, r3, r4, r5]) - hH (keyL [32, 20, r2, r3, r4, r5]) +
      hV (keyT [32, 20, r2, r3, r4, r5]) - hV (keyB [32, 20, r2, r3, r4, r5]) + FzF zq [32, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_20 = true := by decide +kernel
  simp only [chkB32_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 21, r2, r3, r4, r5]) - hH (keyL [32, 21, r2, r3, r4, r5]) +
      hV (keyT [32, 21, r2, r3, r4, r5]) - hV (keyB [32, 21, r2, r3, r4, r5]) + FzF zq [32, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_21 :
    ∀ r2, r2 < 64 → allowed (code3 32 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 21, r2, r3, r4, r5]) - hH (keyL [32, 21, r2, r3, r4, r5]) +
      hV (keyT [32, 21, r2, r3, r4, r5]) - hV (keyB [32, 21, r2, r3, r4, r5]) + FzF zq [32, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_21 = true := by decide +kernel
  simp only [chkB32_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 22, r2, r3, r4, r5]) - hH (keyL [32, 22, r2, r3, r4, r5]) +
      hV (keyT [32, 22, r2, r3, r4, r5]) - hV (keyB [32, 22, r2, r3, r4, r5]) + FzF zq [32, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_22 :
    ∀ r2, r2 < 64 → allowed (code3 32 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 22, r2, r3, r4, r5]) - hH (keyL [32, 22, r2, r3, r4, r5]) +
      hV (keyT [32, 22, r2, r3, r4, r5]) - hV (keyB [32, 22, r2, r3, r4, r5]) + FzF zq [32, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_22 = true := by decide +kernel
  simp only [chkB32_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 23, r2, r3, r4, r5]) - hH (keyL [32, 23, r2, r3, r4, r5]) +
      hV (keyT [32, 23, r2, r3, r4, r5]) - hV (keyB [32, 23, r2, r3, r4, r5]) + FzF zq [32, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_23 :
    ∀ r2, r2 < 64 → allowed (code3 32 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 23, r2, r3, r4, r5]) - hH (keyL [32, 23, r2, r3, r4, r5]) +
      hV (keyT [32, 23, r2, r3, r4, r5]) - hV (keyB [32, 23, r2, r3, r4, r5]) + FzF zq [32, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_23 = true := by decide +kernel
  simp only [chkB32_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 24, r2, r3, r4, r5]) - hH (keyL [32, 24, r2, r3, r4, r5]) +
      hV (keyT [32, 24, r2, r3, r4, r5]) - hV (keyB [32, 24, r2, r3, r4, r5]) + FzF zq [32, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_24 :
    ∀ r2, r2 < 64 → allowed (code3 32 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 24, r2, r3, r4, r5]) - hH (keyL [32, 24, r2, r3, r4, r5]) +
      hV (keyT [32, 24, r2, r3, r4, r5]) - hV (keyB [32, 24, r2, r3, r4, r5]) + FzF zq [32, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_24 = true := by decide +kernel
  simp only [chkB32_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 25, r2, r3, r4, r5]) - hH (keyL [32, 25, r2, r3, r4, r5]) +
      hV (keyT [32, 25, r2, r3, r4, r5]) - hV (keyB [32, 25, r2, r3, r4, r5]) + FzF zq [32, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_25 :
    ∀ r2, r2 < 64 → allowed (code3 32 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 25, r2, r3, r4, r5]) - hH (keyL [32, 25, r2, r3, r4, r5]) +
      hV (keyT [32, 25, r2, r3, r4, r5]) - hV (keyB [32, 25, r2, r3, r4, r5]) + FzF zq [32, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_25 = true := by decide +kernel
  simp only [chkB32_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 26, r2, r3, r4, r5]) - hH (keyL [32, 26, r2, r3, r4, r5]) +
      hV (keyT [32, 26, r2, r3, r4, r5]) - hV (keyB [32, 26, r2, r3, r4, r5]) + FzF zq [32, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_26 :
    ∀ r2, r2 < 64 → allowed (code3 32 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 26, r2, r3, r4, r5]) - hH (keyL [32, 26, r2, r3, r4, r5]) +
      hV (keyT [32, 26, r2, r3, r4, r5]) - hV (keyB [32, 26, r2, r3, r4, r5]) + FzF zq [32, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_26 = true := by decide +kernel
  simp only [chkB32_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 27, r2, r3, r4, r5]) - hH (keyL [32, 27, r2, r3, r4, r5]) +
      hV (keyT [32, 27, r2, r3, r4, r5]) - hV (keyB [32, 27, r2, r3, r4, r5]) + FzF zq [32, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_27 :
    ∀ r2, r2 < 64 → allowed (code3 32 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 27, r2, r3, r4, r5]) - hH (keyL [32, 27, r2, r3, r4, r5]) +
      hV (keyT [32, 27, r2, r3, r4, r5]) - hV (keyB [32, 27, r2, r3, r4, r5]) + FzF zq [32, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_27 = true := by decide +kernel
  simp only [chkB32_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 28, r2, r3, r4, r5]) - hH (keyL [32, 28, r2, r3, r4, r5]) +
      hV (keyT [32, 28, r2, r3, r4, r5]) - hV (keyB [32, 28, r2, r3, r4, r5]) + FzF zq [32, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_28 :
    ∀ r2, r2 < 64 → allowed (code3 32 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 28, r2, r3, r4, r5]) - hH (keyL [32, 28, r2, r3, r4, r5]) +
      hV (keyT [32, 28, r2, r3, r4, r5]) - hV (keyB [32, 28, r2, r3, r4, r5]) + FzF zq [32, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_28 = true := by decide +kernel
  simp only [chkB32_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 29, r2, r3, r4, r5]) - hH (keyL [32, 29, r2, r3, r4, r5]) +
      hV (keyT [32, 29, r2, r3, r4, r5]) - hV (keyB [32, 29, r2, r3, r4, r5]) + FzF zq [32, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_29 :
    ∀ r2, r2 < 64 → allowed (code3 32 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 29, r2, r3, r4, r5]) - hH (keyL [32, 29, r2, r3, r4, r5]) +
      hV (keyT [32, 29, r2, r3, r4, r5]) - hV (keyB [32, 29, r2, r3, r4, r5]) + FzF zq [32, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_29 = true := by decide +kernel
  simp only [chkB32_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 30, r2, r3, r4, r5]) - hH (keyL [32, 30, r2, r3, r4, r5]) +
      hV (keyT [32, 30, r2, r3, r4, r5]) - hV (keyB [32, 30, r2, r3, r4, r5]) + FzF zq [32, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_30 :
    ∀ r2, r2 < 64 → allowed (code3 32 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 30, r2, r3, r4, r5]) - hH (keyL [32, 30, r2, r3, r4, r5]) +
      hV (keyT [32, 30, r2, r3, r4, r5]) - hV (keyB [32, 30, r2, r3, r4, r5]) + FzF zq [32, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_30 = true := by decide +kernel
  simp only [chkB32_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 31, r2, r3, r4, r5]) - hH (keyL [32, 31, r2, r3, r4, r5]) +
      hV (keyT [32, 31, r2, r3, r4, r5]) - hV (keyB [32, 31, r2, r3, r4, r5]) + FzF zq [32, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_31 :
    ∀ r2, r2 < 64 → allowed (code3 32 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 31, r2, r3, r4, r5]) - hH (keyL [32, 31, r2, r3, r4, r5]) +
      hV (keyT [32, 31, r2, r3, r4, r5]) - hV (keyB [32, 31, r2, r3, r4, r5]) + FzF zq [32, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_31 = true := by decide +kernel
  simp only [chkB32_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 32, r2, r3, r4, r5]) - hH (keyL [32, 32, r2, r3, r4, r5]) +
      hV (keyT [32, 32, r2, r3, r4, r5]) - hV (keyB [32, 32, r2, r3, r4, r5]) + FzF zq [32, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_32 :
    ∀ r2, r2 < 64 → allowed (code3 32 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 32, r2, r3, r4, r5]) - hH (keyL [32, 32, r2, r3, r4, r5]) +
      hV (keyT [32, 32, r2, r3, r4, r5]) - hV (keyB [32, 32, r2, r3, r4, r5]) + FzF zq [32, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_32 = true := by decide +kernel
  simp only [chkB32_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 33, r2, r3, r4, r5]) - hH (keyL [32, 33, r2, r3, r4, r5]) +
      hV (keyT [32, 33, r2, r3, r4, r5]) - hV (keyB [32, 33, r2, r3, r4, r5]) + FzF zq [32, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_33 :
    ∀ r2, r2 < 64 → allowed (code3 32 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 33, r2, r3, r4, r5]) - hH (keyL [32, 33, r2, r3, r4, r5]) +
      hV (keyT [32, 33, r2, r3, r4, r5]) - hV (keyB [32, 33, r2, r3, r4, r5]) + FzF zq [32, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_33 = true := by decide +kernel
  simp only [chkB32_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 34, r2, r3, r4, r5]) - hH (keyL [32, 34, r2, r3, r4, r5]) +
      hV (keyT [32, 34, r2, r3, r4, r5]) - hV (keyB [32, 34, r2, r3, r4, r5]) + FzF zq [32, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_34 :
    ∀ r2, r2 < 64 → allowed (code3 32 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 34, r2, r3, r4, r5]) - hH (keyL [32, 34, r2, r3, r4, r5]) +
      hV (keyT [32, 34, r2, r3, r4, r5]) - hV (keyB [32, 34, r2, r3, r4, r5]) + FzF zq [32, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_34 = true := by decide +kernel
  simp only [chkB32_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 35, r2, r3, r4, r5]) - hH (keyL [32, 35, r2, r3, r4, r5]) +
      hV (keyT [32, 35, r2, r3, r4, r5]) - hV (keyB [32, 35, r2, r3, r4, r5]) + FzF zq [32, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_35 :
    ∀ r2, r2 < 64 → allowed (code3 32 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 35, r2, r3, r4, r5]) - hH (keyL [32, 35, r2, r3, r4, r5]) +
      hV (keyT [32, 35, r2, r3, r4, r5]) - hV (keyB [32, 35, r2, r3, r4, r5]) + FzF zq [32, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_35 = true := by decide +kernel
  simp only [chkB32_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 36, r2, r3, r4, r5]) - hH (keyL [32, 36, r2, r3, r4, r5]) +
      hV (keyT [32, 36, r2, r3, r4, r5]) - hV (keyB [32, 36, r2, r3, r4, r5]) + FzF zq [32, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_36 :
    ∀ r2, r2 < 64 → allowed (code3 32 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 36, r2, r3, r4, r5]) - hH (keyL [32, 36, r2, r3, r4, r5]) +
      hV (keyT [32, 36, r2, r3, r4, r5]) - hV (keyB [32, 36, r2, r3, r4, r5]) + FzF zq [32, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_36 = true := by decide +kernel
  simp only [chkB32_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 37, r2, r3, r4, r5]) - hH (keyL [32, 37, r2, r3, r4, r5]) +
      hV (keyT [32, 37, r2, r3, r4, r5]) - hV (keyB [32, 37, r2, r3, r4, r5]) + FzF zq [32, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_37 :
    ∀ r2, r2 < 64 → allowed (code3 32 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 37, r2, r3, r4, r5]) - hH (keyL [32, 37, r2, r3, r4, r5]) +
      hV (keyT [32, 37, r2, r3, r4, r5]) - hV (keyB [32, 37, r2, r3, r4, r5]) + FzF zq [32, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_37 = true := by decide +kernel
  simp only [chkB32_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 38, r2, r3, r4, r5]) - hH (keyL [32, 38, r2, r3, r4, r5]) +
      hV (keyT [32, 38, r2, r3, r4, r5]) - hV (keyB [32, 38, r2, r3, r4, r5]) + FzF zq [32, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_38 :
    ∀ r2, r2 < 64 → allowed (code3 32 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 38, r2, r3, r4, r5]) - hH (keyL [32, 38, r2, r3, r4, r5]) +
      hV (keyT [32, 38, r2, r3, r4, r5]) - hV (keyB [32, 38, r2, r3, r4, r5]) + FzF zq [32, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_38 = true := by decide +kernel
  simp only [chkB32_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 39, r2, r3, r4, r5]) - hH (keyL [32, 39, r2, r3, r4, r5]) +
      hV (keyT [32, 39, r2, r3, r4, r5]) - hV (keyB [32, 39, r2, r3, r4, r5]) + FzF zq [32, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_39 :
    ∀ r2, r2 < 64 → allowed (code3 32 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 39, r2, r3, r4, r5]) - hH (keyL [32, 39, r2, r3, r4, r5]) +
      hV (keyT [32, 39, r2, r3, r4, r5]) - hV (keyB [32, 39, r2, r3, r4, r5]) + FzF zq [32, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_39 = true := by decide +kernel
  simp only [chkB32_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 40, r2, r3, r4, r5]) - hH (keyL [32, 40, r2, r3, r4, r5]) +
      hV (keyT [32, 40, r2, r3, r4, r5]) - hV (keyB [32, 40, r2, r3, r4, r5]) + FzF zq [32, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_40 :
    ∀ r2, r2 < 64 → allowed (code3 32 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 40, r2, r3, r4, r5]) - hH (keyL [32, 40, r2, r3, r4, r5]) +
      hV (keyT [32, 40, r2, r3, r4, r5]) - hV (keyB [32, 40, r2, r3, r4, r5]) + FzF zq [32, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_40 = true := by decide +kernel
  simp only [chkB32_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 41, r2, r3, r4, r5]) - hH (keyL [32, 41, r2, r3, r4, r5]) +
      hV (keyT [32, 41, r2, r3, r4, r5]) - hV (keyB [32, 41, r2, r3, r4, r5]) + FzF zq [32, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_41 :
    ∀ r2, r2 < 64 → allowed (code3 32 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 41, r2, r3, r4, r5]) - hH (keyL [32, 41, r2, r3, r4, r5]) +
      hV (keyT [32, 41, r2, r3, r4, r5]) - hV (keyB [32, 41, r2, r3, r4, r5]) + FzF zq [32, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_41 = true := by decide +kernel
  simp only [chkB32_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 42, r2, r3, r4, r5]) - hH (keyL [32, 42, r2, r3, r4, r5]) +
      hV (keyT [32, 42, r2, r3, r4, r5]) - hV (keyB [32, 42, r2, r3, r4, r5]) + FzF zq [32, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_42 :
    ∀ r2, r2 < 64 → allowed (code3 32 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 42, r2, r3, r4, r5]) - hH (keyL [32, 42, r2, r3, r4, r5]) +
      hV (keyT [32, 42, r2, r3, r4, r5]) - hV (keyB [32, 42, r2, r3, r4, r5]) + FzF zq [32, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_42 = true := by decide +kernel
  simp only [chkB32_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 43, r2, r3, r4, r5]) - hH (keyL [32, 43, r2, r3, r4, r5]) +
      hV (keyT [32, 43, r2, r3, r4, r5]) - hV (keyB [32, 43, r2, r3, r4, r5]) + FzF zq [32, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_43 :
    ∀ r2, r2 < 64 → allowed (code3 32 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 43, r2, r3, r4, r5]) - hH (keyL [32, 43, r2, r3, r4, r5]) +
      hV (keyT [32, 43, r2, r3, r4, r5]) - hV (keyB [32, 43, r2, r3, r4, r5]) + FzF zq [32, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_43 = true := by decide +kernel
  simp only [chkB32_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 44, r2, r3, r4, r5]) - hH (keyL [32, 44, r2, r3, r4, r5]) +
      hV (keyT [32, 44, r2, r3, r4, r5]) - hV (keyB [32, 44, r2, r3, r4, r5]) + FzF zq [32, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_44 :
    ∀ r2, r2 < 64 → allowed (code3 32 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 44, r2, r3, r4, r5]) - hH (keyL [32, 44, r2, r3, r4, r5]) +
      hV (keyT [32, 44, r2, r3, r4, r5]) - hV (keyB [32, 44, r2, r3, r4, r5]) + FzF zq [32, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_44 = true := by decide +kernel
  simp only [chkB32_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 45, r2, r3, r4, r5]) - hH (keyL [32, 45, r2, r3, r4, r5]) +
      hV (keyT [32, 45, r2, r3, r4, r5]) - hV (keyB [32, 45, r2, r3, r4, r5]) + FzF zq [32, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_45 :
    ∀ r2, r2 < 64 → allowed (code3 32 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 45, r2, r3, r4, r5]) - hH (keyL [32, 45, r2, r3, r4, r5]) +
      hV (keyT [32, 45, r2, r3, r4, r5]) - hV (keyB [32, 45, r2, r3, r4, r5]) + FzF zq [32, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_45 = true := by decide +kernel
  simp only [chkB32_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 46, r2, r3, r4, r5]) - hH (keyL [32, 46, r2, r3, r4, r5]) +
      hV (keyT [32, 46, r2, r3, r4, r5]) - hV (keyB [32, 46, r2, r3, r4, r5]) + FzF zq [32, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_46 :
    ∀ r2, r2 < 64 → allowed (code3 32 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 46, r2, r3, r4, r5]) - hH (keyL [32, 46, r2, r3, r4, r5]) +
      hV (keyT [32, 46, r2, r3, r4, r5]) - hV (keyB [32, 46, r2, r3, r4, r5]) + FzF zq [32, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_46 = true := by decide +kernel
  simp only [chkB32_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 47, r2, r3, r4, r5]) - hH (keyL [32, 47, r2, r3, r4, r5]) +
      hV (keyT [32, 47, r2, r3, r4, r5]) - hV (keyB [32, 47, r2, r3, r4, r5]) + FzF zq [32, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_47 :
    ∀ r2, r2 < 64 → allowed (code3 32 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 47, r2, r3, r4, r5]) - hH (keyL [32, 47, r2, r3, r4, r5]) +
      hV (keyT [32, 47, r2, r3, r4, r5]) - hV (keyB [32, 47, r2, r3, r4, r5]) + FzF zq [32, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_47 = true := by decide +kernel
  simp only [chkB32_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 48, r2, r3, r4, r5]) - hH (keyL [32, 48, r2, r3, r4, r5]) +
      hV (keyT [32, 48, r2, r3, r4, r5]) - hV (keyB [32, 48, r2, r3, r4, r5]) + FzF zq [32, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_48 :
    ∀ r2, r2 < 64 → allowed (code3 32 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 48, r2, r3, r4, r5]) - hH (keyL [32, 48, r2, r3, r4, r5]) +
      hV (keyT [32, 48, r2, r3, r4, r5]) - hV (keyB [32, 48, r2, r3, r4, r5]) + FzF zq [32, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_48 = true := by decide +kernel
  simp only [chkB32_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 49, r2, r3, r4, r5]) - hH (keyL [32, 49, r2, r3, r4, r5]) +
      hV (keyT [32, 49, r2, r3, r4, r5]) - hV (keyB [32, 49, r2, r3, r4, r5]) + FzF zq [32, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_49 :
    ∀ r2, r2 < 64 → allowed (code3 32 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 49, r2, r3, r4, r5]) - hH (keyL [32, 49, r2, r3, r4, r5]) +
      hV (keyT [32, 49, r2, r3, r4, r5]) - hV (keyB [32, 49, r2, r3, r4, r5]) + FzF zq [32, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_49 = true := by decide +kernel
  simp only [chkB32_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 50, r2, r3, r4, r5]) - hH (keyL [32, 50, r2, r3, r4, r5]) +
      hV (keyT [32, 50, r2, r3, r4, r5]) - hV (keyB [32, 50, r2, r3, r4, r5]) + FzF zq [32, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_50 :
    ∀ r2, r2 < 64 → allowed (code3 32 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 50, r2, r3, r4, r5]) - hH (keyL [32, 50, r2, r3, r4, r5]) +
      hV (keyT [32, 50, r2, r3, r4, r5]) - hV (keyB [32, 50, r2, r3, r4, r5]) + FzF zq [32, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_50 = true := by decide +kernel
  simp only [chkB32_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 51, r2, r3, r4, r5]) - hH (keyL [32, 51, r2, r3, r4, r5]) +
      hV (keyT [32, 51, r2, r3, r4, r5]) - hV (keyB [32, 51, r2, r3, r4, r5]) + FzF zq [32, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_51 :
    ∀ r2, r2 < 64 → allowed (code3 32 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 51, r2, r3, r4, r5]) - hH (keyL [32, 51, r2, r3, r4, r5]) +
      hV (keyT [32, 51, r2, r3, r4, r5]) - hV (keyB [32, 51, r2, r3, r4, r5]) + FzF zq [32, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_51 = true := by decide +kernel
  simp only [chkB32_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 52, r2, r3, r4, r5]) - hH (keyL [32, 52, r2, r3, r4, r5]) +
      hV (keyT [32, 52, r2, r3, r4, r5]) - hV (keyB [32, 52, r2, r3, r4, r5]) + FzF zq [32, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_52 :
    ∀ r2, r2 < 64 → allowed (code3 32 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 52, r2, r3, r4, r5]) - hH (keyL [32, 52, r2, r3, r4, r5]) +
      hV (keyT [32, 52, r2, r3, r4, r5]) - hV (keyB [32, 52, r2, r3, r4, r5]) + FzF zq [32, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_52 = true := by decide +kernel
  simp only [chkB32_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 53, r2, r3, r4, r5]) - hH (keyL [32, 53, r2, r3, r4, r5]) +
      hV (keyT [32, 53, r2, r3, r4, r5]) - hV (keyB [32, 53, r2, r3, r4, r5]) + FzF zq [32, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_53 :
    ∀ r2, r2 < 64 → allowed (code3 32 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 53, r2, r3, r4, r5]) - hH (keyL [32, 53, r2, r3, r4, r5]) +
      hV (keyT [32, 53, r2, r3, r4, r5]) - hV (keyB [32, 53, r2, r3, r4, r5]) + FzF zq [32, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_53 = true := by decide +kernel
  simp only [chkB32_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 54, r2, r3, r4, r5]) - hH (keyL [32, 54, r2, r3, r4, r5]) +
      hV (keyT [32, 54, r2, r3, r4, r5]) - hV (keyB [32, 54, r2, r3, r4, r5]) + FzF zq [32, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_54 :
    ∀ r2, r2 < 64 → allowed (code3 32 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 54, r2, r3, r4, r5]) - hH (keyL [32, 54, r2, r3, r4, r5]) +
      hV (keyT [32, 54, r2, r3, r4, r5]) - hV (keyB [32, 54, r2, r3, r4, r5]) + FzF zq [32, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_54 = true := by decide +kernel
  simp only [chkB32_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 55, r2, r3, r4, r5]) - hH (keyL [32, 55, r2, r3, r4, r5]) +
      hV (keyT [32, 55, r2, r3, r4, r5]) - hV (keyB [32, 55, r2, r3, r4, r5]) + FzF zq [32, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_55 :
    ∀ r2, r2 < 64 → allowed (code3 32 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 55, r2, r3, r4, r5]) - hH (keyL [32, 55, r2, r3, r4, r5]) +
      hV (keyT [32, 55, r2, r3, r4, r5]) - hV (keyB [32, 55, r2, r3, r4, r5]) + FzF zq [32, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_55 = true := by decide +kernel
  simp only [chkB32_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 56, r2, r3, r4, r5]) - hH (keyL [32, 56, r2, r3, r4, r5]) +
      hV (keyT [32, 56, r2, r3, r4, r5]) - hV (keyB [32, 56, r2, r3, r4, r5]) + FzF zq [32, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_56 :
    ∀ r2, r2 < 64 → allowed (code3 32 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 56, r2, r3, r4, r5]) - hH (keyL [32, 56, r2, r3, r4, r5]) +
      hV (keyT [32, 56, r2, r3, r4, r5]) - hV (keyB [32, 56, r2, r3, r4, r5]) + FzF zq [32, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_56 = true := by decide +kernel
  simp only [chkB32_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 57, r2, r3, r4, r5]) - hH (keyL [32, 57, r2, r3, r4, r5]) +
      hV (keyT [32, 57, r2, r3, r4, r5]) - hV (keyB [32, 57, r2, r3, r4, r5]) + FzF zq [32, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_57 :
    ∀ r2, r2 < 64 → allowed (code3 32 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 57, r2, r3, r4, r5]) - hH (keyL [32, 57, r2, r3, r4, r5]) +
      hV (keyT [32, 57, r2, r3, r4, r5]) - hV (keyB [32, 57, r2, r3, r4, r5]) + FzF zq [32, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_57 = true := by decide +kernel
  simp only [chkB32_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 58, r2, r3, r4, r5]) - hH (keyL [32, 58, r2, r3, r4, r5]) +
      hV (keyT [32, 58, r2, r3, r4, r5]) - hV (keyB [32, 58, r2, r3, r4, r5]) + FzF zq [32, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_58 :
    ∀ r2, r2 < 64 → allowed (code3 32 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 58, r2, r3, r4, r5]) - hH (keyL [32, 58, r2, r3, r4, r5]) +
      hV (keyT [32, 58, r2, r3, r4, r5]) - hV (keyB [32, 58, r2, r3, r4, r5]) + FzF zq [32, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_58 = true := by decide +kernel
  simp only [chkB32_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 59, r2, r3, r4, r5]) - hH (keyL [32, 59, r2, r3, r4, r5]) +
      hV (keyT [32, 59, r2, r3, r4, r5]) - hV (keyB [32, 59, r2, r3, r4, r5]) + FzF zq [32, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_59 :
    ∀ r2, r2 < 64 → allowed (code3 32 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 59, r2, r3, r4, r5]) - hH (keyL [32, 59, r2, r3, r4, r5]) +
      hV (keyT [32, 59, r2, r3, r4, r5]) - hV (keyB [32, 59, r2, r3, r4, r5]) + FzF zq [32, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_59 = true := by decide +kernel
  simp only [chkB32_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 60, r2, r3, r4, r5]) - hH (keyL [32, 60, r2, r3, r4, r5]) +
      hV (keyT [32, 60, r2, r3, r4, r5]) - hV (keyB [32, 60, r2, r3, r4, r5]) + FzF zq [32, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_60 :
    ∀ r2, r2 < 64 → allowed (code3 32 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 60, r2, r3, r4, r5]) - hH (keyL [32, 60, r2, r3, r4, r5]) +
      hV (keyT [32, 60, r2, r3, r4, r5]) - hV (keyB [32, 60, r2, r3, r4, r5]) + FzF zq [32, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_60 = true := by decide +kernel
  simp only [chkB32_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 61, r2, r3, r4, r5]) - hH (keyL [32, 61, r2, r3, r4, r5]) +
      hV (keyT [32, 61, r2, r3, r4, r5]) - hV (keyB [32, 61, r2, r3, r4, r5]) + FzF zq [32, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_61 :
    ∀ r2, r2 < 64 → allowed (code3 32 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 61, r2, r3, r4, r5]) - hH (keyL [32, 61, r2, r3, r4, r5]) +
      hV (keyT [32, 61, r2, r3, r4, r5]) - hV (keyB [32, 61, r2, r3, r4, r5]) + FzF zq [32, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_61 = true := by decide +kernel
  simp only [chkB32_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 62, r2, r3, r4, r5]) - hH (keyL [32, 62, r2, r3, r4, r5]) +
      hV (keyT [32, 62, r2, r3, r4, r5]) - hV (keyB [32, 62, r2, r3, r4, r5]) + FzF zq [32, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_62 :
    ∀ r2, r2 < 64 → allowed (code3 32 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 62, r2, r3, r4, r5]) - hH (keyL [32, 62, r2, r3, r4, r5]) +
      hV (keyT [32, 62, r2, r3, r4, r5]) - hV (keyB [32, 62, r2, r3, r4, r5]) + FzF zq [32, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_62 = true := by decide +kernel
  simp only [chkB32_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB32_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 32 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [32, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 63, r2, r3, r4, r5]) - hH (keyL [32, 63, r2, r3, r4, r5]) +
      hV (keyT [32, 63, r2, r3, r4, r5]) - hV (keyB [32, 63, r2, r3, r4, r5]) + FzF zq [32, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk32_63 :
    ∀ r2, r2 < 64 → allowed (code3 32 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, 63, r2, r3, r4, r5]) - hH (keyL [32, 63, r2, r3, r4, r5]) +
      hV (keyT [32, 63, r2, r3, r4, r5]) - hV (keyB [32, 63, r2, r3, r4, r5]) + FzF zq [32, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB32_63 = true := by decide +kernel
  simp only [chkB32_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 32 satisfies the certificate inequality. -/
theorem chk32 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 32 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [32, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [32, r1, r2, r3, r4, r5]) - hH (keyL [32, r1, r2, r3, r4, r5]) +
      hV (keyT [32, r1, r2, r3, r4, r5]) - hV (keyB [32, r1, r2, r3, r4, r5]) + FzF zq [32, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk32_0
  · exact chk32_1
  · exact chk32_2
  · exact chk32_3
  · exact chk32_4
  · exact chk32_5
  · exact chk32_6
  · exact chk32_7
  · exact chk32_8
  · exact chk32_9
  · exact chk32_10
  · exact chk32_11
  · exact chk32_12
  · exact chk32_13
  · exact chk32_14
  · exact chk32_15
  · exact chk32_16
  · exact chk32_17
  · exact chk32_18
  · exact chk32_19
  · exact chk32_20
  · exact chk32_21
  · exact chk32_22
  · exact chk32_23
  · exact chk32_24
  · exact chk32_25
  · exact chk32_26
  · exact chk32_27
  · exact chk32_28
  · exact chk32_29
  · exact chk32_30
  · exact chk32_31
  · exact chk32_32
  · exact chk32_33
  · exact chk32_34
  · exact chk32_35
  · exact chk32_36
  · exact chk32_37
  · exact chk32_38
  · exact chk32_39
  · exact chk32_40
  · exact chk32_41
  · exact chk32_42
  · exact chk32_43
  · exact chk32_44
  · exact chk32_45
  · exact chk32_46
  · exact chk32_47
  · exact chk32_48
  · exact chk32_49
  · exact chk32_50
  · exact chk32_51
  · exact chk32_52
  · exact chk32_53
  · exact chk32_54
  · exact chk32_55
  · exact chk32_56
  · exact chk32_57
  · exact chk32_58
  · exact chk32_59
  · exact chk32_60
  · exact chk32_61
  · exact chk32_62
  · exact chk32_63

end ThinCoupled.Proto6
