import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB8_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 0, r2, r3, r4, r5]) - hH (keyL [8, 0, r2, r3, r4, r5]) +
      hV (keyT [8, 0, r2, r3, r4, r5]) - hV (keyB [8, 0, r2, r3, r4, r5]) + FzF zq [8, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_0 :
    ∀ r2, r2 < 64 → allowed (code3 8 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 0, r2, r3, r4, r5]) - hH (keyL [8, 0, r2, r3, r4, r5]) +
      hV (keyT [8, 0, r2, r3, r4, r5]) - hV (keyB [8, 0, r2, r3, r4, r5]) + FzF zq [8, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_0 = true := by decide +kernel
  simp only [chkB8_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 1, r2, r3, r4, r5]) - hH (keyL [8, 1, r2, r3, r4, r5]) +
      hV (keyT [8, 1, r2, r3, r4, r5]) - hV (keyB [8, 1, r2, r3, r4, r5]) + FzF zq [8, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_1 :
    ∀ r2, r2 < 64 → allowed (code3 8 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 1, r2, r3, r4, r5]) - hH (keyL [8, 1, r2, r3, r4, r5]) +
      hV (keyT [8, 1, r2, r3, r4, r5]) - hV (keyB [8, 1, r2, r3, r4, r5]) + FzF zq [8, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_1 = true := by decide +kernel
  simp only [chkB8_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 2, r2, r3, r4, r5]) - hH (keyL [8, 2, r2, r3, r4, r5]) +
      hV (keyT [8, 2, r2, r3, r4, r5]) - hV (keyB [8, 2, r2, r3, r4, r5]) + FzF zq [8, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_2 :
    ∀ r2, r2 < 64 → allowed (code3 8 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 2, r2, r3, r4, r5]) - hH (keyL [8, 2, r2, r3, r4, r5]) +
      hV (keyT [8, 2, r2, r3, r4, r5]) - hV (keyB [8, 2, r2, r3, r4, r5]) + FzF zq [8, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_2 = true := by decide +kernel
  simp only [chkB8_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 3, r2, r3, r4, r5]) - hH (keyL [8, 3, r2, r3, r4, r5]) +
      hV (keyT [8, 3, r2, r3, r4, r5]) - hV (keyB [8, 3, r2, r3, r4, r5]) + FzF zq [8, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_3 :
    ∀ r2, r2 < 64 → allowed (code3 8 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 3, r2, r3, r4, r5]) - hH (keyL [8, 3, r2, r3, r4, r5]) +
      hV (keyT [8, 3, r2, r3, r4, r5]) - hV (keyB [8, 3, r2, r3, r4, r5]) + FzF zq [8, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_3 = true := by decide +kernel
  simp only [chkB8_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 4, r2, r3, r4, r5]) - hH (keyL [8, 4, r2, r3, r4, r5]) +
      hV (keyT [8, 4, r2, r3, r4, r5]) - hV (keyB [8, 4, r2, r3, r4, r5]) + FzF zq [8, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_4 :
    ∀ r2, r2 < 64 → allowed (code3 8 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 4, r2, r3, r4, r5]) - hH (keyL [8, 4, r2, r3, r4, r5]) +
      hV (keyT [8, 4, r2, r3, r4, r5]) - hV (keyB [8, 4, r2, r3, r4, r5]) + FzF zq [8, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_4 = true := by decide +kernel
  simp only [chkB8_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 5, r2, r3, r4, r5]) - hH (keyL [8, 5, r2, r3, r4, r5]) +
      hV (keyT [8, 5, r2, r3, r4, r5]) - hV (keyB [8, 5, r2, r3, r4, r5]) + FzF zq [8, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_5 :
    ∀ r2, r2 < 64 → allowed (code3 8 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 5, r2, r3, r4, r5]) - hH (keyL [8, 5, r2, r3, r4, r5]) +
      hV (keyT [8, 5, r2, r3, r4, r5]) - hV (keyB [8, 5, r2, r3, r4, r5]) + FzF zq [8, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_5 = true := by decide +kernel
  simp only [chkB8_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 6, r2, r3, r4, r5]) - hH (keyL [8, 6, r2, r3, r4, r5]) +
      hV (keyT [8, 6, r2, r3, r4, r5]) - hV (keyB [8, 6, r2, r3, r4, r5]) + FzF zq [8, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_6 :
    ∀ r2, r2 < 64 → allowed (code3 8 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 6, r2, r3, r4, r5]) - hH (keyL [8, 6, r2, r3, r4, r5]) +
      hV (keyT [8, 6, r2, r3, r4, r5]) - hV (keyB [8, 6, r2, r3, r4, r5]) + FzF zq [8, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_6 = true := by decide +kernel
  simp only [chkB8_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 7, r2, r3, r4, r5]) - hH (keyL [8, 7, r2, r3, r4, r5]) +
      hV (keyT [8, 7, r2, r3, r4, r5]) - hV (keyB [8, 7, r2, r3, r4, r5]) + FzF zq [8, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_7 :
    ∀ r2, r2 < 64 → allowed (code3 8 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 7, r2, r3, r4, r5]) - hH (keyL [8, 7, r2, r3, r4, r5]) +
      hV (keyT [8, 7, r2, r3, r4, r5]) - hV (keyB [8, 7, r2, r3, r4, r5]) + FzF zq [8, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_7 = true := by decide +kernel
  simp only [chkB8_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 8, r2, r3, r4, r5]) - hH (keyL [8, 8, r2, r3, r4, r5]) +
      hV (keyT [8, 8, r2, r3, r4, r5]) - hV (keyB [8, 8, r2, r3, r4, r5]) + FzF zq [8, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_8 :
    ∀ r2, r2 < 64 → allowed (code3 8 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 8, r2, r3, r4, r5]) - hH (keyL [8, 8, r2, r3, r4, r5]) +
      hV (keyT [8, 8, r2, r3, r4, r5]) - hV (keyB [8, 8, r2, r3, r4, r5]) + FzF zq [8, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_8 = true := by decide +kernel
  simp only [chkB8_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 9, r2, r3, r4, r5]) - hH (keyL [8, 9, r2, r3, r4, r5]) +
      hV (keyT [8, 9, r2, r3, r4, r5]) - hV (keyB [8, 9, r2, r3, r4, r5]) + FzF zq [8, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_9 :
    ∀ r2, r2 < 64 → allowed (code3 8 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 9, r2, r3, r4, r5]) - hH (keyL [8, 9, r2, r3, r4, r5]) +
      hV (keyT [8, 9, r2, r3, r4, r5]) - hV (keyB [8, 9, r2, r3, r4, r5]) + FzF zq [8, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_9 = true := by decide +kernel
  simp only [chkB8_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 10, r2, r3, r4, r5]) - hH (keyL [8, 10, r2, r3, r4, r5]) +
      hV (keyT [8, 10, r2, r3, r4, r5]) - hV (keyB [8, 10, r2, r3, r4, r5]) + FzF zq [8, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_10 :
    ∀ r2, r2 < 64 → allowed (code3 8 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 10, r2, r3, r4, r5]) - hH (keyL [8, 10, r2, r3, r4, r5]) +
      hV (keyT [8, 10, r2, r3, r4, r5]) - hV (keyB [8, 10, r2, r3, r4, r5]) + FzF zq [8, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_10 = true := by decide +kernel
  simp only [chkB8_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 11, r2, r3, r4, r5]) - hH (keyL [8, 11, r2, r3, r4, r5]) +
      hV (keyT [8, 11, r2, r3, r4, r5]) - hV (keyB [8, 11, r2, r3, r4, r5]) + FzF zq [8, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_11 :
    ∀ r2, r2 < 64 → allowed (code3 8 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 11, r2, r3, r4, r5]) - hH (keyL [8, 11, r2, r3, r4, r5]) +
      hV (keyT [8, 11, r2, r3, r4, r5]) - hV (keyB [8, 11, r2, r3, r4, r5]) + FzF zq [8, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_11 = true := by decide +kernel
  simp only [chkB8_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 12, r2, r3, r4, r5]) - hH (keyL [8, 12, r2, r3, r4, r5]) +
      hV (keyT [8, 12, r2, r3, r4, r5]) - hV (keyB [8, 12, r2, r3, r4, r5]) + FzF zq [8, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_12 :
    ∀ r2, r2 < 64 → allowed (code3 8 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 12, r2, r3, r4, r5]) - hH (keyL [8, 12, r2, r3, r4, r5]) +
      hV (keyT [8, 12, r2, r3, r4, r5]) - hV (keyB [8, 12, r2, r3, r4, r5]) + FzF zq [8, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_12 = true := by decide +kernel
  simp only [chkB8_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 13, r2, r3, r4, r5]) - hH (keyL [8, 13, r2, r3, r4, r5]) +
      hV (keyT [8, 13, r2, r3, r4, r5]) - hV (keyB [8, 13, r2, r3, r4, r5]) + FzF zq [8, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_13 :
    ∀ r2, r2 < 64 → allowed (code3 8 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 13, r2, r3, r4, r5]) - hH (keyL [8, 13, r2, r3, r4, r5]) +
      hV (keyT [8, 13, r2, r3, r4, r5]) - hV (keyB [8, 13, r2, r3, r4, r5]) + FzF zq [8, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_13 = true := by decide +kernel
  simp only [chkB8_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 14, r2, r3, r4, r5]) - hH (keyL [8, 14, r2, r3, r4, r5]) +
      hV (keyT [8, 14, r2, r3, r4, r5]) - hV (keyB [8, 14, r2, r3, r4, r5]) + FzF zq [8, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_14 :
    ∀ r2, r2 < 64 → allowed (code3 8 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 14, r2, r3, r4, r5]) - hH (keyL [8, 14, r2, r3, r4, r5]) +
      hV (keyT [8, 14, r2, r3, r4, r5]) - hV (keyB [8, 14, r2, r3, r4, r5]) + FzF zq [8, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_14 = true := by decide +kernel
  simp only [chkB8_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 15, r2, r3, r4, r5]) - hH (keyL [8, 15, r2, r3, r4, r5]) +
      hV (keyT [8, 15, r2, r3, r4, r5]) - hV (keyB [8, 15, r2, r3, r4, r5]) + FzF zq [8, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_15 :
    ∀ r2, r2 < 64 → allowed (code3 8 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 15, r2, r3, r4, r5]) - hH (keyL [8, 15, r2, r3, r4, r5]) +
      hV (keyT [8, 15, r2, r3, r4, r5]) - hV (keyB [8, 15, r2, r3, r4, r5]) + FzF zq [8, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_15 = true := by decide +kernel
  simp only [chkB8_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 16, r2, r3, r4, r5]) - hH (keyL [8, 16, r2, r3, r4, r5]) +
      hV (keyT [8, 16, r2, r3, r4, r5]) - hV (keyB [8, 16, r2, r3, r4, r5]) + FzF zq [8, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_16 :
    ∀ r2, r2 < 64 → allowed (code3 8 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 16, r2, r3, r4, r5]) - hH (keyL [8, 16, r2, r3, r4, r5]) +
      hV (keyT [8, 16, r2, r3, r4, r5]) - hV (keyB [8, 16, r2, r3, r4, r5]) + FzF zq [8, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_16 = true := by decide +kernel
  simp only [chkB8_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 17, r2, r3, r4, r5]) - hH (keyL [8, 17, r2, r3, r4, r5]) +
      hV (keyT [8, 17, r2, r3, r4, r5]) - hV (keyB [8, 17, r2, r3, r4, r5]) + FzF zq [8, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_17 :
    ∀ r2, r2 < 64 → allowed (code3 8 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 17, r2, r3, r4, r5]) - hH (keyL [8, 17, r2, r3, r4, r5]) +
      hV (keyT [8, 17, r2, r3, r4, r5]) - hV (keyB [8, 17, r2, r3, r4, r5]) + FzF zq [8, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_17 = true := by decide +kernel
  simp only [chkB8_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 18, r2, r3, r4, r5]) - hH (keyL [8, 18, r2, r3, r4, r5]) +
      hV (keyT [8, 18, r2, r3, r4, r5]) - hV (keyB [8, 18, r2, r3, r4, r5]) + FzF zq [8, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_18 :
    ∀ r2, r2 < 64 → allowed (code3 8 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 18, r2, r3, r4, r5]) - hH (keyL [8, 18, r2, r3, r4, r5]) +
      hV (keyT [8, 18, r2, r3, r4, r5]) - hV (keyB [8, 18, r2, r3, r4, r5]) + FzF zq [8, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_18 = true := by decide +kernel
  simp only [chkB8_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 19, r2, r3, r4, r5]) - hH (keyL [8, 19, r2, r3, r4, r5]) +
      hV (keyT [8, 19, r2, r3, r4, r5]) - hV (keyB [8, 19, r2, r3, r4, r5]) + FzF zq [8, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_19 :
    ∀ r2, r2 < 64 → allowed (code3 8 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 19, r2, r3, r4, r5]) - hH (keyL [8, 19, r2, r3, r4, r5]) +
      hV (keyT [8, 19, r2, r3, r4, r5]) - hV (keyB [8, 19, r2, r3, r4, r5]) + FzF zq [8, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_19 = true := by decide +kernel
  simp only [chkB8_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 20, r2, r3, r4, r5]) - hH (keyL [8, 20, r2, r3, r4, r5]) +
      hV (keyT [8, 20, r2, r3, r4, r5]) - hV (keyB [8, 20, r2, r3, r4, r5]) + FzF zq [8, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_20 :
    ∀ r2, r2 < 64 → allowed (code3 8 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 20, r2, r3, r4, r5]) - hH (keyL [8, 20, r2, r3, r4, r5]) +
      hV (keyT [8, 20, r2, r3, r4, r5]) - hV (keyB [8, 20, r2, r3, r4, r5]) + FzF zq [8, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_20 = true := by decide +kernel
  simp only [chkB8_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 21, r2, r3, r4, r5]) - hH (keyL [8, 21, r2, r3, r4, r5]) +
      hV (keyT [8, 21, r2, r3, r4, r5]) - hV (keyB [8, 21, r2, r3, r4, r5]) + FzF zq [8, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_21 :
    ∀ r2, r2 < 64 → allowed (code3 8 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 21, r2, r3, r4, r5]) - hH (keyL [8, 21, r2, r3, r4, r5]) +
      hV (keyT [8, 21, r2, r3, r4, r5]) - hV (keyB [8, 21, r2, r3, r4, r5]) + FzF zq [8, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_21 = true := by decide +kernel
  simp only [chkB8_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 22, r2, r3, r4, r5]) - hH (keyL [8, 22, r2, r3, r4, r5]) +
      hV (keyT [8, 22, r2, r3, r4, r5]) - hV (keyB [8, 22, r2, r3, r4, r5]) + FzF zq [8, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_22 :
    ∀ r2, r2 < 64 → allowed (code3 8 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 22, r2, r3, r4, r5]) - hH (keyL [8, 22, r2, r3, r4, r5]) +
      hV (keyT [8, 22, r2, r3, r4, r5]) - hV (keyB [8, 22, r2, r3, r4, r5]) + FzF zq [8, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_22 = true := by decide +kernel
  simp only [chkB8_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 23, r2, r3, r4, r5]) - hH (keyL [8, 23, r2, r3, r4, r5]) +
      hV (keyT [8, 23, r2, r3, r4, r5]) - hV (keyB [8, 23, r2, r3, r4, r5]) + FzF zq [8, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_23 :
    ∀ r2, r2 < 64 → allowed (code3 8 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 23, r2, r3, r4, r5]) - hH (keyL [8, 23, r2, r3, r4, r5]) +
      hV (keyT [8, 23, r2, r3, r4, r5]) - hV (keyB [8, 23, r2, r3, r4, r5]) + FzF zq [8, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_23 = true := by decide +kernel
  simp only [chkB8_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 24, r2, r3, r4, r5]) - hH (keyL [8, 24, r2, r3, r4, r5]) +
      hV (keyT [8, 24, r2, r3, r4, r5]) - hV (keyB [8, 24, r2, r3, r4, r5]) + FzF zq [8, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_24 :
    ∀ r2, r2 < 64 → allowed (code3 8 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 24, r2, r3, r4, r5]) - hH (keyL [8, 24, r2, r3, r4, r5]) +
      hV (keyT [8, 24, r2, r3, r4, r5]) - hV (keyB [8, 24, r2, r3, r4, r5]) + FzF zq [8, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_24 = true := by decide +kernel
  simp only [chkB8_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 25, r2, r3, r4, r5]) - hH (keyL [8, 25, r2, r3, r4, r5]) +
      hV (keyT [8, 25, r2, r3, r4, r5]) - hV (keyB [8, 25, r2, r3, r4, r5]) + FzF zq [8, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_25 :
    ∀ r2, r2 < 64 → allowed (code3 8 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 25, r2, r3, r4, r5]) - hH (keyL [8, 25, r2, r3, r4, r5]) +
      hV (keyT [8, 25, r2, r3, r4, r5]) - hV (keyB [8, 25, r2, r3, r4, r5]) + FzF zq [8, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_25 = true := by decide +kernel
  simp only [chkB8_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 26, r2, r3, r4, r5]) - hH (keyL [8, 26, r2, r3, r4, r5]) +
      hV (keyT [8, 26, r2, r3, r4, r5]) - hV (keyB [8, 26, r2, r3, r4, r5]) + FzF zq [8, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_26 :
    ∀ r2, r2 < 64 → allowed (code3 8 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 26, r2, r3, r4, r5]) - hH (keyL [8, 26, r2, r3, r4, r5]) +
      hV (keyT [8, 26, r2, r3, r4, r5]) - hV (keyB [8, 26, r2, r3, r4, r5]) + FzF zq [8, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_26 = true := by decide +kernel
  simp only [chkB8_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 27, r2, r3, r4, r5]) - hH (keyL [8, 27, r2, r3, r4, r5]) +
      hV (keyT [8, 27, r2, r3, r4, r5]) - hV (keyB [8, 27, r2, r3, r4, r5]) + FzF zq [8, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_27 :
    ∀ r2, r2 < 64 → allowed (code3 8 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 27, r2, r3, r4, r5]) - hH (keyL [8, 27, r2, r3, r4, r5]) +
      hV (keyT [8, 27, r2, r3, r4, r5]) - hV (keyB [8, 27, r2, r3, r4, r5]) + FzF zq [8, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_27 = true := by decide +kernel
  simp only [chkB8_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 28, r2, r3, r4, r5]) - hH (keyL [8, 28, r2, r3, r4, r5]) +
      hV (keyT [8, 28, r2, r3, r4, r5]) - hV (keyB [8, 28, r2, r3, r4, r5]) + FzF zq [8, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_28 :
    ∀ r2, r2 < 64 → allowed (code3 8 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 28, r2, r3, r4, r5]) - hH (keyL [8, 28, r2, r3, r4, r5]) +
      hV (keyT [8, 28, r2, r3, r4, r5]) - hV (keyB [8, 28, r2, r3, r4, r5]) + FzF zq [8, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_28 = true := by decide +kernel
  simp only [chkB8_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 29, r2, r3, r4, r5]) - hH (keyL [8, 29, r2, r3, r4, r5]) +
      hV (keyT [8, 29, r2, r3, r4, r5]) - hV (keyB [8, 29, r2, r3, r4, r5]) + FzF zq [8, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_29 :
    ∀ r2, r2 < 64 → allowed (code3 8 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 29, r2, r3, r4, r5]) - hH (keyL [8, 29, r2, r3, r4, r5]) +
      hV (keyT [8, 29, r2, r3, r4, r5]) - hV (keyB [8, 29, r2, r3, r4, r5]) + FzF zq [8, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_29 = true := by decide +kernel
  simp only [chkB8_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 30, r2, r3, r4, r5]) - hH (keyL [8, 30, r2, r3, r4, r5]) +
      hV (keyT [8, 30, r2, r3, r4, r5]) - hV (keyB [8, 30, r2, r3, r4, r5]) + FzF zq [8, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_30 :
    ∀ r2, r2 < 64 → allowed (code3 8 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 30, r2, r3, r4, r5]) - hH (keyL [8, 30, r2, r3, r4, r5]) +
      hV (keyT [8, 30, r2, r3, r4, r5]) - hV (keyB [8, 30, r2, r3, r4, r5]) + FzF zq [8, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_30 = true := by decide +kernel
  simp only [chkB8_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 31, r2, r3, r4, r5]) - hH (keyL [8, 31, r2, r3, r4, r5]) +
      hV (keyT [8, 31, r2, r3, r4, r5]) - hV (keyB [8, 31, r2, r3, r4, r5]) + FzF zq [8, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_31 :
    ∀ r2, r2 < 64 → allowed (code3 8 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 31, r2, r3, r4, r5]) - hH (keyL [8, 31, r2, r3, r4, r5]) +
      hV (keyT [8, 31, r2, r3, r4, r5]) - hV (keyB [8, 31, r2, r3, r4, r5]) + FzF zq [8, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_31 = true := by decide +kernel
  simp only [chkB8_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 32, r2, r3, r4, r5]) - hH (keyL [8, 32, r2, r3, r4, r5]) +
      hV (keyT [8, 32, r2, r3, r4, r5]) - hV (keyB [8, 32, r2, r3, r4, r5]) + FzF zq [8, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_32 :
    ∀ r2, r2 < 64 → allowed (code3 8 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 32, r2, r3, r4, r5]) - hH (keyL [8, 32, r2, r3, r4, r5]) +
      hV (keyT [8, 32, r2, r3, r4, r5]) - hV (keyB [8, 32, r2, r3, r4, r5]) + FzF zq [8, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_32 = true := by decide +kernel
  simp only [chkB8_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 33, r2, r3, r4, r5]) - hH (keyL [8, 33, r2, r3, r4, r5]) +
      hV (keyT [8, 33, r2, r3, r4, r5]) - hV (keyB [8, 33, r2, r3, r4, r5]) + FzF zq [8, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_33 :
    ∀ r2, r2 < 64 → allowed (code3 8 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 33, r2, r3, r4, r5]) - hH (keyL [8, 33, r2, r3, r4, r5]) +
      hV (keyT [8, 33, r2, r3, r4, r5]) - hV (keyB [8, 33, r2, r3, r4, r5]) + FzF zq [8, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_33 = true := by decide +kernel
  simp only [chkB8_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 34, r2, r3, r4, r5]) - hH (keyL [8, 34, r2, r3, r4, r5]) +
      hV (keyT [8, 34, r2, r3, r4, r5]) - hV (keyB [8, 34, r2, r3, r4, r5]) + FzF zq [8, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_34 :
    ∀ r2, r2 < 64 → allowed (code3 8 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 34, r2, r3, r4, r5]) - hH (keyL [8, 34, r2, r3, r4, r5]) +
      hV (keyT [8, 34, r2, r3, r4, r5]) - hV (keyB [8, 34, r2, r3, r4, r5]) + FzF zq [8, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_34 = true := by decide +kernel
  simp only [chkB8_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 35, r2, r3, r4, r5]) - hH (keyL [8, 35, r2, r3, r4, r5]) +
      hV (keyT [8, 35, r2, r3, r4, r5]) - hV (keyB [8, 35, r2, r3, r4, r5]) + FzF zq [8, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_35 :
    ∀ r2, r2 < 64 → allowed (code3 8 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 35, r2, r3, r4, r5]) - hH (keyL [8, 35, r2, r3, r4, r5]) +
      hV (keyT [8, 35, r2, r3, r4, r5]) - hV (keyB [8, 35, r2, r3, r4, r5]) + FzF zq [8, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_35 = true := by decide +kernel
  simp only [chkB8_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 36, r2, r3, r4, r5]) - hH (keyL [8, 36, r2, r3, r4, r5]) +
      hV (keyT [8, 36, r2, r3, r4, r5]) - hV (keyB [8, 36, r2, r3, r4, r5]) + FzF zq [8, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_36 :
    ∀ r2, r2 < 64 → allowed (code3 8 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 36, r2, r3, r4, r5]) - hH (keyL [8, 36, r2, r3, r4, r5]) +
      hV (keyT [8, 36, r2, r3, r4, r5]) - hV (keyB [8, 36, r2, r3, r4, r5]) + FzF zq [8, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_36 = true := by decide +kernel
  simp only [chkB8_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 37, r2, r3, r4, r5]) - hH (keyL [8, 37, r2, r3, r4, r5]) +
      hV (keyT [8, 37, r2, r3, r4, r5]) - hV (keyB [8, 37, r2, r3, r4, r5]) + FzF zq [8, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_37 :
    ∀ r2, r2 < 64 → allowed (code3 8 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 37, r2, r3, r4, r5]) - hH (keyL [8, 37, r2, r3, r4, r5]) +
      hV (keyT [8, 37, r2, r3, r4, r5]) - hV (keyB [8, 37, r2, r3, r4, r5]) + FzF zq [8, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_37 = true := by decide +kernel
  simp only [chkB8_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 38, r2, r3, r4, r5]) - hH (keyL [8, 38, r2, r3, r4, r5]) +
      hV (keyT [8, 38, r2, r3, r4, r5]) - hV (keyB [8, 38, r2, r3, r4, r5]) + FzF zq [8, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_38 :
    ∀ r2, r2 < 64 → allowed (code3 8 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 38, r2, r3, r4, r5]) - hH (keyL [8, 38, r2, r3, r4, r5]) +
      hV (keyT [8, 38, r2, r3, r4, r5]) - hV (keyB [8, 38, r2, r3, r4, r5]) + FzF zq [8, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_38 = true := by decide +kernel
  simp only [chkB8_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 39, r2, r3, r4, r5]) - hH (keyL [8, 39, r2, r3, r4, r5]) +
      hV (keyT [8, 39, r2, r3, r4, r5]) - hV (keyB [8, 39, r2, r3, r4, r5]) + FzF zq [8, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_39 :
    ∀ r2, r2 < 64 → allowed (code3 8 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 39, r2, r3, r4, r5]) - hH (keyL [8, 39, r2, r3, r4, r5]) +
      hV (keyT [8, 39, r2, r3, r4, r5]) - hV (keyB [8, 39, r2, r3, r4, r5]) + FzF zq [8, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_39 = true := by decide +kernel
  simp only [chkB8_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 40, r2, r3, r4, r5]) - hH (keyL [8, 40, r2, r3, r4, r5]) +
      hV (keyT [8, 40, r2, r3, r4, r5]) - hV (keyB [8, 40, r2, r3, r4, r5]) + FzF zq [8, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_40 :
    ∀ r2, r2 < 64 → allowed (code3 8 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 40, r2, r3, r4, r5]) - hH (keyL [8, 40, r2, r3, r4, r5]) +
      hV (keyT [8, 40, r2, r3, r4, r5]) - hV (keyB [8, 40, r2, r3, r4, r5]) + FzF zq [8, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_40 = true := by decide +kernel
  simp only [chkB8_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 41, r2, r3, r4, r5]) - hH (keyL [8, 41, r2, r3, r4, r5]) +
      hV (keyT [8, 41, r2, r3, r4, r5]) - hV (keyB [8, 41, r2, r3, r4, r5]) + FzF zq [8, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_41 :
    ∀ r2, r2 < 64 → allowed (code3 8 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 41, r2, r3, r4, r5]) - hH (keyL [8, 41, r2, r3, r4, r5]) +
      hV (keyT [8, 41, r2, r3, r4, r5]) - hV (keyB [8, 41, r2, r3, r4, r5]) + FzF zq [8, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_41 = true := by decide +kernel
  simp only [chkB8_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 42, r2, r3, r4, r5]) - hH (keyL [8, 42, r2, r3, r4, r5]) +
      hV (keyT [8, 42, r2, r3, r4, r5]) - hV (keyB [8, 42, r2, r3, r4, r5]) + FzF zq [8, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_42 :
    ∀ r2, r2 < 64 → allowed (code3 8 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 42, r2, r3, r4, r5]) - hH (keyL [8, 42, r2, r3, r4, r5]) +
      hV (keyT [8, 42, r2, r3, r4, r5]) - hV (keyB [8, 42, r2, r3, r4, r5]) + FzF zq [8, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_42 = true := by decide +kernel
  simp only [chkB8_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 43, r2, r3, r4, r5]) - hH (keyL [8, 43, r2, r3, r4, r5]) +
      hV (keyT [8, 43, r2, r3, r4, r5]) - hV (keyB [8, 43, r2, r3, r4, r5]) + FzF zq [8, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_43 :
    ∀ r2, r2 < 64 → allowed (code3 8 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 43, r2, r3, r4, r5]) - hH (keyL [8, 43, r2, r3, r4, r5]) +
      hV (keyT [8, 43, r2, r3, r4, r5]) - hV (keyB [8, 43, r2, r3, r4, r5]) + FzF zq [8, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_43 = true := by decide +kernel
  simp only [chkB8_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 44, r2, r3, r4, r5]) - hH (keyL [8, 44, r2, r3, r4, r5]) +
      hV (keyT [8, 44, r2, r3, r4, r5]) - hV (keyB [8, 44, r2, r3, r4, r5]) + FzF zq [8, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_44 :
    ∀ r2, r2 < 64 → allowed (code3 8 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 44, r2, r3, r4, r5]) - hH (keyL [8, 44, r2, r3, r4, r5]) +
      hV (keyT [8, 44, r2, r3, r4, r5]) - hV (keyB [8, 44, r2, r3, r4, r5]) + FzF zq [8, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_44 = true := by decide +kernel
  simp only [chkB8_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 45, r2, r3, r4, r5]) - hH (keyL [8, 45, r2, r3, r4, r5]) +
      hV (keyT [8, 45, r2, r3, r4, r5]) - hV (keyB [8, 45, r2, r3, r4, r5]) + FzF zq [8, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_45 :
    ∀ r2, r2 < 64 → allowed (code3 8 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 45, r2, r3, r4, r5]) - hH (keyL [8, 45, r2, r3, r4, r5]) +
      hV (keyT [8, 45, r2, r3, r4, r5]) - hV (keyB [8, 45, r2, r3, r4, r5]) + FzF zq [8, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_45 = true := by decide +kernel
  simp only [chkB8_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 46, r2, r3, r4, r5]) - hH (keyL [8, 46, r2, r3, r4, r5]) +
      hV (keyT [8, 46, r2, r3, r4, r5]) - hV (keyB [8, 46, r2, r3, r4, r5]) + FzF zq [8, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_46 :
    ∀ r2, r2 < 64 → allowed (code3 8 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 46, r2, r3, r4, r5]) - hH (keyL [8, 46, r2, r3, r4, r5]) +
      hV (keyT [8, 46, r2, r3, r4, r5]) - hV (keyB [8, 46, r2, r3, r4, r5]) + FzF zq [8, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_46 = true := by decide +kernel
  simp only [chkB8_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 47, r2, r3, r4, r5]) - hH (keyL [8, 47, r2, r3, r4, r5]) +
      hV (keyT [8, 47, r2, r3, r4, r5]) - hV (keyB [8, 47, r2, r3, r4, r5]) + FzF zq [8, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_47 :
    ∀ r2, r2 < 64 → allowed (code3 8 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 47, r2, r3, r4, r5]) - hH (keyL [8, 47, r2, r3, r4, r5]) +
      hV (keyT [8, 47, r2, r3, r4, r5]) - hV (keyB [8, 47, r2, r3, r4, r5]) + FzF zq [8, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_47 = true := by decide +kernel
  simp only [chkB8_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 48, r2, r3, r4, r5]) - hH (keyL [8, 48, r2, r3, r4, r5]) +
      hV (keyT [8, 48, r2, r3, r4, r5]) - hV (keyB [8, 48, r2, r3, r4, r5]) + FzF zq [8, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_48 :
    ∀ r2, r2 < 64 → allowed (code3 8 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 48, r2, r3, r4, r5]) - hH (keyL [8, 48, r2, r3, r4, r5]) +
      hV (keyT [8, 48, r2, r3, r4, r5]) - hV (keyB [8, 48, r2, r3, r4, r5]) + FzF zq [8, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_48 = true := by decide +kernel
  simp only [chkB8_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 49, r2, r3, r4, r5]) - hH (keyL [8, 49, r2, r3, r4, r5]) +
      hV (keyT [8, 49, r2, r3, r4, r5]) - hV (keyB [8, 49, r2, r3, r4, r5]) + FzF zq [8, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_49 :
    ∀ r2, r2 < 64 → allowed (code3 8 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 49, r2, r3, r4, r5]) - hH (keyL [8, 49, r2, r3, r4, r5]) +
      hV (keyT [8, 49, r2, r3, r4, r5]) - hV (keyB [8, 49, r2, r3, r4, r5]) + FzF zq [8, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_49 = true := by decide +kernel
  simp only [chkB8_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 50, r2, r3, r4, r5]) - hH (keyL [8, 50, r2, r3, r4, r5]) +
      hV (keyT [8, 50, r2, r3, r4, r5]) - hV (keyB [8, 50, r2, r3, r4, r5]) + FzF zq [8, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_50 :
    ∀ r2, r2 < 64 → allowed (code3 8 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 50, r2, r3, r4, r5]) - hH (keyL [8, 50, r2, r3, r4, r5]) +
      hV (keyT [8, 50, r2, r3, r4, r5]) - hV (keyB [8, 50, r2, r3, r4, r5]) + FzF zq [8, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_50 = true := by decide +kernel
  simp only [chkB8_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 51, r2, r3, r4, r5]) - hH (keyL [8, 51, r2, r3, r4, r5]) +
      hV (keyT [8, 51, r2, r3, r4, r5]) - hV (keyB [8, 51, r2, r3, r4, r5]) + FzF zq [8, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_51 :
    ∀ r2, r2 < 64 → allowed (code3 8 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 51, r2, r3, r4, r5]) - hH (keyL [8, 51, r2, r3, r4, r5]) +
      hV (keyT [8, 51, r2, r3, r4, r5]) - hV (keyB [8, 51, r2, r3, r4, r5]) + FzF zq [8, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_51 = true := by decide +kernel
  simp only [chkB8_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 52, r2, r3, r4, r5]) - hH (keyL [8, 52, r2, r3, r4, r5]) +
      hV (keyT [8, 52, r2, r3, r4, r5]) - hV (keyB [8, 52, r2, r3, r4, r5]) + FzF zq [8, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_52 :
    ∀ r2, r2 < 64 → allowed (code3 8 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 52, r2, r3, r4, r5]) - hH (keyL [8, 52, r2, r3, r4, r5]) +
      hV (keyT [8, 52, r2, r3, r4, r5]) - hV (keyB [8, 52, r2, r3, r4, r5]) + FzF zq [8, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_52 = true := by decide +kernel
  simp only [chkB8_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 53, r2, r3, r4, r5]) - hH (keyL [8, 53, r2, r3, r4, r5]) +
      hV (keyT [8, 53, r2, r3, r4, r5]) - hV (keyB [8, 53, r2, r3, r4, r5]) + FzF zq [8, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_53 :
    ∀ r2, r2 < 64 → allowed (code3 8 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 53, r2, r3, r4, r5]) - hH (keyL [8, 53, r2, r3, r4, r5]) +
      hV (keyT [8, 53, r2, r3, r4, r5]) - hV (keyB [8, 53, r2, r3, r4, r5]) + FzF zq [8, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_53 = true := by decide +kernel
  simp only [chkB8_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 54, r2, r3, r4, r5]) - hH (keyL [8, 54, r2, r3, r4, r5]) +
      hV (keyT [8, 54, r2, r3, r4, r5]) - hV (keyB [8, 54, r2, r3, r4, r5]) + FzF zq [8, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_54 :
    ∀ r2, r2 < 64 → allowed (code3 8 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 54, r2, r3, r4, r5]) - hH (keyL [8, 54, r2, r3, r4, r5]) +
      hV (keyT [8, 54, r2, r3, r4, r5]) - hV (keyB [8, 54, r2, r3, r4, r5]) + FzF zq [8, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_54 = true := by decide +kernel
  simp only [chkB8_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 55, r2, r3, r4, r5]) - hH (keyL [8, 55, r2, r3, r4, r5]) +
      hV (keyT [8, 55, r2, r3, r4, r5]) - hV (keyB [8, 55, r2, r3, r4, r5]) + FzF zq [8, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_55 :
    ∀ r2, r2 < 64 → allowed (code3 8 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 55, r2, r3, r4, r5]) - hH (keyL [8, 55, r2, r3, r4, r5]) +
      hV (keyT [8, 55, r2, r3, r4, r5]) - hV (keyB [8, 55, r2, r3, r4, r5]) + FzF zq [8, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_55 = true := by decide +kernel
  simp only [chkB8_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 56, r2, r3, r4, r5]) - hH (keyL [8, 56, r2, r3, r4, r5]) +
      hV (keyT [8, 56, r2, r3, r4, r5]) - hV (keyB [8, 56, r2, r3, r4, r5]) + FzF zq [8, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_56 :
    ∀ r2, r2 < 64 → allowed (code3 8 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 56, r2, r3, r4, r5]) - hH (keyL [8, 56, r2, r3, r4, r5]) +
      hV (keyT [8, 56, r2, r3, r4, r5]) - hV (keyB [8, 56, r2, r3, r4, r5]) + FzF zq [8, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_56 = true := by decide +kernel
  simp only [chkB8_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 57, r2, r3, r4, r5]) - hH (keyL [8, 57, r2, r3, r4, r5]) +
      hV (keyT [8, 57, r2, r3, r4, r5]) - hV (keyB [8, 57, r2, r3, r4, r5]) + FzF zq [8, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_57 :
    ∀ r2, r2 < 64 → allowed (code3 8 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 57, r2, r3, r4, r5]) - hH (keyL [8, 57, r2, r3, r4, r5]) +
      hV (keyT [8, 57, r2, r3, r4, r5]) - hV (keyB [8, 57, r2, r3, r4, r5]) + FzF zq [8, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_57 = true := by decide +kernel
  simp only [chkB8_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 58, r2, r3, r4, r5]) - hH (keyL [8, 58, r2, r3, r4, r5]) +
      hV (keyT [8, 58, r2, r3, r4, r5]) - hV (keyB [8, 58, r2, r3, r4, r5]) + FzF zq [8, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_58 :
    ∀ r2, r2 < 64 → allowed (code3 8 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 58, r2, r3, r4, r5]) - hH (keyL [8, 58, r2, r3, r4, r5]) +
      hV (keyT [8, 58, r2, r3, r4, r5]) - hV (keyB [8, 58, r2, r3, r4, r5]) + FzF zq [8, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_58 = true := by decide +kernel
  simp only [chkB8_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 59, r2, r3, r4, r5]) - hH (keyL [8, 59, r2, r3, r4, r5]) +
      hV (keyT [8, 59, r2, r3, r4, r5]) - hV (keyB [8, 59, r2, r3, r4, r5]) + FzF zq [8, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_59 :
    ∀ r2, r2 < 64 → allowed (code3 8 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 59, r2, r3, r4, r5]) - hH (keyL [8, 59, r2, r3, r4, r5]) +
      hV (keyT [8, 59, r2, r3, r4, r5]) - hV (keyB [8, 59, r2, r3, r4, r5]) + FzF zq [8, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_59 = true := by decide +kernel
  simp only [chkB8_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 60, r2, r3, r4, r5]) - hH (keyL [8, 60, r2, r3, r4, r5]) +
      hV (keyT [8, 60, r2, r3, r4, r5]) - hV (keyB [8, 60, r2, r3, r4, r5]) + FzF zq [8, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_60 :
    ∀ r2, r2 < 64 → allowed (code3 8 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 60, r2, r3, r4, r5]) - hH (keyL [8, 60, r2, r3, r4, r5]) +
      hV (keyT [8, 60, r2, r3, r4, r5]) - hV (keyB [8, 60, r2, r3, r4, r5]) + FzF zq [8, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_60 = true := by decide +kernel
  simp only [chkB8_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 61, r2, r3, r4, r5]) - hH (keyL [8, 61, r2, r3, r4, r5]) +
      hV (keyT [8, 61, r2, r3, r4, r5]) - hV (keyB [8, 61, r2, r3, r4, r5]) + FzF zq [8, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_61 :
    ∀ r2, r2 < 64 → allowed (code3 8 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 61, r2, r3, r4, r5]) - hH (keyL [8, 61, r2, r3, r4, r5]) +
      hV (keyT [8, 61, r2, r3, r4, r5]) - hV (keyB [8, 61, r2, r3, r4, r5]) + FzF zq [8, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_61 = true := by decide +kernel
  simp only [chkB8_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 62, r2, r3, r4, r5]) - hH (keyL [8, 62, r2, r3, r4, r5]) +
      hV (keyT [8, 62, r2, r3, r4, r5]) - hV (keyB [8, 62, r2, r3, r4, r5]) + FzF zq [8, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_62 :
    ∀ r2, r2 < 64 → allowed (code3 8 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 62, r2, r3, r4, r5]) - hH (keyL [8, 62, r2, r3, r4, r5]) +
      hV (keyT [8, 62, r2, r3, r4, r5]) - hV (keyB [8, 62, r2, r3, r4, r5]) + FzF zq [8, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_62 = true := by decide +kernel
  simp only [chkB8_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB8_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 8 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [8, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 63, r2, r3, r4, r5]) - hH (keyL [8, 63, r2, r3, r4, r5]) +
      hV (keyT [8, 63, r2, r3, r4, r5]) - hV (keyB [8, 63, r2, r3, r4, r5]) + FzF zq [8, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk8_63 :
    ∀ r2, r2 < 64 → allowed (code3 8 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, 63, r2, r3, r4, r5]) - hH (keyL [8, 63, r2, r3, r4, r5]) +
      hV (keyT [8, 63, r2, r3, r4, r5]) - hV (keyB [8, 63, r2, r3, r4, r5]) + FzF zq [8, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB8_63 = true := by decide +kernel
  simp only [chkB8_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 8 satisfies the certificate inequality. -/
theorem chk8 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 8 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [8, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [8, r1, r2, r3, r4, r5]) - hH (keyL [8, r1, r2, r3, r4, r5]) +
      hV (keyT [8, r1, r2, r3, r4, r5]) - hV (keyB [8, r1, r2, r3, r4, r5]) + FzF zq [8, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk8_0
  · exact chk8_1
  · exact chk8_2
  · exact chk8_3
  · exact chk8_4
  · exact chk8_5
  · exact chk8_6
  · exact chk8_7
  · exact chk8_8
  · exact chk8_9
  · exact chk8_10
  · exact chk8_11
  · exact chk8_12
  · exact chk8_13
  · exact chk8_14
  · exact chk8_15
  · exact chk8_16
  · exact chk8_17
  · exact chk8_18
  · exact chk8_19
  · exact chk8_20
  · exact chk8_21
  · exact chk8_22
  · exact chk8_23
  · exact chk8_24
  · exact chk8_25
  · exact chk8_26
  · exact chk8_27
  · exact chk8_28
  · exact chk8_29
  · exact chk8_30
  · exact chk8_31
  · exact chk8_32
  · exact chk8_33
  · exact chk8_34
  · exact chk8_35
  · exact chk8_36
  · exact chk8_37
  · exact chk8_38
  · exact chk8_39
  · exact chk8_40
  · exact chk8_41
  · exact chk8_42
  · exact chk8_43
  · exact chk8_44
  · exact chk8_45
  · exact chk8_46
  · exact chk8_47
  · exact chk8_48
  · exact chk8_49
  · exact chk8_50
  · exact chk8_51
  · exact chk8_52
  · exact chk8_53
  · exact chk8_54
  · exact chk8_55
  · exact chk8_56
  · exact chk8_57
  · exact chk8_58
  · exact chk8_59
  · exact chk8_60
  · exact chk8_61
  · exact chk8_62
  · exact chk8_63

end ThinCoupled.Proto6
