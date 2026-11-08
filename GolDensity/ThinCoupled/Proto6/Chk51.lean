import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB51_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 0, r2, r3, r4, r5]) - hH (keyL [51, 0, r2, r3, r4, r5]) +
      hV (keyT [51, 0, r2, r3, r4, r5]) - hV (keyB [51, 0, r2, r3, r4, r5]) + FzF zq [51, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_0 :
    ∀ r2, r2 < 64 → allowed (code3 51 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 0, r2, r3, r4, r5]) - hH (keyL [51, 0, r2, r3, r4, r5]) +
      hV (keyT [51, 0, r2, r3, r4, r5]) - hV (keyB [51, 0, r2, r3, r4, r5]) + FzF zq [51, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_0 = true := by decide +kernel
  simp only [chkB51_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 1, r2, r3, r4, r5]) - hH (keyL [51, 1, r2, r3, r4, r5]) +
      hV (keyT [51, 1, r2, r3, r4, r5]) - hV (keyB [51, 1, r2, r3, r4, r5]) + FzF zq [51, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_1 :
    ∀ r2, r2 < 64 → allowed (code3 51 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 1, r2, r3, r4, r5]) - hH (keyL [51, 1, r2, r3, r4, r5]) +
      hV (keyT [51, 1, r2, r3, r4, r5]) - hV (keyB [51, 1, r2, r3, r4, r5]) + FzF zq [51, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_1 = true := by decide +kernel
  simp only [chkB51_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 2, r2, r3, r4, r5]) - hH (keyL [51, 2, r2, r3, r4, r5]) +
      hV (keyT [51, 2, r2, r3, r4, r5]) - hV (keyB [51, 2, r2, r3, r4, r5]) + FzF zq [51, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_2 :
    ∀ r2, r2 < 64 → allowed (code3 51 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 2, r2, r3, r4, r5]) - hH (keyL [51, 2, r2, r3, r4, r5]) +
      hV (keyT [51, 2, r2, r3, r4, r5]) - hV (keyB [51, 2, r2, r3, r4, r5]) + FzF zq [51, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_2 = true := by decide +kernel
  simp only [chkB51_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 3, r2, r3, r4, r5]) - hH (keyL [51, 3, r2, r3, r4, r5]) +
      hV (keyT [51, 3, r2, r3, r4, r5]) - hV (keyB [51, 3, r2, r3, r4, r5]) + FzF zq [51, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_3 :
    ∀ r2, r2 < 64 → allowed (code3 51 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 3, r2, r3, r4, r5]) - hH (keyL [51, 3, r2, r3, r4, r5]) +
      hV (keyT [51, 3, r2, r3, r4, r5]) - hV (keyB [51, 3, r2, r3, r4, r5]) + FzF zq [51, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_3 = true := by decide +kernel
  simp only [chkB51_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 4, r2, r3, r4, r5]) - hH (keyL [51, 4, r2, r3, r4, r5]) +
      hV (keyT [51, 4, r2, r3, r4, r5]) - hV (keyB [51, 4, r2, r3, r4, r5]) + FzF zq [51, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_4 :
    ∀ r2, r2 < 64 → allowed (code3 51 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 4, r2, r3, r4, r5]) - hH (keyL [51, 4, r2, r3, r4, r5]) +
      hV (keyT [51, 4, r2, r3, r4, r5]) - hV (keyB [51, 4, r2, r3, r4, r5]) + FzF zq [51, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_4 = true := by decide +kernel
  simp only [chkB51_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 5, r2, r3, r4, r5]) - hH (keyL [51, 5, r2, r3, r4, r5]) +
      hV (keyT [51, 5, r2, r3, r4, r5]) - hV (keyB [51, 5, r2, r3, r4, r5]) + FzF zq [51, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_5 :
    ∀ r2, r2 < 64 → allowed (code3 51 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 5, r2, r3, r4, r5]) - hH (keyL [51, 5, r2, r3, r4, r5]) +
      hV (keyT [51, 5, r2, r3, r4, r5]) - hV (keyB [51, 5, r2, r3, r4, r5]) + FzF zq [51, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_5 = true := by decide +kernel
  simp only [chkB51_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 6, r2, r3, r4, r5]) - hH (keyL [51, 6, r2, r3, r4, r5]) +
      hV (keyT [51, 6, r2, r3, r4, r5]) - hV (keyB [51, 6, r2, r3, r4, r5]) + FzF zq [51, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_6 :
    ∀ r2, r2 < 64 → allowed (code3 51 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 6, r2, r3, r4, r5]) - hH (keyL [51, 6, r2, r3, r4, r5]) +
      hV (keyT [51, 6, r2, r3, r4, r5]) - hV (keyB [51, 6, r2, r3, r4, r5]) + FzF zq [51, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_6 = true := by decide +kernel
  simp only [chkB51_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 7, r2, r3, r4, r5]) - hH (keyL [51, 7, r2, r3, r4, r5]) +
      hV (keyT [51, 7, r2, r3, r4, r5]) - hV (keyB [51, 7, r2, r3, r4, r5]) + FzF zq [51, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_7 :
    ∀ r2, r2 < 64 → allowed (code3 51 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 7, r2, r3, r4, r5]) - hH (keyL [51, 7, r2, r3, r4, r5]) +
      hV (keyT [51, 7, r2, r3, r4, r5]) - hV (keyB [51, 7, r2, r3, r4, r5]) + FzF zq [51, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_7 = true := by decide +kernel
  simp only [chkB51_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 8, r2, r3, r4, r5]) - hH (keyL [51, 8, r2, r3, r4, r5]) +
      hV (keyT [51, 8, r2, r3, r4, r5]) - hV (keyB [51, 8, r2, r3, r4, r5]) + FzF zq [51, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_8 :
    ∀ r2, r2 < 64 → allowed (code3 51 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 8, r2, r3, r4, r5]) - hH (keyL [51, 8, r2, r3, r4, r5]) +
      hV (keyT [51, 8, r2, r3, r4, r5]) - hV (keyB [51, 8, r2, r3, r4, r5]) + FzF zq [51, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_8 = true := by decide +kernel
  simp only [chkB51_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 9, r2, r3, r4, r5]) - hH (keyL [51, 9, r2, r3, r4, r5]) +
      hV (keyT [51, 9, r2, r3, r4, r5]) - hV (keyB [51, 9, r2, r3, r4, r5]) + FzF zq [51, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_9 :
    ∀ r2, r2 < 64 → allowed (code3 51 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 9, r2, r3, r4, r5]) - hH (keyL [51, 9, r2, r3, r4, r5]) +
      hV (keyT [51, 9, r2, r3, r4, r5]) - hV (keyB [51, 9, r2, r3, r4, r5]) + FzF zq [51, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_9 = true := by decide +kernel
  simp only [chkB51_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 10, r2, r3, r4, r5]) - hH (keyL [51, 10, r2, r3, r4, r5]) +
      hV (keyT [51, 10, r2, r3, r4, r5]) - hV (keyB [51, 10, r2, r3, r4, r5]) + FzF zq [51, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_10 :
    ∀ r2, r2 < 64 → allowed (code3 51 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 10, r2, r3, r4, r5]) - hH (keyL [51, 10, r2, r3, r4, r5]) +
      hV (keyT [51, 10, r2, r3, r4, r5]) - hV (keyB [51, 10, r2, r3, r4, r5]) + FzF zq [51, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_10 = true := by decide +kernel
  simp only [chkB51_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 11, r2, r3, r4, r5]) - hH (keyL [51, 11, r2, r3, r4, r5]) +
      hV (keyT [51, 11, r2, r3, r4, r5]) - hV (keyB [51, 11, r2, r3, r4, r5]) + FzF zq [51, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_11 :
    ∀ r2, r2 < 64 → allowed (code3 51 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 11, r2, r3, r4, r5]) - hH (keyL [51, 11, r2, r3, r4, r5]) +
      hV (keyT [51, 11, r2, r3, r4, r5]) - hV (keyB [51, 11, r2, r3, r4, r5]) + FzF zq [51, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_11 = true := by decide +kernel
  simp only [chkB51_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 12, r2, r3, r4, r5]) - hH (keyL [51, 12, r2, r3, r4, r5]) +
      hV (keyT [51, 12, r2, r3, r4, r5]) - hV (keyB [51, 12, r2, r3, r4, r5]) + FzF zq [51, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_12 :
    ∀ r2, r2 < 64 → allowed (code3 51 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 12, r2, r3, r4, r5]) - hH (keyL [51, 12, r2, r3, r4, r5]) +
      hV (keyT [51, 12, r2, r3, r4, r5]) - hV (keyB [51, 12, r2, r3, r4, r5]) + FzF zq [51, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_12 = true := by decide +kernel
  simp only [chkB51_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 13, r2, r3, r4, r5]) - hH (keyL [51, 13, r2, r3, r4, r5]) +
      hV (keyT [51, 13, r2, r3, r4, r5]) - hV (keyB [51, 13, r2, r3, r4, r5]) + FzF zq [51, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_13 :
    ∀ r2, r2 < 64 → allowed (code3 51 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 13, r2, r3, r4, r5]) - hH (keyL [51, 13, r2, r3, r4, r5]) +
      hV (keyT [51, 13, r2, r3, r4, r5]) - hV (keyB [51, 13, r2, r3, r4, r5]) + FzF zq [51, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_13 = true := by decide +kernel
  simp only [chkB51_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 14, r2, r3, r4, r5]) - hH (keyL [51, 14, r2, r3, r4, r5]) +
      hV (keyT [51, 14, r2, r3, r4, r5]) - hV (keyB [51, 14, r2, r3, r4, r5]) + FzF zq [51, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_14 :
    ∀ r2, r2 < 64 → allowed (code3 51 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 14, r2, r3, r4, r5]) - hH (keyL [51, 14, r2, r3, r4, r5]) +
      hV (keyT [51, 14, r2, r3, r4, r5]) - hV (keyB [51, 14, r2, r3, r4, r5]) + FzF zq [51, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_14 = true := by decide +kernel
  simp only [chkB51_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 15, r2, r3, r4, r5]) - hH (keyL [51, 15, r2, r3, r4, r5]) +
      hV (keyT [51, 15, r2, r3, r4, r5]) - hV (keyB [51, 15, r2, r3, r4, r5]) + FzF zq [51, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_15 :
    ∀ r2, r2 < 64 → allowed (code3 51 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 15, r2, r3, r4, r5]) - hH (keyL [51, 15, r2, r3, r4, r5]) +
      hV (keyT [51, 15, r2, r3, r4, r5]) - hV (keyB [51, 15, r2, r3, r4, r5]) + FzF zq [51, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_15 = true := by decide +kernel
  simp only [chkB51_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 16, r2, r3, r4, r5]) - hH (keyL [51, 16, r2, r3, r4, r5]) +
      hV (keyT [51, 16, r2, r3, r4, r5]) - hV (keyB [51, 16, r2, r3, r4, r5]) + FzF zq [51, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_16 :
    ∀ r2, r2 < 64 → allowed (code3 51 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 16, r2, r3, r4, r5]) - hH (keyL [51, 16, r2, r3, r4, r5]) +
      hV (keyT [51, 16, r2, r3, r4, r5]) - hV (keyB [51, 16, r2, r3, r4, r5]) + FzF zq [51, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_16 = true := by decide +kernel
  simp only [chkB51_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 17, r2, r3, r4, r5]) - hH (keyL [51, 17, r2, r3, r4, r5]) +
      hV (keyT [51, 17, r2, r3, r4, r5]) - hV (keyB [51, 17, r2, r3, r4, r5]) + FzF zq [51, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_17 :
    ∀ r2, r2 < 64 → allowed (code3 51 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 17, r2, r3, r4, r5]) - hH (keyL [51, 17, r2, r3, r4, r5]) +
      hV (keyT [51, 17, r2, r3, r4, r5]) - hV (keyB [51, 17, r2, r3, r4, r5]) + FzF zq [51, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_17 = true := by decide +kernel
  simp only [chkB51_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 18, r2, r3, r4, r5]) - hH (keyL [51, 18, r2, r3, r4, r5]) +
      hV (keyT [51, 18, r2, r3, r4, r5]) - hV (keyB [51, 18, r2, r3, r4, r5]) + FzF zq [51, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_18 :
    ∀ r2, r2 < 64 → allowed (code3 51 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 18, r2, r3, r4, r5]) - hH (keyL [51, 18, r2, r3, r4, r5]) +
      hV (keyT [51, 18, r2, r3, r4, r5]) - hV (keyB [51, 18, r2, r3, r4, r5]) + FzF zq [51, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_18 = true := by decide +kernel
  simp only [chkB51_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 19, r2, r3, r4, r5]) - hH (keyL [51, 19, r2, r3, r4, r5]) +
      hV (keyT [51, 19, r2, r3, r4, r5]) - hV (keyB [51, 19, r2, r3, r4, r5]) + FzF zq [51, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_19 :
    ∀ r2, r2 < 64 → allowed (code3 51 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 19, r2, r3, r4, r5]) - hH (keyL [51, 19, r2, r3, r4, r5]) +
      hV (keyT [51, 19, r2, r3, r4, r5]) - hV (keyB [51, 19, r2, r3, r4, r5]) + FzF zq [51, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_19 = true := by decide +kernel
  simp only [chkB51_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 20, r2, r3, r4, r5]) - hH (keyL [51, 20, r2, r3, r4, r5]) +
      hV (keyT [51, 20, r2, r3, r4, r5]) - hV (keyB [51, 20, r2, r3, r4, r5]) + FzF zq [51, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_20 :
    ∀ r2, r2 < 64 → allowed (code3 51 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 20, r2, r3, r4, r5]) - hH (keyL [51, 20, r2, r3, r4, r5]) +
      hV (keyT [51, 20, r2, r3, r4, r5]) - hV (keyB [51, 20, r2, r3, r4, r5]) + FzF zq [51, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_20 = true := by decide +kernel
  simp only [chkB51_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 21, r2, r3, r4, r5]) - hH (keyL [51, 21, r2, r3, r4, r5]) +
      hV (keyT [51, 21, r2, r3, r4, r5]) - hV (keyB [51, 21, r2, r3, r4, r5]) + FzF zq [51, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_21 :
    ∀ r2, r2 < 64 → allowed (code3 51 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 21, r2, r3, r4, r5]) - hH (keyL [51, 21, r2, r3, r4, r5]) +
      hV (keyT [51, 21, r2, r3, r4, r5]) - hV (keyB [51, 21, r2, r3, r4, r5]) + FzF zq [51, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_21 = true := by decide +kernel
  simp only [chkB51_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 22, r2, r3, r4, r5]) - hH (keyL [51, 22, r2, r3, r4, r5]) +
      hV (keyT [51, 22, r2, r3, r4, r5]) - hV (keyB [51, 22, r2, r3, r4, r5]) + FzF zq [51, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_22 :
    ∀ r2, r2 < 64 → allowed (code3 51 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 22, r2, r3, r4, r5]) - hH (keyL [51, 22, r2, r3, r4, r5]) +
      hV (keyT [51, 22, r2, r3, r4, r5]) - hV (keyB [51, 22, r2, r3, r4, r5]) + FzF zq [51, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_22 = true := by decide +kernel
  simp only [chkB51_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 23, r2, r3, r4, r5]) - hH (keyL [51, 23, r2, r3, r4, r5]) +
      hV (keyT [51, 23, r2, r3, r4, r5]) - hV (keyB [51, 23, r2, r3, r4, r5]) + FzF zq [51, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_23 :
    ∀ r2, r2 < 64 → allowed (code3 51 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 23, r2, r3, r4, r5]) - hH (keyL [51, 23, r2, r3, r4, r5]) +
      hV (keyT [51, 23, r2, r3, r4, r5]) - hV (keyB [51, 23, r2, r3, r4, r5]) + FzF zq [51, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_23 = true := by decide +kernel
  simp only [chkB51_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 24, r2, r3, r4, r5]) - hH (keyL [51, 24, r2, r3, r4, r5]) +
      hV (keyT [51, 24, r2, r3, r4, r5]) - hV (keyB [51, 24, r2, r3, r4, r5]) + FzF zq [51, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_24 :
    ∀ r2, r2 < 64 → allowed (code3 51 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 24, r2, r3, r4, r5]) - hH (keyL [51, 24, r2, r3, r4, r5]) +
      hV (keyT [51, 24, r2, r3, r4, r5]) - hV (keyB [51, 24, r2, r3, r4, r5]) + FzF zq [51, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_24 = true := by decide +kernel
  simp only [chkB51_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 25, r2, r3, r4, r5]) - hH (keyL [51, 25, r2, r3, r4, r5]) +
      hV (keyT [51, 25, r2, r3, r4, r5]) - hV (keyB [51, 25, r2, r3, r4, r5]) + FzF zq [51, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_25 :
    ∀ r2, r2 < 64 → allowed (code3 51 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 25, r2, r3, r4, r5]) - hH (keyL [51, 25, r2, r3, r4, r5]) +
      hV (keyT [51, 25, r2, r3, r4, r5]) - hV (keyB [51, 25, r2, r3, r4, r5]) + FzF zq [51, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_25 = true := by decide +kernel
  simp only [chkB51_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 26, r2, r3, r4, r5]) - hH (keyL [51, 26, r2, r3, r4, r5]) +
      hV (keyT [51, 26, r2, r3, r4, r5]) - hV (keyB [51, 26, r2, r3, r4, r5]) + FzF zq [51, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_26 :
    ∀ r2, r2 < 64 → allowed (code3 51 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 26, r2, r3, r4, r5]) - hH (keyL [51, 26, r2, r3, r4, r5]) +
      hV (keyT [51, 26, r2, r3, r4, r5]) - hV (keyB [51, 26, r2, r3, r4, r5]) + FzF zq [51, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_26 = true := by decide +kernel
  simp only [chkB51_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 27, r2, r3, r4, r5]) - hH (keyL [51, 27, r2, r3, r4, r5]) +
      hV (keyT [51, 27, r2, r3, r4, r5]) - hV (keyB [51, 27, r2, r3, r4, r5]) + FzF zq [51, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_27 :
    ∀ r2, r2 < 64 → allowed (code3 51 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 27, r2, r3, r4, r5]) - hH (keyL [51, 27, r2, r3, r4, r5]) +
      hV (keyT [51, 27, r2, r3, r4, r5]) - hV (keyB [51, 27, r2, r3, r4, r5]) + FzF zq [51, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_27 = true := by decide +kernel
  simp only [chkB51_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 28, r2, r3, r4, r5]) - hH (keyL [51, 28, r2, r3, r4, r5]) +
      hV (keyT [51, 28, r2, r3, r4, r5]) - hV (keyB [51, 28, r2, r3, r4, r5]) + FzF zq [51, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_28 :
    ∀ r2, r2 < 64 → allowed (code3 51 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 28, r2, r3, r4, r5]) - hH (keyL [51, 28, r2, r3, r4, r5]) +
      hV (keyT [51, 28, r2, r3, r4, r5]) - hV (keyB [51, 28, r2, r3, r4, r5]) + FzF zq [51, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_28 = true := by decide +kernel
  simp only [chkB51_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 29, r2, r3, r4, r5]) - hH (keyL [51, 29, r2, r3, r4, r5]) +
      hV (keyT [51, 29, r2, r3, r4, r5]) - hV (keyB [51, 29, r2, r3, r4, r5]) + FzF zq [51, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_29 :
    ∀ r2, r2 < 64 → allowed (code3 51 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 29, r2, r3, r4, r5]) - hH (keyL [51, 29, r2, r3, r4, r5]) +
      hV (keyT [51, 29, r2, r3, r4, r5]) - hV (keyB [51, 29, r2, r3, r4, r5]) + FzF zq [51, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_29 = true := by decide +kernel
  simp only [chkB51_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 30, r2, r3, r4, r5]) - hH (keyL [51, 30, r2, r3, r4, r5]) +
      hV (keyT [51, 30, r2, r3, r4, r5]) - hV (keyB [51, 30, r2, r3, r4, r5]) + FzF zq [51, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_30 :
    ∀ r2, r2 < 64 → allowed (code3 51 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 30, r2, r3, r4, r5]) - hH (keyL [51, 30, r2, r3, r4, r5]) +
      hV (keyT [51, 30, r2, r3, r4, r5]) - hV (keyB [51, 30, r2, r3, r4, r5]) + FzF zq [51, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_30 = true := by decide +kernel
  simp only [chkB51_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 31, r2, r3, r4, r5]) - hH (keyL [51, 31, r2, r3, r4, r5]) +
      hV (keyT [51, 31, r2, r3, r4, r5]) - hV (keyB [51, 31, r2, r3, r4, r5]) + FzF zq [51, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_31 :
    ∀ r2, r2 < 64 → allowed (code3 51 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 31, r2, r3, r4, r5]) - hH (keyL [51, 31, r2, r3, r4, r5]) +
      hV (keyT [51, 31, r2, r3, r4, r5]) - hV (keyB [51, 31, r2, r3, r4, r5]) + FzF zq [51, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_31 = true := by decide +kernel
  simp only [chkB51_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 32, r2, r3, r4, r5]) - hH (keyL [51, 32, r2, r3, r4, r5]) +
      hV (keyT [51, 32, r2, r3, r4, r5]) - hV (keyB [51, 32, r2, r3, r4, r5]) + FzF zq [51, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_32 :
    ∀ r2, r2 < 64 → allowed (code3 51 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 32, r2, r3, r4, r5]) - hH (keyL [51, 32, r2, r3, r4, r5]) +
      hV (keyT [51, 32, r2, r3, r4, r5]) - hV (keyB [51, 32, r2, r3, r4, r5]) + FzF zq [51, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_32 = true := by decide +kernel
  simp only [chkB51_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 33, r2, r3, r4, r5]) - hH (keyL [51, 33, r2, r3, r4, r5]) +
      hV (keyT [51, 33, r2, r3, r4, r5]) - hV (keyB [51, 33, r2, r3, r4, r5]) + FzF zq [51, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_33 :
    ∀ r2, r2 < 64 → allowed (code3 51 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 33, r2, r3, r4, r5]) - hH (keyL [51, 33, r2, r3, r4, r5]) +
      hV (keyT [51, 33, r2, r3, r4, r5]) - hV (keyB [51, 33, r2, r3, r4, r5]) + FzF zq [51, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_33 = true := by decide +kernel
  simp only [chkB51_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 34, r2, r3, r4, r5]) - hH (keyL [51, 34, r2, r3, r4, r5]) +
      hV (keyT [51, 34, r2, r3, r4, r5]) - hV (keyB [51, 34, r2, r3, r4, r5]) + FzF zq [51, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_34 :
    ∀ r2, r2 < 64 → allowed (code3 51 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 34, r2, r3, r4, r5]) - hH (keyL [51, 34, r2, r3, r4, r5]) +
      hV (keyT [51, 34, r2, r3, r4, r5]) - hV (keyB [51, 34, r2, r3, r4, r5]) + FzF zq [51, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_34 = true := by decide +kernel
  simp only [chkB51_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 35, r2, r3, r4, r5]) - hH (keyL [51, 35, r2, r3, r4, r5]) +
      hV (keyT [51, 35, r2, r3, r4, r5]) - hV (keyB [51, 35, r2, r3, r4, r5]) + FzF zq [51, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_35 :
    ∀ r2, r2 < 64 → allowed (code3 51 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 35, r2, r3, r4, r5]) - hH (keyL [51, 35, r2, r3, r4, r5]) +
      hV (keyT [51, 35, r2, r3, r4, r5]) - hV (keyB [51, 35, r2, r3, r4, r5]) + FzF zq [51, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_35 = true := by decide +kernel
  simp only [chkB51_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 36, r2, r3, r4, r5]) - hH (keyL [51, 36, r2, r3, r4, r5]) +
      hV (keyT [51, 36, r2, r3, r4, r5]) - hV (keyB [51, 36, r2, r3, r4, r5]) + FzF zq [51, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_36 :
    ∀ r2, r2 < 64 → allowed (code3 51 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 36, r2, r3, r4, r5]) - hH (keyL [51, 36, r2, r3, r4, r5]) +
      hV (keyT [51, 36, r2, r3, r4, r5]) - hV (keyB [51, 36, r2, r3, r4, r5]) + FzF zq [51, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_36 = true := by decide +kernel
  simp only [chkB51_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 37, r2, r3, r4, r5]) - hH (keyL [51, 37, r2, r3, r4, r5]) +
      hV (keyT [51, 37, r2, r3, r4, r5]) - hV (keyB [51, 37, r2, r3, r4, r5]) + FzF zq [51, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_37 :
    ∀ r2, r2 < 64 → allowed (code3 51 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 37, r2, r3, r4, r5]) - hH (keyL [51, 37, r2, r3, r4, r5]) +
      hV (keyT [51, 37, r2, r3, r4, r5]) - hV (keyB [51, 37, r2, r3, r4, r5]) + FzF zq [51, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_37 = true := by decide +kernel
  simp only [chkB51_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 38, r2, r3, r4, r5]) - hH (keyL [51, 38, r2, r3, r4, r5]) +
      hV (keyT [51, 38, r2, r3, r4, r5]) - hV (keyB [51, 38, r2, r3, r4, r5]) + FzF zq [51, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_38 :
    ∀ r2, r2 < 64 → allowed (code3 51 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 38, r2, r3, r4, r5]) - hH (keyL [51, 38, r2, r3, r4, r5]) +
      hV (keyT [51, 38, r2, r3, r4, r5]) - hV (keyB [51, 38, r2, r3, r4, r5]) + FzF zq [51, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_38 = true := by decide +kernel
  simp only [chkB51_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 39, r2, r3, r4, r5]) - hH (keyL [51, 39, r2, r3, r4, r5]) +
      hV (keyT [51, 39, r2, r3, r4, r5]) - hV (keyB [51, 39, r2, r3, r4, r5]) + FzF zq [51, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_39 :
    ∀ r2, r2 < 64 → allowed (code3 51 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 39, r2, r3, r4, r5]) - hH (keyL [51, 39, r2, r3, r4, r5]) +
      hV (keyT [51, 39, r2, r3, r4, r5]) - hV (keyB [51, 39, r2, r3, r4, r5]) + FzF zq [51, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_39 = true := by decide +kernel
  simp only [chkB51_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 40, r2, r3, r4, r5]) - hH (keyL [51, 40, r2, r3, r4, r5]) +
      hV (keyT [51, 40, r2, r3, r4, r5]) - hV (keyB [51, 40, r2, r3, r4, r5]) + FzF zq [51, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_40 :
    ∀ r2, r2 < 64 → allowed (code3 51 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 40, r2, r3, r4, r5]) - hH (keyL [51, 40, r2, r3, r4, r5]) +
      hV (keyT [51, 40, r2, r3, r4, r5]) - hV (keyB [51, 40, r2, r3, r4, r5]) + FzF zq [51, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_40 = true := by decide +kernel
  simp only [chkB51_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 41, r2, r3, r4, r5]) - hH (keyL [51, 41, r2, r3, r4, r5]) +
      hV (keyT [51, 41, r2, r3, r4, r5]) - hV (keyB [51, 41, r2, r3, r4, r5]) + FzF zq [51, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_41 :
    ∀ r2, r2 < 64 → allowed (code3 51 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 41, r2, r3, r4, r5]) - hH (keyL [51, 41, r2, r3, r4, r5]) +
      hV (keyT [51, 41, r2, r3, r4, r5]) - hV (keyB [51, 41, r2, r3, r4, r5]) + FzF zq [51, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_41 = true := by decide +kernel
  simp only [chkB51_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 42, r2, r3, r4, r5]) - hH (keyL [51, 42, r2, r3, r4, r5]) +
      hV (keyT [51, 42, r2, r3, r4, r5]) - hV (keyB [51, 42, r2, r3, r4, r5]) + FzF zq [51, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_42 :
    ∀ r2, r2 < 64 → allowed (code3 51 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 42, r2, r3, r4, r5]) - hH (keyL [51, 42, r2, r3, r4, r5]) +
      hV (keyT [51, 42, r2, r3, r4, r5]) - hV (keyB [51, 42, r2, r3, r4, r5]) + FzF zq [51, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_42 = true := by decide +kernel
  simp only [chkB51_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 43, r2, r3, r4, r5]) - hH (keyL [51, 43, r2, r3, r4, r5]) +
      hV (keyT [51, 43, r2, r3, r4, r5]) - hV (keyB [51, 43, r2, r3, r4, r5]) + FzF zq [51, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_43 :
    ∀ r2, r2 < 64 → allowed (code3 51 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 43, r2, r3, r4, r5]) - hH (keyL [51, 43, r2, r3, r4, r5]) +
      hV (keyT [51, 43, r2, r3, r4, r5]) - hV (keyB [51, 43, r2, r3, r4, r5]) + FzF zq [51, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_43 = true := by decide +kernel
  simp only [chkB51_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 44, r2, r3, r4, r5]) - hH (keyL [51, 44, r2, r3, r4, r5]) +
      hV (keyT [51, 44, r2, r3, r4, r5]) - hV (keyB [51, 44, r2, r3, r4, r5]) + FzF zq [51, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_44 :
    ∀ r2, r2 < 64 → allowed (code3 51 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 44, r2, r3, r4, r5]) - hH (keyL [51, 44, r2, r3, r4, r5]) +
      hV (keyT [51, 44, r2, r3, r4, r5]) - hV (keyB [51, 44, r2, r3, r4, r5]) + FzF zq [51, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_44 = true := by decide +kernel
  simp only [chkB51_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 45, r2, r3, r4, r5]) - hH (keyL [51, 45, r2, r3, r4, r5]) +
      hV (keyT [51, 45, r2, r3, r4, r5]) - hV (keyB [51, 45, r2, r3, r4, r5]) + FzF zq [51, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_45 :
    ∀ r2, r2 < 64 → allowed (code3 51 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 45, r2, r3, r4, r5]) - hH (keyL [51, 45, r2, r3, r4, r5]) +
      hV (keyT [51, 45, r2, r3, r4, r5]) - hV (keyB [51, 45, r2, r3, r4, r5]) + FzF zq [51, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_45 = true := by decide +kernel
  simp only [chkB51_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 46, r2, r3, r4, r5]) - hH (keyL [51, 46, r2, r3, r4, r5]) +
      hV (keyT [51, 46, r2, r3, r4, r5]) - hV (keyB [51, 46, r2, r3, r4, r5]) + FzF zq [51, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_46 :
    ∀ r2, r2 < 64 → allowed (code3 51 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 46, r2, r3, r4, r5]) - hH (keyL [51, 46, r2, r3, r4, r5]) +
      hV (keyT [51, 46, r2, r3, r4, r5]) - hV (keyB [51, 46, r2, r3, r4, r5]) + FzF zq [51, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_46 = true := by decide +kernel
  simp only [chkB51_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 47, r2, r3, r4, r5]) - hH (keyL [51, 47, r2, r3, r4, r5]) +
      hV (keyT [51, 47, r2, r3, r4, r5]) - hV (keyB [51, 47, r2, r3, r4, r5]) + FzF zq [51, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_47 :
    ∀ r2, r2 < 64 → allowed (code3 51 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 47, r2, r3, r4, r5]) - hH (keyL [51, 47, r2, r3, r4, r5]) +
      hV (keyT [51, 47, r2, r3, r4, r5]) - hV (keyB [51, 47, r2, r3, r4, r5]) + FzF zq [51, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_47 = true := by decide +kernel
  simp only [chkB51_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 48, r2, r3, r4, r5]) - hH (keyL [51, 48, r2, r3, r4, r5]) +
      hV (keyT [51, 48, r2, r3, r4, r5]) - hV (keyB [51, 48, r2, r3, r4, r5]) + FzF zq [51, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_48 :
    ∀ r2, r2 < 64 → allowed (code3 51 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 48, r2, r3, r4, r5]) - hH (keyL [51, 48, r2, r3, r4, r5]) +
      hV (keyT [51, 48, r2, r3, r4, r5]) - hV (keyB [51, 48, r2, r3, r4, r5]) + FzF zq [51, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_48 = true := by decide +kernel
  simp only [chkB51_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 49, r2, r3, r4, r5]) - hH (keyL [51, 49, r2, r3, r4, r5]) +
      hV (keyT [51, 49, r2, r3, r4, r5]) - hV (keyB [51, 49, r2, r3, r4, r5]) + FzF zq [51, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_49 :
    ∀ r2, r2 < 64 → allowed (code3 51 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 49, r2, r3, r4, r5]) - hH (keyL [51, 49, r2, r3, r4, r5]) +
      hV (keyT [51, 49, r2, r3, r4, r5]) - hV (keyB [51, 49, r2, r3, r4, r5]) + FzF zq [51, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_49 = true := by decide +kernel
  simp only [chkB51_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 50, r2, r3, r4, r5]) - hH (keyL [51, 50, r2, r3, r4, r5]) +
      hV (keyT [51, 50, r2, r3, r4, r5]) - hV (keyB [51, 50, r2, r3, r4, r5]) + FzF zq [51, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_50 :
    ∀ r2, r2 < 64 → allowed (code3 51 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 50, r2, r3, r4, r5]) - hH (keyL [51, 50, r2, r3, r4, r5]) +
      hV (keyT [51, 50, r2, r3, r4, r5]) - hV (keyB [51, 50, r2, r3, r4, r5]) + FzF zq [51, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_50 = true := by decide +kernel
  simp only [chkB51_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 51, r2, r3, r4, r5]) - hH (keyL [51, 51, r2, r3, r4, r5]) +
      hV (keyT [51, 51, r2, r3, r4, r5]) - hV (keyB [51, 51, r2, r3, r4, r5]) + FzF zq [51, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_51 :
    ∀ r2, r2 < 64 → allowed (code3 51 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 51, r2, r3, r4, r5]) - hH (keyL [51, 51, r2, r3, r4, r5]) +
      hV (keyT [51, 51, r2, r3, r4, r5]) - hV (keyB [51, 51, r2, r3, r4, r5]) + FzF zq [51, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_51 = true := by decide +kernel
  simp only [chkB51_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 52, r2, r3, r4, r5]) - hH (keyL [51, 52, r2, r3, r4, r5]) +
      hV (keyT [51, 52, r2, r3, r4, r5]) - hV (keyB [51, 52, r2, r3, r4, r5]) + FzF zq [51, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_52 :
    ∀ r2, r2 < 64 → allowed (code3 51 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 52, r2, r3, r4, r5]) - hH (keyL [51, 52, r2, r3, r4, r5]) +
      hV (keyT [51, 52, r2, r3, r4, r5]) - hV (keyB [51, 52, r2, r3, r4, r5]) + FzF zq [51, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_52 = true := by decide +kernel
  simp only [chkB51_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 53, r2, r3, r4, r5]) - hH (keyL [51, 53, r2, r3, r4, r5]) +
      hV (keyT [51, 53, r2, r3, r4, r5]) - hV (keyB [51, 53, r2, r3, r4, r5]) + FzF zq [51, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_53 :
    ∀ r2, r2 < 64 → allowed (code3 51 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 53, r2, r3, r4, r5]) - hH (keyL [51, 53, r2, r3, r4, r5]) +
      hV (keyT [51, 53, r2, r3, r4, r5]) - hV (keyB [51, 53, r2, r3, r4, r5]) + FzF zq [51, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_53 = true := by decide +kernel
  simp only [chkB51_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 54, r2, r3, r4, r5]) - hH (keyL [51, 54, r2, r3, r4, r5]) +
      hV (keyT [51, 54, r2, r3, r4, r5]) - hV (keyB [51, 54, r2, r3, r4, r5]) + FzF zq [51, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_54 :
    ∀ r2, r2 < 64 → allowed (code3 51 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 54, r2, r3, r4, r5]) - hH (keyL [51, 54, r2, r3, r4, r5]) +
      hV (keyT [51, 54, r2, r3, r4, r5]) - hV (keyB [51, 54, r2, r3, r4, r5]) + FzF zq [51, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_54 = true := by decide +kernel
  simp only [chkB51_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 55, r2, r3, r4, r5]) - hH (keyL [51, 55, r2, r3, r4, r5]) +
      hV (keyT [51, 55, r2, r3, r4, r5]) - hV (keyB [51, 55, r2, r3, r4, r5]) + FzF zq [51, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_55 :
    ∀ r2, r2 < 64 → allowed (code3 51 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 55, r2, r3, r4, r5]) - hH (keyL [51, 55, r2, r3, r4, r5]) +
      hV (keyT [51, 55, r2, r3, r4, r5]) - hV (keyB [51, 55, r2, r3, r4, r5]) + FzF zq [51, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_55 = true := by decide +kernel
  simp only [chkB51_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 56, r2, r3, r4, r5]) - hH (keyL [51, 56, r2, r3, r4, r5]) +
      hV (keyT [51, 56, r2, r3, r4, r5]) - hV (keyB [51, 56, r2, r3, r4, r5]) + FzF zq [51, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_56 :
    ∀ r2, r2 < 64 → allowed (code3 51 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 56, r2, r3, r4, r5]) - hH (keyL [51, 56, r2, r3, r4, r5]) +
      hV (keyT [51, 56, r2, r3, r4, r5]) - hV (keyB [51, 56, r2, r3, r4, r5]) + FzF zq [51, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_56 = true := by decide +kernel
  simp only [chkB51_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 57, r2, r3, r4, r5]) - hH (keyL [51, 57, r2, r3, r4, r5]) +
      hV (keyT [51, 57, r2, r3, r4, r5]) - hV (keyB [51, 57, r2, r3, r4, r5]) + FzF zq [51, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_57 :
    ∀ r2, r2 < 64 → allowed (code3 51 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 57, r2, r3, r4, r5]) - hH (keyL [51, 57, r2, r3, r4, r5]) +
      hV (keyT [51, 57, r2, r3, r4, r5]) - hV (keyB [51, 57, r2, r3, r4, r5]) + FzF zq [51, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_57 = true := by decide +kernel
  simp only [chkB51_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 58, r2, r3, r4, r5]) - hH (keyL [51, 58, r2, r3, r4, r5]) +
      hV (keyT [51, 58, r2, r3, r4, r5]) - hV (keyB [51, 58, r2, r3, r4, r5]) + FzF zq [51, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_58 :
    ∀ r2, r2 < 64 → allowed (code3 51 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 58, r2, r3, r4, r5]) - hH (keyL [51, 58, r2, r3, r4, r5]) +
      hV (keyT [51, 58, r2, r3, r4, r5]) - hV (keyB [51, 58, r2, r3, r4, r5]) + FzF zq [51, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_58 = true := by decide +kernel
  simp only [chkB51_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 59, r2, r3, r4, r5]) - hH (keyL [51, 59, r2, r3, r4, r5]) +
      hV (keyT [51, 59, r2, r3, r4, r5]) - hV (keyB [51, 59, r2, r3, r4, r5]) + FzF zq [51, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_59 :
    ∀ r2, r2 < 64 → allowed (code3 51 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 59, r2, r3, r4, r5]) - hH (keyL [51, 59, r2, r3, r4, r5]) +
      hV (keyT [51, 59, r2, r3, r4, r5]) - hV (keyB [51, 59, r2, r3, r4, r5]) + FzF zq [51, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_59 = true := by decide +kernel
  simp only [chkB51_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 60, r2, r3, r4, r5]) - hH (keyL [51, 60, r2, r3, r4, r5]) +
      hV (keyT [51, 60, r2, r3, r4, r5]) - hV (keyB [51, 60, r2, r3, r4, r5]) + FzF zq [51, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_60 :
    ∀ r2, r2 < 64 → allowed (code3 51 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 60, r2, r3, r4, r5]) - hH (keyL [51, 60, r2, r3, r4, r5]) +
      hV (keyT [51, 60, r2, r3, r4, r5]) - hV (keyB [51, 60, r2, r3, r4, r5]) + FzF zq [51, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_60 = true := by decide +kernel
  simp only [chkB51_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 61, r2, r3, r4, r5]) - hH (keyL [51, 61, r2, r3, r4, r5]) +
      hV (keyT [51, 61, r2, r3, r4, r5]) - hV (keyB [51, 61, r2, r3, r4, r5]) + FzF zq [51, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_61 :
    ∀ r2, r2 < 64 → allowed (code3 51 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 61, r2, r3, r4, r5]) - hH (keyL [51, 61, r2, r3, r4, r5]) +
      hV (keyT [51, 61, r2, r3, r4, r5]) - hV (keyB [51, 61, r2, r3, r4, r5]) + FzF zq [51, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_61 = true := by decide +kernel
  simp only [chkB51_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 62, r2, r3, r4, r5]) - hH (keyL [51, 62, r2, r3, r4, r5]) +
      hV (keyT [51, 62, r2, r3, r4, r5]) - hV (keyB [51, 62, r2, r3, r4, r5]) + FzF zq [51, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_62 :
    ∀ r2, r2 < 64 → allowed (code3 51 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 62, r2, r3, r4, r5]) - hH (keyL [51, 62, r2, r3, r4, r5]) +
      hV (keyT [51, 62, r2, r3, r4, r5]) - hV (keyB [51, 62, r2, r3, r4, r5]) + FzF zq [51, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_62 = true := by decide +kernel
  simp only [chkB51_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB51_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 51 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [51, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 63, r2, r3, r4, r5]) - hH (keyL [51, 63, r2, r3, r4, r5]) +
      hV (keyT [51, 63, r2, r3, r4, r5]) - hV (keyB [51, 63, r2, r3, r4, r5]) + FzF zq [51, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk51_63 :
    ∀ r2, r2 < 64 → allowed (code3 51 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, 63, r2, r3, r4, r5]) - hH (keyL [51, 63, r2, r3, r4, r5]) +
      hV (keyT [51, 63, r2, r3, r4, r5]) - hV (keyB [51, 63, r2, r3, r4, r5]) + FzF zq [51, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB51_63 = true := by decide +kernel
  simp only [chkB51_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 51 satisfies the certificate inequality. -/
theorem chk51 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 51 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [51, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [51, r1, r2, r3, r4, r5]) - hH (keyL [51, r1, r2, r3, r4, r5]) +
      hV (keyT [51, r1, r2, r3, r4, r5]) - hV (keyB [51, r1, r2, r3, r4, r5]) + FzF zq [51, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk51_0
  · exact chk51_1
  · exact chk51_2
  · exact chk51_3
  · exact chk51_4
  · exact chk51_5
  · exact chk51_6
  · exact chk51_7
  · exact chk51_8
  · exact chk51_9
  · exact chk51_10
  · exact chk51_11
  · exact chk51_12
  · exact chk51_13
  · exact chk51_14
  · exact chk51_15
  · exact chk51_16
  · exact chk51_17
  · exact chk51_18
  · exact chk51_19
  · exact chk51_20
  · exact chk51_21
  · exact chk51_22
  · exact chk51_23
  · exact chk51_24
  · exact chk51_25
  · exact chk51_26
  · exact chk51_27
  · exact chk51_28
  · exact chk51_29
  · exact chk51_30
  · exact chk51_31
  · exact chk51_32
  · exact chk51_33
  · exact chk51_34
  · exact chk51_35
  · exact chk51_36
  · exact chk51_37
  · exact chk51_38
  · exact chk51_39
  · exact chk51_40
  · exact chk51_41
  · exact chk51_42
  · exact chk51_43
  · exact chk51_44
  · exact chk51_45
  · exact chk51_46
  · exact chk51_47
  · exact chk51_48
  · exact chk51_49
  · exact chk51_50
  · exact chk51_51
  · exact chk51_52
  · exact chk51_53
  · exact chk51_54
  · exact chk51_55
  · exact chk51_56
  · exact chk51_57
  · exact chk51_58
  · exact chk51_59
  · exact chk51_60
  · exact chk51_61
  · exact chk51_62
  · exact chk51_63

end ThinCoupled.Proto6
