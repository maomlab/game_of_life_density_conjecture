import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB27_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 0, r2, r3, r4, r5]) - hH (keyL [27, 0, r2, r3, r4, r5]) +
      hV (keyT [27, 0, r2, r3, r4, r5]) - hV (keyB [27, 0, r2, r3, r4, r5]) + FzF zq [27, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_0 :
    ∀ r2, r2 < 64 → allowed (code3 27 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 0, r2, r3, r4, r5]) - hH (keyL [27, 0, r2, r3, r4, r5]) +
      hV (keyT [27, 0, r2, r3, r4, r5]) - hV (keyB [27, 0, r2, r3, r4, r5]) + FzF zq [27, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_0 = true := by decide +kernel
  simp only [chkB27_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 1, r2, r3, r4, r5]) - hH (keyL [27, 1, r2, r3, r4, r5]) +
      hV (keyT [27, 1, r2, r3, r4, r5]) - hV (keyB [27, 1, r2, r3, r4, r5]) + FzF zq [27, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_1 :
    ∀ r2, r2 < 64 → allowed (code3 27 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 1, r2, r3, r4, r5]) - hH (keyL [27, 1, r2, r3, r4, r5]) +
      hV (keyT [27, 1, r2, r3, r4, r5]) - hV (keyB [27, 1, r2, r3, r4, r5]) + FzF zq [27, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_1 = true := by decide +kernel
  simp only [chkB27_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 2, r2, r3, r4, r5]) - hH (keyL [27, 2, r2, r3, r4, r5]) +
      hV (keyT [27, 2, r2, r3, r4, r5]) - hV (keyB [27, 2, r2, r3, r4, r5]) + FzF zq [27, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_2 :
    ∀ r2, r2 < 64 → allowed (code3 27 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 2, r2, r3, r4, r5]) - hH (keyL [27, 2, r2, r3, r4, r5]) +
      hV (keyT [27, 2, r2, r3, r4, r5]) - hV (keyB [27, 2, r2, r3, r4, r5]) + FzF zq [27, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_2 = true := by decide +kernel
  simp only [chkB27_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 3, r2, r3, r4, r5]) - hH (keyL [27, 3, r2, r3, r4, r5]) +
      hV (keyT [27, 3, r2, r3, r4, r5]) - hV (keyB [27, 3, r2, r3, r4, r5]) + FzF zq [27, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_3 :
    ∀ r2, r2 < 64 → allowed (code3 27 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 3, r2, r3, r4, r5]) - hH (keyL [27, 3, r2, r3, r4, r5]) +
      hV (keyT [27, 3, r2, r3, r4, r5]) - hV (keyB [27, 3, r2, r3, r4, r5]) + FzF zq [27, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_3 = true := by decide +kernel
  simp only [chkB27_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 4, r2, r3, r4, r5]) - hH (keyL [27, 4, r2, r3, r4, r5]) +
      hV (keyT [27, 4, r2, r3, r4, r5]) - hV (keyB [27, 4, r2, r3, r4, r5]) + FzF zq [27, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_4 :
    ∀ r2, r2 < 64 → allowed (code3 27 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 4, r2, r3, r4, r5]) - hH (keyL [27, 4, r2, r3, r4, r5]) +
      hV (keyT [27, 4, r2, r3, r4, r5]) - hV (keyB [27, 4, r2, r3, r4, r5]) + FzF zq [27, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_4 = true := by decide +kernel
  simp only [chkB27_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 5, r2, r3, r4, r5]) - hH (keyL [27, 5, r2, r3, r4, r5]) +
      hV (keyT [27, 5, r2, r3, r4, r5]) - hV (keyB [27, 5, r2, r3, r4, r5]) + FzF zq [27, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_5 :
    ∀ r2, r2 < 64 → allowed (code3 27 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 5, r2, r3, r4, r5]) - hH (keyL [27, 5, r2, r3, r4, r5]) +
      hV (keyT [27, 5, r2, r3, r4, r5]) - hV (keyB [27, 5, r2, r3, r4, r5]) + FzF zq [27, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_5 = true := by decide +kernel
  simp only [chkB27_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 6, r2, r3, r4, r5]) - hH (keyL [27, 6, r2, r3, r4, r5]) +
      hV (keyT [27, 6, r2, r3, r4, r5]) - hV (keyB [27, 6, r2, r3, r4, r5]) + FzF zq [27, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_6 :
    ∀ r2, r2 < 64 → allowed (code3 27 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 6, r2, r3, r4, r5]) - hH (keyL [27, 6, r2, r3, r4, r5]) +
      hV (keyT [27, 6, r2, r3, r4, r5]) - hV (keyB [27, 6, r2, r3, r4, r5]) + FzF zq [27, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_6 = true := by decide +kernel
  simp only [chkB27_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 7, r2, r3, r4, r5]) - hH (keyL [27, 7, r2, r3, r4, r5]) +
      hV (keyT [27, 7, r2, r3, r4, r5]) - hV (keyB [27, 7, r2, r3, r4, r5]) + FzF zq [27, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_7 :
    ∀ r2, r2 < 64 → allowed (code3 27 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 7, r2, r3, r4, r5]) - hH (keyL [27, 7, r2, r3, r4, r5]) +
      hV (keyT [27, 7, r2, r3, r4, r5]) - hV (keyB [27, 7, r2, r3, r4, r5]) + FzF zq [27, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_7 = true := by decide +kernel
  simp only [chkB27_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 8, r2, r3, r4, r5]) - hH (keyL [27, 8, r2, r3, r4, r5]) +
      hV (keyT [27, 8, r2, r3, r4, r5]) - hV (keyB [27, 8, r2, r3, r4, r5]) + FzF zq [27, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_8 :
    ∀ r2, r2 < 64 → allowed (code3 27 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 8, r2, r3, r4, r5]) - hH (keyL [27, 8, r2, r3, r4, r5]) +
      hV (keyT [27, 8, r2, r3, r4, r5]) - hV (keyB [27, 8, r2, r3, r4, r5]) + FzF zq [27, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_8 = true := by decide +kernel
  simp only [chkB27_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 9, r2, r3, r4, r5]) - hH (keyL [27, 9, r2, r3, r4, r5]) +
      hV (keyT [27, 9, r2, r3, r4, r5]) - hV (keyB [27, 9, r2, r3, r4, r5]) + FzF zq [27, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_9 :
    ∀ r2, r2 < 64 → allowed (code3 27 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 9, r2, r3, r4, r5]) - hH (keyL [27, 9, r2, r3, r4, r5]) +
      hV (keyT [27, 9, r2, r3, r4, r5]) - hV (keyB [27, 9, r2, r3, r4, r5]) + FzF zq [27, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_9 = true := by decide +kernel
  simp only [chkB27_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 10, r2, r3, r4, r5]) - hH (keyL [27, 10, r2, r3, r4, r5]) +
      hV (keyT [27, 10, r2, r3, r4, r5]) - hV (keyB [27, 10, r2, r3, r4, r5]) + FzF zq [27, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_10 :
    ∀ r2, r2 < 64 → allowed (code3 27 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 10, r2, r3, r4, r5]) - hH (keyL [27, 10, r2, r3, r4, r5]) +
      hV (keyT [27, 10, r2, r3, r4, r5]) - hV (keyB [27, 10, r2, r3, r4, r5]) + FzF zq [27, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_10 = true := by decide +kernel
  simp only [chkB27_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 11, r2, r3, r4, r5]) - hH (keyL [27, 11, r2, r3, r4, r5]) +
      hV (keyT [27, 11, r2, r3, r4, r5]) - hV (keyB [27, 11, r2, r3, r4, r5]) + FzF zq [27, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_11 :
    ∀ r2, r2 < 64 → allowed (code3 27 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 11, r2, r3, r4, r5]) - hH (keyL [27, 11, r2, r3, r4, r5]) +
      hV (keyT [27, 11, r2, r3, r4, r5]) - hV (keyB [27, 11, r2, r3, r4, r5]) + FzF zq [27, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_11 = true := by decide +kernel
  simp only [chkB27_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 12, r2, r3, r4, r5]) - hH (keyL [27, 12, r2, r3, r4, r5]) +
      hV (keyT [27, 12, r2, r3, r4, r5]) - hV (keyB [27, 12, r2, r3, r4, r5]) + FzF zq [27, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_12 :
    ∀ r2, r2 < 64 → allowed (code3 27 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 12, r2, r3, r4, r5]) - hH (keyL [27, 12, r2, r3, r4, r5]) +
      hV (keyT [27, 12, r2, r3, r4, r5]) - hV (keyB [27, 12, r2, r3, r4, r5]) + FzF zq [27, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_12 = true := by decide +kernel
  simp only [chkB27_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 13, r2, r3, r4, r5]) - hH (keyL [27, 13, r2, r3, r4, r5]) +
      hV (keyT [27, 13, r2, r3, r4, r5]) - hV (keyB [27, 13, r2, r3, r4, r5]) + FzF zq [27, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_13 :
    ∀ r2, r2 < 64 → allowed (code3 27 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 13, r2, r3, r4, r5]) - hH (keyL [27, 13, r2, r3, r4, r5]) +
      hV (keyT [27, 13, r2, r3, r4, r5]) - hV (keyB [27, 13, r2, r3, r4, r5]) + FzF zq [27, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_13 = true := by decide +kernel
  simp only [chkB27_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 14, r2, r3, r4, r5]) - hH (keyL [27, 14, r2, r3, r4, r5]) +
      hV (keyT [27, 14, r2, r3, r4, r5]) - hV (keyB [27, 14, r2, r3, r4, r5]) + FzF zq [27, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_14 :
    ∀ r2, r2 < 64 → allowed (code3 27 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 14, r2, r3, r4, r5]) - hH (keyL [27, 14, r2, r3, r4, r5]) +
      hV (keyT [27, 14, r2, r3, r4, r5]) - hV (keyB [27, 14, r2, r3, r4, r5]) + FzF zq [27, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_14 = true := by decide +kernel
  simp only [chkB27_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 15, r2, r3, r4, r5]) - hH (keyL [27, 15, r2, r3, r4, r5]) +
      hV (keyT [27, 15, r2, r3, r4, r5]) - hV (keyB [27, 15, r2, r3, r4, r5]) + FzF zq [27, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_15 :
    ∀ r2, r2 < 64 → allowed (code3 27 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 15, r2, r3, r4, r5]) - hH (keyL [27, 15, r2, r3, r4, r5]) +
      hV (keyT [27, 15, r2, r3, r4, r5]) - hV (keyB [27, 15, r2, r3, r4, r5]) + FzF zq [27, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_15 = true := by decide +kernel
  simp only [chkB27_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 16, r2, r3, r4, r5]) - hH (keyL [27, 16, r2, r3, r4, r5]) +
      hV (keyT [27, 16, r2, r3, r4, r5]) - hV (keyB [27, 16, r2, r3, r4, r5]) + FzF zq [27, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_16 :
    ∀ r2, r2 < 64 → allowed (code3 27 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 16, r2, r3, r4, r5]) - hH (keyL [27, 16, r2, r3, r4, r5]) +
      hV (keyT [27, 16, r2, r3, r4, r5]) - hV (keyB [27, 16, r2, r3, r4, r5]) + FzF zq [27, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_16 = true := by decide +kernel
  simp only [chkB27_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 17, r2, r3, r4, r5]) - hH (keyL [27, 17, r2, r3, r4, r5]) +
      hV (keyT [27, 17, r2, r3, r4, r5]) - hV (keyB [27, 17, r2, r3, r4, r5]) + FzF zq [27, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_17 :
    ∀ r2, r2 < 64 → allowed (code3 27 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 17, r2, r3, r4, r5]) - hH (keyL [27, 17, r2, r3, r4, r5]) +
      hV (keyT [27, 17, r2, r3, r4, r5]) - hV (keyB [27, 17, r2, r3, r4, r5]) + FzF zq [27, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_17 = true := by decide +kernel
  simp only [chkB27_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 18, r2, r3, r4, r5]) - hH (keyL [27, 18, r2, r3, r4, r5]) +
      hV (keyT [27, 18, r2, r3, r4, r5]) - hV (keyB [27, 18, r2, r3, r4, r5]) + FzF zq [27, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_18 :
    ∀ r2, r2 < 64 → allowed (code3 27 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 18, r2, r3, r4, r5]) - hH (keyL [27, 18, r2, r3, r4, r5]) +
      hV (keyT [27, 18, r2, r3, r4, r5]) - hV (keyB [27, 18, r2, r3, r4, r5]) + FzF zq [27, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_18 = true := by decide +kernel
  simp only [chkB27_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 19, r2, r3, r4, r5]) - hH (keyL [27, 19, r2, r3, r4, r5]) +
      hV (keyT [27, 19, r2, r3, r4, r5]) - hV (keyB [27, 19, r2, r3, r4, r5]) + FzF zq [27, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_19 :
    ∀ r2, r2 < 64 → allowed (code3 27 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 19, r2, r3, r4, r5]) - hH (keyL [27, 19, r2, r3, r4, r5]) +
      hV (keyT [27, 19, r2, r3, r4, r5]) - hV (keyB [27, 19, r2, r3, r4, r5]) + FzF zq [27, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_19 = true := by decide +kernel
  simp only [chkB27_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 20, r2, r3, r4, r5]) - hH (keyL [27, 20, r2, r3, r4, r5]) +
      hV (keyT [27, 20, r2, r3, r4, r5]) - hV (keyB [27, 20, r2, r3, r4, r5]) + FzF zq [27, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_20 :
    ∀ r2, r2 < 64 → allowed (code3 27 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 20, r2, r3, r4, r5]) - hH (keyL [27, 20, r2, r3, r4, r5]) +
      hV (keyT [27, 20, r2, r3, r4, r5]) - hV (keyB [27, 20, r2, r3, r4, r5]) + FzF zq [27, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_20 = true := by decide +kernel
  simp only [chkB27_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 21, r2, r3, r4, r5]) - hH (keyL [27, 21, r2, r3, r4, r5]) +
      hV (keyT [27, 21, r2, r3, r4, r5]) - hV (keyB [27, 21, r2, r3, r4, r5]) + FzF zq [27, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_21 :
    ∀ r2, r2 < 64 → allowed (code3 27 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 21, r2, r3, r4, r5]) - hH (keyL [27, 21, r2, r3, r4, r5]) +
      hV (keyT [27, 21, r2, r3, r4, r5]) - hV (keyB [27, 21, r2, r3, r4, r5]) + FzF zq [27, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_21 = true := by decide +kernel
  simp only [chkB27_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 22, r2, r3, r4, r5]) - hH (keyL [27, 22, r2, r3, r4, r5]) +
      hV (keyT [27, 22, r2, r3, r4, r5]) - hV (keyB [27, 22, r2, r3, r4, r5]) + FzF zq [27, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_22 :
    ∀ r2, r2 < 64 → allowed (code3 27 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 22, r2, r3, r4, r5]) - hH (keyL [27, 22, r2, r3, r4, r5]) +
      hV (keyT [27, 22, r2, r3, r4, r5]) - hV (keyB [27, 22, r2, r3, r4, r5]) + FzF zq [27, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_22 = true := by decide +kernel
  simp only [chkB27_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 23, r2, r3, r4, r5]) - hH (keyL [27, 23, r2, r3, r4, r5]) +
      hV (keyT [27, 23, r2, r3, r4, r5]) - hV (keyB [27, 23, r2, r3, r4, r5]) + FzF zq [27, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_23 :
    ∀ r2, r2 < 64 → allowed (code3 27 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 23, r2, r3, r4, r5]) - hH (keyL [27, 23, r2, r3, r4, r5]) +
      hV (keyT [27, 23, r2, r3, r4, r5]) - hV (keyB [27, 23, r2, r3, r4, r5]) + FzF zq [27, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_23 = true := by decide +kernel
  simp only [chkB27_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 24, r2, r3, r4, r5]) - hH (keyL [27, 24, r2, r3, r4, r5]) +
      hV (keyT [27, 24, r2, r3, r4, r5]) - hV (keyB [27, 24, r2, r3, r4, r5]) + FzF zq [27, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_24 :
    ∀ r2, r2 < 64 → allowed (code3 27 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 24, r2, r3, r4, r5]) - hH (keyL [27, 24, r2, r3, r4, r5]) +
      hV (keyT [27, 24, r2, r3, r4, r5]) - hV (keyB [27, 24, r2, r3, r4, r5]) + FzF zq [27, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_24 = true := by decide +kernel
  simp only [chkB27_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 25, r2, r3, r4, r5]) - hH (keyL [27, 25, r2, r3, r4, r5]) +
      hV (keyT [27, 25, r2, r3, r4, r5]) - hV (keyB [27, 25, r2, r3, r4, r5]) + FzF zq [27, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_25 :
    ∀ r2, r2 < 64 → allowed (code3 27 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 25, r2, r3, r4, r5]) - hH (keyL [27, 25, r2, r3, r4, r5]) +
      hV (keyT [27, 25, r2, r3, r4, r5]) - hV (keyB [27, 25, r2, r3, r4, r5]) + FzF zq [27, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_25 = true := by decide +kernel
  simp only [chkB27_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 26, r2, r3, r4, r5]) - hH (keyL [27, 26, r2, r3, r4, r5]) +
      hV (keyT [27, 26, r2, r3, r4, r5]) - hV (keyB [27, 26, r2, r3, r4, r5]) + FzF zq [27, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_26 :
    ∀ r2, r2 < 64 → allowed (code3 27 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 26, r2, r3, r4, r5]) - hH (keyL [27, 26, r2, r3, r4, r5]) +
      hV (keyT [27, 26, r2, r3, r4, r5]) - hV (keyB [27, 26, r2, r3, r4, r5]) + FzF zq [27, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_26 = true := by decide +kernel
  simp only [chkB27_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 27, r2, r3, r4, r5]) - hH (keyL [27, 27, r2, r3, r4, r5]) +
      hV (keyT [27, 27, r2, r3, r4, r5]) - hV (keyB [27, 27, r2, r3, r4, r5]) + FzF zq [27, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_27 :
    ∀ r2, r2 < 64 → allowed (code3 27 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 27, r2, r3, r4, r5]) - hH (keyL [27, 27, r2, r3, r4, r5]) +
      hV (keyT [27, 27, r2, r3, r4, r5]) - hV (keyB [27, 27, r2, r3, r4, r5]) + FzF zq [27, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_27 = true := by decide +kernel
  simp only [chkB27_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 28, r2, r3, r4, r5]) - hH (keyL [27, 28, r2, r3, r4, r5]) +
      hV (keyT [27, 28, r2, r3, r4, r5]) - hV (keyB [27, 28, r2, r3, r4, r5]) + FzF zq [27, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_28 :
    ∀ r2, r2 < 64 → allowed (code3 27 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 28, r2, r3, r4, r5]) - hH (keyL [27, 28, r2, r3, r4, r5]) +
      hV (keyT [27, 28, r2, r3, r4, r5]) - hV (keyB [27, 28, r2, r3, r4, r5]) + FzF zq [27, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_28 = true := by decide +kernel
  simp only [chkB27_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 29, r2, r3, r4, r5]) - hH (keyL [27, 29, r2, r3, r4, r5]) +
      hV (keyT [27, 29, r2, r3, r4, r5]) - hV (keyB [27, 29, r2, r3, r4, r5]) + FzF zq [27, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_29 :
    ∀ r2, r2 < 64 → allowed (code3 27 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 29, r2, r3, r4, r5]) - hH (keyL [27, 29, r2, r3, r4, r5]) +
      hV (keyT [27, 29, r2, r3, r4, r5]) - hV (keyB [27, 29, r2, r3, r4, r5]) + FzF zq [27, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_29 = true := by decide +kernel
  simp only [chkB27_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 30, r2, r3, r4, r5]) - hH (keyL [27, 30, r2, r3, r4, r5]) +
      hV (keyT [27, 30, r2, r3, r4, r5]) - hV (keyB [27, 30, r2, r3, r4, r5]) + FzF zq [27, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_30 :
    ∀ r2, r2 < 64 → allowed (code3 27 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 30, r2, r3, r4, r5]) - hH (keyL [27, 30, r2, r3, r4, r5]) +
      hV (keyT [27, 30, r2, r3, r4, r5]) - hV (keyB [27, 30, r2, r3, r4, r5]) + FzF zq [27, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_30 = true := by decide +kernel
  simp only [chkB27_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 31, r2, r3, r4, r5]) - hH (keyL [27, 31, r2, r3, r4, r5]) +
      hV (keyT [27, 31, r2, r3, r4, r5]) - hV (keyB [27, 31, r2, r3, r4, r5]) + FzF zq [27, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_31 :
    ∀ r2, r2 < 64 → allowed (code3 27 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 31, r2, r3, r4, r5]) - hH (keyL [27, 31, r2, r3, r4, r5]) +
      hV (keyT [27, 31, r2, r3, r4, r5]) - hV (keyB [27, 31, r2, r3, r4, r5]) + FzF zq [27, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_31 = true := by decide +kernel
  simp only [chkB27_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 32, r2, r3, r4, r5]) - hH (keyL [27, 32, r2, r3, r4, r5]) +
      hV (keyT [27, 32, r2, r3, r4, r5]) - hV (keyB [27, 32, r2, r3, r4, r5]) + FzF zq [27, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_32 :
    ∀ r2, r2 < 64 → allowed (code3 27 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 32, r2, r3, r4, r5]) - hH (keyL [27, 32, r2, r3, r4, r5]) +
      hV (keyT [27, 32, r2, r3, r4, r5]) - hV (keyB [27, 32, r2, r3, r4, r5]) + FzF zq [27, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_32 = true := by decide +kernel
  simp only [chkB27_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 33, r2, r3, r4, r5]) - hH (keyL [27, 33, r2, r3, r4, r5]) +
      hV (keyT [27, 33, r2, r3, r4, r5]) - hV (keyB [27, 33, r2, r3, r4, r5]) + FzF zq [27, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_33 :
    ∀ r2, r2 < 64 → allowed (code3 27 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 33, r2, r3, r4, r5]) - hH (keyL [27, 33, r2, r3, r4, r5]) +
      hV (keyT [27, 33, r2, r3, r4, r5]) - hV (keyB [27, 33, r2, r3, r4, r5]) + FzF zq [27, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_33 = true := by decide +kernel
  simp only [chkB27_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 34, r2, r3, r4, r5]) - hH (keyL [27, 34, r2, r3, r4, r5]) +
      hV (keyT [27, 34, r2, r3, r4, r5]) - hV (keyB [27, 34, r2, r3, r4, r5]) + FzF zq [27, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_34 :
    ∀ r2, r2 < 64 → allowed (code3 27 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 34, r2, r3, r4, r5]) - hH (keyL [27, 34, r2, r3, r4, r5]) +
      hV (keyT [27, 34, r2, r3, r4, r5]) - hV (keyB [27, 34, r2, r3, r4, r5]) + FzF zq [27, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_34 = true := by decide +kernel
  simp only [chkB27_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 35, r2, r3, r4, r5]) - hH (keyL [27, 35, r2, r3, r4, r5]) +
      hV (keyT [27, 35, r2, r3, r4, r5]) - hV (keyB [27, 35, r2, r3, r4, r5]) + FzF zq [27, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_35 :
    ∀ r2, r2 < 64 → allowed (code3 27 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 35, r2, r3, r4, r5]) - hH (keyL [27, 35, r2, r3, r4, r5]) +
      hV (keyT [27, 35, r2, r3, r4, r5]) - hV (keyB [27, 35, r2, r3, r4, r5]) + FzF zq [27, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_35 = true := by decide +kernel
  simp only [chkB27_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 36, r2, r3, r4, r5]) - hH (keyL [27, 36, r2, r3, r4, r5]) +
      hV (keyT [27, 36, r2, r3, r4, r5]) - hV (keyB [27, 36, r2, r3, r4, r5]) + FzF zq [27, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_36 :
    ∀ r2, r2 < 64 → allowed (code3 27 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 36, r2, r3, r4, r5]) - hH (keyL [27, 36, r2, r3, r4, r5]) +
      hV (keyT [27, 36, r2, r3, r4, r5]) - hV (keyB [27, 36, r2, r3, r4, r5]) + FzF zq [27, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_36 = true := by decide +kernel
  simp only [chkB27_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 37, r2, r3, r4, r5]) - hH (keyL [27, 37, r2, r3, r4, r5]) +
      hV (keyT [27, 37, r2, r3, r4, r5]) - hV (keyB [27, 37, r2, r3, r4, r5]) + FzF zq [27, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_37 :
    ∀ r2, r2 < 64 → allowed (code3 27 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 37, r2, r3, r4, r5]) - hH (keyL [27, 37, r2, r3, r4, r5]) +
      hV (keyT [27, 37, r2, r3, r4, r5]) - hV (keyB [27, 37, r2, r3, r4, r5]) + FzF zq [27, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_37 = true := by decide +kernel
  simp only [chkB27_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 38, r2, r3, r4, r5]) - hH (keyL [27, 38, r2, r3, r4, r5]) +
      hV (keyT [27, 38, r2, r3, r4, r5]) - hV (keyB [27, 38, r2, r3, r4, r5]) + FzF zq [27, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_38 :
    ∀ r2, r2 < 64 → allowed (code3 27 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 38, r2, r3, r4, r5]) - hH (keyL [27, 38, r2, r3, r4, r5]) +
      hV (keyT [27, 38, r2, r3, r4, r5]) - hV (keyB [27, 38, r2, r3, r4, r5]) + FzF zq [27, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_38 = true := by decide +kernel
  simp only [chkB27_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 39, r2, r3, r4, r5]) - hH (keyL [27, 39, r2, r3, r4, r5]) +
      hV (keyT [27, 39, r2, r3, r4, r5]) - hV (keyB [27, 39, r2, r3, r4, r5]) + FzF zq [27, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_39 :
    ∀ r2, r2 < 64 → allowed (code3 27 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 39, r2, r3, r4, r5]) - hH (keyL [27, 39, r2, r3, r4, r5]) +
      hV (keyT [27, 39, r2, r3, r4, r5]) - hV (keyB [27, 39, r2, r3, r4, r5]) + FzF zq [27, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_39 = true := by decide +kernel
  simp only [chkB27_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 40, r2, r3, r4, r5]) - hH (keyL [27, 40, r2, r3, r4, r5]) +
      hV (keyT [27, 40, r2, r3, r4, r5]) - hV (keyB [27, 40, r2, r3, r4, r5]) + FzF zq [27, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_40 :
    ∀ r2, r2 < 64 → allowed (code3 27 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 40, r2, r3, r4, r5]) - hH (keyL [27, 40, r2, r3, r4, r5]) +
      hV (keyT [27, 40, r2, r3, r4, r5]) - hV (keyB [27, 40, r2, r3, r4, r5]) + FzF zq [27, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_40 = true := by decide +kernel
  simp only [chkB27_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 41, r2, r3, r4, r5]) - hH (keyL [27, 41, r2, r3, r4, r5]) +
      hV (keyT [27, 41, r2, r3, r4, r5]) - hV (keyB [27, 41, r2, r3, r4, r5]) + FzF zq [27, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_41 :
    ∀ r2, r2 < 64 → allowed (code3 27 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 41, r2, r3, r4, r5]) - hH (keyL [27, 41, r2, r3, r4, r5]) +
      hV (keyT [27, 41, r2, r3, r4, r5]) - hV (keyB [27, 41, r2, r3, r4, r5]) + FzF zq [27, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_41 = true := by decide +kernel
  simp only [chkB27_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 42, r2, r3, r4, r5]) - hH (keyL [27, 42, r2, r3, r4, r5]) +
      hV (keyT [27, 42, r2, r3, r4, r5]) - hV (keyB [27, 42, r2, r3, r4, r5]) + FzF zq [27, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_42 :
    ∀ r2, r2 < 64 → allowed (code3 27 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 42, r2, r3, r4, r5]) - hH (keyL [27, 42, r2, r3, r4, r5]) +
      hV (keyT [27, 42, r2, r3, r4, r5]) - hV (keyB [27, 42, r2, r3, r4, r5]) + FzF zq [27, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_42 = true := by decide +kernel
  simp only [chkB27_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 43, r2, r3, r4, r5]) - hH (keyL [27, 43, r2, r3, r4, r5]) +
      hV (keyT [27, 43, r2, r3, r4, r5]) - hV (keyB [27, 43, r2, r3, r4, r5]) + FzF zq [27, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_43 :
    ∀ r2, r2 < 64 → allowed (code3 27 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 43, r2, r3, r4, r5]) - hH (keyL [27, 43, r2, r3, r4, r5]) +
      hV (keyT [27, 43, r2, r3, r4, r5]) - hV (keyB [27, 43, r2, r3, r4, r5]) + FzF zq [27, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_43 = true := by decide +kernel
  simp only [chkB27_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 44, r2, r3, r4, r5]) - hH (keyL [27, 44, r2, r3, r4, r5]) +
      hV (keyT [27, 44, r2, r3, r4, r5]) - hV (keyB [27, 44, r2, r3, r4, r5]) + FzF zq [27, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_44 :
    ∀ r2, r2 < 64 → allowed (code3 27 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 44, r2, r3, r4, r5]) - hH (keyL [27, 44, r2, r3, r4, r5]) +
      hV (keyT [27, 44, r2, r3, r4, r5]) - hV (keyB [27, 44, r2, r3, r4, r5]) + FzF zq [27, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_44 = true := by decide +kernel
  simp only [chkB27_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 45, r2, r3, r4, r5]) - hH (keyL [27, 45, r2, r3, r4, r5]) +
      hV (keyT [27, 45, r2, r3, r4, r5]) - hV (keyB [27, 45, r2, r3, r4, r5]) + FzF zq [27, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_45 :
    ∀ r2, r2 < 64 → allowed (code3 27 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 45, r2, r3, r4, r5]) - hH (keyL [27, 45, r2, r3, r4, r5]) +
      hV (keyT [27, 45, r2, r3, r4, r5]) - hV (keyB [27, 45, r2, r3, r4, r5]) + FzF zq [27, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_45 = true := by decide +kernel
  simp only [chkB27_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 46, r2, r3, r4, r5]) - hH (keyL [27, 46, r2, r3, r4, r5]) +
      hV (keyT [27, 46, r2, r3, r4, r5]) - hV (keyB [27, 46, r2, r3, r4, r5]) + FzF zq [27, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_46 :
    ∀ r2, r2 < 64 → allowed (code3 27 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 46, r2, r3, r4, r5]) - hH (keyL [27, 46, r2, r3, r4, r5]) +
      hV (keyT [27, 46, r2, r3, r4, r5]) - hV (keyB [27, 46, r2, r3, r4, r5]) + FzF zq [27, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_46 = true := by decide +kernel
  simp only [chkB27_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 47, r2, r3, r4, r5]) - hH (keyL [27, 47, r2, r3, r4, r5]) +
      hV (keyT [27, 47, r2, r3, r4, r5]) - hV (keyB [27, 47, r2, r3, r4, r5]) + FzF zq [27, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_47 :
    ∀ r2, r2 < 64 → allowed (code3 27 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 47, r2, r3, r4, r5]) - hH (keyL [27, 47, r2, r3, r4, r5]) +
      hV (keyT [27, 47, r2, r3, r4, r5]) - hV (keyB [27, 47, r2, r3, r4, r5]) + FzF zq [27, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_47 = true := by decide +kernel
  simp only [chkB27_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 48, r2, r3, r4, r5]) - hH (keyL [27, 48, r2, r3, r4, r5]) +
      hV (keyT [27, 48, r2, r3, r4, r5]) - hV (keyB [27, 48, r2, r3, r4, r5]) + FzF zq [27, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_48 :
    ∀ r2, r2 < 64 → allowed (code3 27 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 48, r2, r3, r4, r5]) - hH (keyL [27, 48, r2, r3, r4, r5]) +
      hV (keyT [27, 48, r2, r3, r4, r5]) - hV (keyB [27, 48, r2, r3, r4, r5]) + FzF zq [27, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_48 = true := by decide +kernel
  simp only [chkB27_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 49, r2, r3, r4, r5]) - hH (keyL [27, 49, r2, r3, r4, r5]) +
      hV (keyT [27, 49, r2, r3, r4, r5]) - hV (keyB [27, 49, r2, r3, r4, r5]) + FzF zq [27, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_49 :
    ∀ r2, r2 < 64 → allowed (code3 27 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 49, r2, r3, r4, r5]) - hH (keyL [27, 49, r2, r3, r4, r5]) +
      hV (keyT [27, 49, r2, r3, r4, r5]) - hV (keyB [27, 49, r2, r3, r4, r5]) + FzF zq [27, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_49 = true := by decide +kernel
  simp only [chkB27_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 50, r2, r3, r4, r5]) - hH (keyL [27, 50, r2, r3, r4, r5]) +
      hV (keyT [27, 50, r2, r3, r4, r5]) - hV (keyB [27, 50, r2, r3, r4, r5]) + FzF zq [27, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_50 :
    ∀ r2, r2 < 64 → allowed (code3 27 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 50, r2, r3, r4, r5]) - hH (keyL [27, 50, r2, r3, r4, r5]) +
      hV (keyT [27, 50, r2, r3, r4, r5]) - hV (keyB [27, 50, r2, r3, r4, r5]) + FzF zq [27, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_50 = true := by decide +kernel
  simp only [chkB27_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 51, r2, r3, r4, r5]) - hH (keyL [27, 51, r2, r3, r4, r5]) +
      hV (keyT [27, 51, r2, r3, r4, r5]) - hV (keyB [27, 51, r2, r3, r4, r5]) + FzF zq [27, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_51 :
    ∀ r2, r2 < 64 → allowed (code3 27 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 51, r2, r3, r4, r5]) - hH (keyL [27, 51, r2, r3, r4, r5]) +
      hV (keyT [27, 51, r2, r3, r4, r5]) - hV (keyB [27, 51, r2, r3, r4, r5]) + FzF zq [27, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_51 = true := by decide +kernel
  simp only [chkB27_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 52, r2, r3, r4, r5]) - hH (keyL [27, 52, r2, r3, r4, r5]) +
      hV (keyT [27, 52, r2, r3, r4, r5]) - hV (keyB [27, 52, r2, r3, r4, r5]) + FzF zq [27, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_52 :
    ∀ r2, r2 < 64 → allowed (code3 27 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 52, r2, r3, r4, r5]) - hH (keyL [27, 52, r2, r3, r4, r5]) +
      hV (keyT [27, 52, r2, r3, r4, r5]) - hV (keyB [27, 52, r2, r3, r4, r5]) + FzF zq [27, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_52 = true := by decide +kernel
  simp only [chkB27_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 53, r2, r3, r4, r5]) - hH (keyL [27, 53, r2, r3, r4, r5]) +
      hV (keyT [27, 53, r2, r3, r4, r5]) - hV (keyB [27, 53, r2, r3, r4, r5]) + FzF zq [27, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_53 :
    ∀ r2, r2 < 64 → allowed (code3 27 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 53, r2, r3, r4, r5]) - hH (keyL [27, 53, r2, r3, r4, r5]) +
      hV (keyT [27, 53, r2, r3, r4, r5]) - hV (keyB [27, 53, r2, r3, r4, r5]) + FzF zq [27, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_53 = true := by decide +kernel
  simp only [chkB27_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 54, r2, r3, r4, r5]) - hH (keyL [27, 54, r2, r3, r4, r5]) +
      hV (keyT [27, 54, r2, r3, r4, r5]) - hV (keyB [27, 54, r2, r3, r4, r5]) + FzF zq [27, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_54 :
    ∀ r2, r2 < 64 → allowed (code3 27 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 54, r2, r3, r4, r5]) - hH (keyL [27, 54, r2, r3, r4, r5]) +
      hV (keyT [27, 54, r2, r3, r4, r5]) - hV (keyB [27, 54, r2, r3, r4, r5]) + FzF zq [27, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_54 = true := by decide +kernel
  simp only [chkB27_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 55, r2, r3, r4, r5]) - hH (keyL [27, 55, r2, r3, r4, r5]) +
      hV (keyT [27, 55, r2, r3, r4, r5]) - hV (keyB [27, 55, r2, r3, r4, r5]) + FzF zq [27, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_55 :
    ∀ r2, r2 < 64 → allowed (code3 27 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 55, r2, r3, r4, r5]) - hH (keyL [27, 55, r2, r3, r4, r5]) +
      hV (keyT [27, 55, r2, r3, r4, r5]) - hV (keyB [27, 55, r2, r3, r4, r5]) + FzF zq [27, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_55 = true := by decide +kernel
  simp only [chkB27_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 56, r2, r3, r4, r5]) - hH (keyL [27, 56, r2, r3, r4, r5]) +
      hV (keyT [27, 56, r2, r3, r4, r5]) - hV (keyB [27, 56, r2, r3, r4, r5]) + FzF zq [27, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_56 :
    ∀ r2, r2 < 64 → allowed (code3 27 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 56, r2, r3, r4, r5]) - hH (keyL [27, 56, r2, r3, r4, r5]) +
      hV (keyT [27, 56, r2, r3, r4, r5]) - hV (keyB [27, 56, r2, r3, r4, r5]) + FzF zq [27, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_56 = true := by decide +kernel
  simp only [chkB27_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 57, r2, r3, r4, r5]) - hH (keyL [27, 57, r2, r3, r4, r5]) +
      hV (keyT [27, 57, r2, r3, r4, r5]) - hV (keyB [27, 57, r2, r3, r4, r5]) + FzF zq [27, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_57 :
    ∀ r2, r2 < 64 → allowed (code3 27 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 57, r2, r3, r4, r5]) - hH (keyL [27, 57, r2, r3, r4, r5]) +
      hV (keyT [27, 57, r2, r3, r4, r5]) - hV (keyB [27, 57, r2, r3, r4, r5]) + FzF zq [27, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_57 = true := by decide +kernel
  simp only [chkB27_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 58, r2, r3, r4, r5]) - hH (keyL [27, 58, r2, r3, r4, r5]) +
      hV (keyT [27, 58, r2, r3, r4, r5]) - hV (keyB [27, 58, r2, r3, r4, r5]) + FzF zq [27, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_58 :
    ∀ r2, r2 < 64 → allowed (code3 27 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 58, r2, r3, r4, r5]) - hH (keyL [27, 58, r2, r3, r4, r5]) +
      hV (keyT [27, 58, r2, r3, r4, r5]) - hV (keyB [27, 58, r2, r3, r4, r5]) + FzF zq [27, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_58 = true := by decide +kernel
  simp only [chkB27_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 59, r2, r3, r4, r5]) - hH (keyL [27, 59, r2, r3, r4, r5]) +
      hV (keyT [27, 59, r2, r3, r4, r5]) - hV (keyB [27, 59, r2, r3, r4, r5]) + FzF zq [27, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_59 :
    ∀ r2, r2 < 64 → allowed (code3 27 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 59, r2, r3, r4, r5]) - hH (keyL [27, 59, r2, r3, r4, r5]) +
      hV (keyT [27, 59, r2, r3, r4, r5]) - hV (keyB [27, 59, r2, r3, r4, r5]) + FzF zq [27, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_59 = true := by decide +kernel
  simp only [chkB27_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 60, r2, r3, r4, r5]) - hH (keyL [27, 60, r2, r3, r4, r5]) +
      hV (keyT [27, 60, r2, r3, r4, r5]) - hV (keyB [27, 60, r2, r3, r4, r5]) + FzF zq [27, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_60 :
    ∀ r2, r2 < 64 → allowed (code3 27 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 60, r2, r3, r4, r5]) - hH (keyL [27, 60, r2, r3, r4, r5]) +
      hV (keyT [27, 60, r2, r3, r4, r5]) - hV (keyB [27, 60, r2, r3, r4, r5]) + FzF zq [27, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_60 = true := by decide +kernel
  simp only [chkB27_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 61, r2, r3, r4, r5]) - hH (keyL [27, 61, r2, r3, r4, r5]) +
      hV (keyT [27, 61, r2, r3, r4, r5]) - hV (keyB [27, 61, r2, r3, r4, r5]) + FzF zq [27, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_61 :
    ∀ r2, r2 < 64 → allowed (code3 27 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 61, r2, r3, r4, r5]) - hH (keyL [27, 61, r2, r3, r4, r5]) +
      hV (keyT [27, 61, r2, r3, r4, r5]) - hV (keyB [27, 61, r2, r3, r4, r5]) + FzF zq [27, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_61 = true := by decide +kernel
  simp only [chkB27_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 62, r2, r3, r4, r5]) - hH (keyL [27, 62, r2, r3, r4, r5]) +
      hV (keyT [27, 62, r2, r3, r4, r5]) - hV (keyB [27, 62, r2, r3, r4, r5]) + FzF zq [27, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_62 :
    ∀ r2, r2 < 64 → allowed (code3 27 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 62, r2, r3, r4, r5]) - hH (keyL [27, 62, r2, r3, r4, r5]) +
      hV (keyT [27, 62, r2, r3, r4, r5]) - hV (keyB [27, 62, r2, r3, r4, r5]) + FzF zq [27, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_62 = true := by decide +kernel
  simp only [chkB27_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB27_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 27 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [27, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 63, r2, r3, r4, r5]) - hH (keyL [27, 63, r2, r3, r4, r5]) +
      hV (keyT [27, 63, r2, r3, r4, r5]) - hV (keyB [27, 63, r2, r3, r4, r5]) + FzF zq [27, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk27_63 :
    ∀ r2, r2 < 64 → allowed (code3 27 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, 63, r2, r3, r4, r5]) - hH (keyL [27, 63, r2, r3, r4, r5]) +
      hV (keyT [27, 63, r2, r3, r4, r5]) - hV (keyB [27, 63, r2, r3, r4, r5]) + FzF zq [27, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB27_63 = true := by decide +kernel
  simp only [chkB27_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 27 satisfies the certificate inequality. -/
theorem chk27 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 27 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [27, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [27, r1, r2, r3, r4, r5]) - hH (keyL [27, r1, r2, r3, r4, r5]) +
      hV (keyT [27, r1, r2, r3, r4, r5]) - hV (keyB [27, r1, r2, r3, r4, r5]) + FzF zq [27, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk27_0
  · exact chk27_1
  · exact chk27_2
  · exact chk27_3
  · exact chk27_4
  · exact chk27_5
  · exact chk27_6
  · exact chk27_7
  · exact chk27_8
  · exact chk27_9
  · exact chk27_10
  · exact chk27_11
  · exact chk27_12
  · exact chk27_13
  · exact chk27_14
  · exact chk27_15
  · exact chk27_16
  · exact chk27_17
  · exact chk27_18
  · exact chk27_19
  · exact chk27_20
  · exact chk27_21
  · exact chk27_22
  · exact chk27_23
  · exact chk27_24
  · exact chk27_25
  · exact chk27_26
  · exact chk27_27
  · exact chk27_28
  · exact chk27_29
  · exact chk27_30
  · exact chk27_31
  · exact chk27_32
  · exact chk27_33
  · exact chk27_34
  · exact chk27_35
  · exact chk27_36
  · exact chk27_37
  · exact chk27_38
  · exact chk27_39
  · exact chk27_40
  · exact chk27_41
  · exact chk27_42
  · exact chk27_43
  · exact chk27_44
  · exact chk27_45
  · exact chk27_46
  · exact chk27_47
  · exact chk27_48
  · exact chk27_49
  · exact chk27_50
  · exact chk27_51
  · exact chk27_52
  · exact chk27_53
  · exact chk27_54
  · exact chk27_55
  · exact chk27_56
  · exact chk27_57
  · exact chk27_58
  · exact chk27_59
  · exact chk27_60
  · exact chk27_61
  · exact chk27_62
  · exact chk27_63

end ThinCoupled.Proto6
