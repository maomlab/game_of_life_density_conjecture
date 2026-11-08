import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB52_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 0, r2, r3, r4, r5]) - hH (keyL [52, 0, r2, r3, r4, r5]) +
      hV (keyT [52, 0, r2, r3, r4, r5]) - hV (keyB [52, 0, r2, r3, r4, r5]) + FzF zq [52, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_0 :
    ∀ r2, r2 < 64 → allowed (code3 52 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 0, r2, r3, r4, r5]) - hH (keyL [52, 0, r2, r3, r4, r5]) +
      hV (keyT [52, 0, r2, r3, r4, r5]) - hV (keyB [52, 0, r2, r3, r4, r5]) + FzF zq [52, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_0 = true := by decide +kernel
  simp only [chkB52_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 1, r2, r3, r4, r5]) - hH (keyL [52, 1, r2, r3, r4, r5]) +
      hV (keyT [52, 1, r2, r3, r4, r5]) - hV (keyB [52, 1, r2, r3, r4, r5]) + FzF zq [52, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_1 :
    ∀ r2, r2 < 64 → allowed (code3 52 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 1, r2, r3, r4, r5]) - hH (keyL [52, 1, r2, r3, r4, r5]) +
      hV (keyT [52, 1, r2, r3, r4, r5]) - hV (keyB [52, 1, r2, r3, r4, r5]) + FzF zq [52, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_1 = true := by decide +kernel
  simp only [chkB52_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 2, r2, r3, r4, r5]) - hH (keyL [52, 2, r2, r3, r4, r5]) +
      hV (keyT [52, 2, r2, r3, r4, r5]) - hV (keyB [52, 2, r2, r3, r4, r5]) + FzF zq [52, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_2 :
    ∀ r2, r2 < 64 → allowed (code3 52 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 2, r2, r3, r4, r5]) - hH (keyL [52, 2, r2, r3, r4, r5]) +
      hV (keyT [52, 2, r2, r3, r4, r5]) - hV (keyB [52, 2, r2, r3, r4, r5]) + FzF zq [52, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_2 = true := by decide +kernel
  simp only [chkB52_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 3, r2, r3, r4, r5]) - hH (keyL [52, 3, r2, r3, r4, r5]) +
      hV (keyT [52, 3, r2, r3, r4, r5]) - hV (keyB [52, 3, r2, r3, r4, r5]) + FzF zq [52, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_3 :
    ∀ r2, r2 < 64 → allowed (code3 52 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 3, r2, r3, r4, r5]) - hH (keyL [52, 3, r2, r3, r4, r5]) +
      hV (keyT [52, 3, r2, r3, r4, r5]) - hV (keyB [52, 3, r2, r3, r4, r5]) + FzF zq [52, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_3 = true := by decide +kernel
  simp only [chkB52_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 4, r2, r3, r4, r5]) - hH (keyL [52, 4, r2, r3, r4, r5]) +
      hV (keyT [52, 4, r2, r3, r4, r5]) - hV (keyB [52, 4, r2, r3, r4, r5]) + FzF zq [52, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_4 :
    ∀ r2, r2 < 64 → allowed (code3 52 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 4, r2, r3, r4, r5]) - hH (keyL [52, 4, r2, r3, r4, r5]) +
      hV (keyT [52, 4, r2, r3, r4, r5]) - hV (keyB [52, 4, r2, r3, r4, r5]) + FzF zq [52, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_4 = true := by decide +kernel
  simp only [chkB52_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 5, r2, r3, r4, r5]) - hH (keyL [52, 5, r2, r3, r4, r5]) +
      hV (keyT [52, 5, r2, r3, r4, r5]) - hV (keyB [52, 5, r2, r3, r4, r5]) + FzF zq [52, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_5 :
    ∀ r2, r2 < 64 → allowed (code3 52 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 5, r2, r3, r4, r5]) - hH (keyL [52, 5, r2, r3, r4, r5]) +
      hV (keyT [52, 5, r2, r3, r4, r5]) - hV (keyB [52, 5, r2, r3, r4, r5]) + FzF zq [52, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_5 = true := by decide +kernel
  simp only [chkB52_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 6, r2, r3, r4, r5]) - hH (keyL [52, 6, r2, r3, r4, r5]) +
      hV (keyT [52, 6, r2, r3, r4, r5]) - hV (keyB [52, 6, r2, r3, r4, r5]) + FzF zq [52, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_6 :
    ∀ r2, r2 < 64 → allowed (code3 52 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 6, r2, r3, r4, r5]) - hH (keyL [52, 6, r2, r3, r4, r5]) +
      hV (keyT [52, 6, r2, r3, r4, r5]) - hV (keyB [52, 6, r2, r3, r4, r5]) + FzF zq [52, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_6 = true := by decide +kernel
  simp only [chkB52_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 7, r2, r3, r4, r5]) - hH (keyL [52, 7, r2, r3, r4, r5]) +
      hV (keyT [52, 7, r2, r3, r4, r5]) - hV (keyB [52, 7, r2, r3, r4, r5]) + FzF zq [52, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_7 :
    ∀ r2, r2 < 64 → allowed (code3 52 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 7, r2, r3, r4, r5]) - hH (keyL [52, 7, r2, r3, r4, r5]) +
      hV (keyT [52, 7, r2, r3, r4, r5]) - hV (keyB [52, 7, r2, r3, r4, r5]) + FzF zq [52, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_7 = true := by decide +kernel
  simp only [chkB52_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 8, r2, r3, r4, r5]) - hH (keyL [52, 8, r2, r3, r4, r5]) +
      hV (keyT [52, 8, r2, r3, r4, r5]) - hV (keyB [52, 8, r2, r3, r4, r5]) + FzF zq [52, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_8 :
    ∀ r2, r2 < 64 → allowed (code3 52 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 8, r2, r3, r4, r5]) - hH (keyL [52, 8, r2, r3, r4, r5]) +
      hV (keyT [52, 8, r2, r3, r4, r5]) - hV (keyB [52, 8, r2, r3, r4, r5]) + FzF zq [52, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_8 = true := by decide +kernel
  simp only [chkB52_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 9, r2, r3, r4, r5]) - hH (keyL [52, 9, r2, r3, r4, r5]) +
      hV (keyT [52, 9, r2, r3, r4, r5]) - hV (keyB [52, 9, r2, r3, r4, r5]) + FzF zq [52, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_9 :
    ∀ r2, r2 < 64 → allowed (code3 52 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 9, r2, r3, r4, r5]) - hH (keyL [52, 9, r2, r3, r4, r5]) +
      hV (keyT [52, 9, r2, r3, r4, r5]) - hV (keyB [52, 9, r2, r3, r4, r5]) + FzF zq [52, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_9 = true := by decide +kernel
  simp only [chkB52_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 10, r2, r3, r4, r5]) - hH (keyL [52, 10, r2, r3, r4, r5]) +
      hV (keyT [52, 10, r2, r3, r4, r5]) - hV (keyB [52, 10, r2, r3, r4, r5]) + FzF zq [52, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_10 :
    ∀ r2, r2 < 64 → allowed (code3 52 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 10, r2, r3, r4, r5]) - hH (keyL [52, 10, r2, r3, r4, r5]) +
      hV (keyT [52, 10, r2, r3, r4, r5]) - hV (keyB [52, 10, r2, r3, r4, r5]) + FzF zq [52, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_10 = true := by decide +kernel
  simp only [chkB52_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 11, r2, r3, r4, r5]) - hH (keyL [52, 11, r2, r3, r4, r5]) +
      hV (keyT [52, 11, r2, r3, r4, r5]) - hV (keyB [52, 11, r2, r3, r4, r5]) + FzF zq [52, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_11 :
    ∀ r2, r2 < 64 → allowed (code3 52 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 11, r2, r3, r4, r5]) - hH (keyL [52, 11, r2, r3, r4, r5]) +
      hV (keyT [52, 11, r2, r3, r4, r5]) - hV (keyB [52, 11, r2, r3, r4, r5]) + FzF zq [52, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_11 = true := by decide +kernel
  simp only [chkB52_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 12, r2, r3, r4, r5]) - hH (keyL [52, 12, r2, r3, r4, r5]) +
      hV (keyT [52, 12, r2, r3, r4, r5]) - hV (keyB [52, 12, r2, r3, r4, r5]) + FzF zq [52, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_12 :
    ∀ r2, r2 < 64 → allowed (code3 52 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 12, r2, r3, r4, r5]) - hH (keyL [52, 12, r2, r3, r4, r5]) +
      hV (keyT [52, 12, r2, r3, r4, r5]) - hV (keyB [52, 12, r2, r3, r4, r5]) + FzF zq [52, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_12 = true := by decide +kernel
  simp only [chkB52_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 13, r2, r3, r4, r5]) - hH (keyL [52, 13, r2, r3, r4, r5]) +
      hV (keyT [52, 13, r2, r3, r4, r5]) - hV (keyB [52, 13, r2, r3, r4, r5]) + FzF zq [52, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_13 :
    ∀ r2, r2 < 64 → allowed (code3 52 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 13, r2, r3, r4, r5]) - hH (keyL [52, 13, r2, r3, r4, r5]) +
      hV (keyT [52, 13, r2, r3, r4, r5]) - hV (keyB [52, 13, r2, r3, r4, r5]) + FzF zq [52, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_13 = true := by decide +kernel
  simp only [chkB52_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 14, r2, r3, r4, r5]) - hH (keyL [52, 14, r2, r3, r4, r5]) +
      hV (keyT [52, 14, r2, r3, r4, r5]) - hV (keyB [52, 14, r2, r3, r4, r5]) + FzF zq [52, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_14 :
    ∀ r2, r2 < 64 → allowed (code3 52 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 14, r2, r3, r4, r5]) - hH (keyL [52, 14, r2, r3, r4, r5]) +
      hV (keyT [52, 14, r2, r3, r4, r5]) - hV (keyB [52, 14, r2, r3, r4, r5]) + FzF zq [52, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_14 = true := by decide +kernel
  simp only [chkB52_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 15, r2, r3, r4, r5]) - hH (keyL [52, 15, r2, r3, r4, r5]) +
      hV (keyT [52, 15, r2, r3, r4, r5]) - hV (keyB [52, 15, r2, r3, r4, r5]) + FzF zq [52, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_15 :
    ∀ r2, r2 < 64 → allowed (code3 52 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 15, r2, r3, r4, r5]) - hH (keyL [52, 15, r2, r3, r4, r5]) +
      hV (keyT [52, 15, r2, r3, r4, r5]) - hV (keyB [52, 15, r2, r3, r4, r5]) + FzF zq [52, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_15 = true := by decide +kernel
  simp only [chkB52_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 16, r2, r3, r4, r5]) - hH (keyL [52, 16, r2, r3, r4, r5]) +
      hV (keyT [52, 16, r2, r3, r4, r5]) - hV (keyB [52, 16, r2, r3, r4, r5]) + FzF zq [52, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_16 :
    ∀ r2, r2 < 64 → allowed (code3 52 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 16, r2, r3, r4, r5]) - hH (keyL [52, 16, r2, r3, r4, r5]) +
      hV (keyT [52, 16, r2, r3, r4, r5]) - hV (keyB [52, 16, r2, r3, r4, r5]) + FzF zq [52, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_16 = true := by decide +kernel
  simp only [chkB52_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 17, r2, r3, r4, r5]) - hH (keyL [52, 17, r2, r3, r4, r5]) +
      hV (keyT [52, 17, r2, r3, r4, r5]) - hV (keyB [52, 17, r2, r3, r4, r5]) + FzF zq [52, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_17 :
    ∀ r2, r2 < 64 → allowed (code3 52 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 17, r2, r3, r4, r5]) - hH (keyL [52, 17, r2, r3, r4, r5]) +
      hV (keyT [52, 17, r2, r3, r4, r5]) - hV (keyB [52, 17, r2, r3, r4, r5]) + FzF zq [52, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_17 = true := by decide +kernel
  simp only [chkB52_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 18, r2, r3, r4, r5]) - hH (keyL [52, 18, r2, r3, r4, r5]) +
      hV (keyT [52, 18, r2, r3, r4, r5]) - hV (keyB [52, 18, r2, r3, r4, r5]) + FzF zq [52, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_18 :
    ∀ r2, r2 < 64 → allowed (code3 52 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 18, r2, r3, r4, r5]) - hH (keyL [52, 18, r2, r3, r4, r5]) +
      hV (keyT [52, 18, r2, r3, r4, r5]) - hV (keyB [52, 18, r2, r3, r4, r5]) + FzF zq [52, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_18 = true := by decide +kernel
  simp only [chkB52_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 19, r2, r3, r4, r5]) - hH (keyL [52, 19, r2, r3, r4, r5]) +
      hV (keyT [52, 19, r2, r3, r4, r5]) - hV (keyB [52, 19, r2, r3, r4, r5]) + FzF zq [52, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_19 :
    ∀ r2, r2 < 64 → allowed (code3 52 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 19, r2, r3, r4, r5]) - hH (keyL [52, 19, r2, r3, r4, r5]) +
      hV (keyT [52, 19, r2, r3, r4, r5]) - hV (keyB [52, 19, r2, r3, r4, r5]) + FzF zq [52, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_19 = true := by decide +kernel
  simp only [chkB52_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 20, r2, r3, r4, r5]) - hH (keyL [52, 20, r2, r3, r4, r5]) +
      hV (keyT [52, 20, r2, r3, r4, r5]) - hV (keyB [52, 20, r2, r3, r4, r5]) + FzF zq [52, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_20 :
    ∀ r2, r2 < 64 → allowed (code3 52 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 20, r2, r3, r4, r5]) - hH (keyL [52, 20, r2, r3, r4, r5]) +
      hV (keyT [52, 20, r2, r3, r4, r5]) - hV (keyB [52, 20, r2, r3, r4, r5]) + FzF zq [52, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_20 = true := by decide +kernel
  simp only [chkB52_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 21, r2, r3, r4, r5]) - hH (keyL [52, 21, r2, r3, r4, r5]) +
      hV (keyT [52, 21, r2, r3, r4, r5]) - hV (keyB [52, 21, r2, r3, r4, r5]) + FzF zq [52, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_21 :
    ∀ r2, r2 < 64 → allowed (code3 52 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 21, r2, r3, r4, r5]) - hH (keyL [52, 21, r2, r3, r4, r5]) +
      hV (keyT [52, 21, r2, r3, r4, r5]) - hV (keyB [52, 21, r2, r3, r4, r5]) + FzF zq [52, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_21 = true := by decide +kernel
  simp only [chkB52_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 22, r2, r3, r4, r5]) - hH (keyL [52, 22, r2, r3, r4, r5]) +
      hV (keyT [52, 22, r2, r3, r4, r5]) - hV (keyB [52, 22, r2, r3, r4, r5]) + FzF zq [52, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_22 :
    ∀ r2, r2 < 64 → allowed (code3 52 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 22, r2, r3, r4, r5]) - hH (keyL [52, 22, r2, r3, r4, r5]) +
      hV (keyT [52, 22, r2, r3, r4, r5]) - hV (keyB [52, 22, r2, r3, r4, r5]) + FzF zq [52, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_22 = true := by decide +kernel
  simp only [chkB52_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 23, r2, r3, r4, r5]) - hH (keyL [52, 23, r2, r3, r4, r5]) +
      hV (keyT [52, 23, r2, r3, r4, r5]) - hV (keyB [52, 23, r2, r3, r4, r5]) + FzF zq [52, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_23 :
    ∀ r2, r2 < 64 → allowed (code3 52 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 23, r2, r3, r4, r5]) - hH (keyL [52, 23, r2, r3, r4, r5]) +
      hV (keyT [52, 23, r2, r3, r4, r5]) - hV (keyB [52, 23, r2, r3, r4, r5]) + FzF zq [52, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_23 = true := by decide +kernel
  simp only [chkB52_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 24, r2, r3, r4, r5]) - hH (keyL [52, 24, r2, r3, r4, r5]) +
      hV (keyT [52, 24, r2, r3, r4, r5]) - hV (keyB [52, 24, r2, r3, r4, r5]) + FzF zq [52, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_24 :
    ∀ r2, r2 < 64 → allowed (code3 52 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 24, r2, r3, r4, r5]) - hH (keyL [52, 24, r2, r3, r4, r5]) +
      hV (keyT [52, 24, r2, r3, r4, r5]) - hV (keyB [52, 24, r2, r3, r4, r5]) + FzF zq [52, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_24 = true := by decide +kernel
  simp only [chkB52_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 25, r2, r3, r4, r5]) - hH (keyL [52, 25, r2, r3, r4, r5]) +
      hV (keyT [52, 25, r2, r3, r4, r5]) - hV (keyB [52, 25, r2, r3, r4, r5]) + FzF zq [52, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_25 :
    ∀ r2, r2 < 64 → allowed (code3 52 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 25, r2, r3, r4, r5]) - hH (keyL [52, 25, r2, r3, r4, r5]) +
      hV (keyT [52, 25, r2, r3, r4, r5]) - hV (keyB [52, 25, r2, r3, r4, r5]) + FzF zq [52, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_25 = true := by decide +kernel
  simp only [chkB52_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 26, r2, r3, r4, r5]) - hH (keyL [52, 26, r2, r3, r4, r5]) +
      hV (keyT [52, 26, r2, r3, r4, r5]) - hV (keyB [52, 26, r2, r3, r4, r5]) + FzF zq [52, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_26 :
    ∀ r2, r2 < 64 → allowed (code3 52 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 26, r2, r3, r4, r5]) - hH (keyL [52, 26, r2, r3, r4, r5]) +
      hV (keyT [52, 26, r2, r3, r4, r5]) - hV (keyB [52, 26, r2, r3, r4, r5]) + FzF zq [52, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_26 = true := by decide +kernel
  simp only [chkB52_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 27, r2, r3, r4, r5]) - hH (keyL [52, 27, r2, r3, r4, r5]) +
      hV (keyT [52, 27, r2, r3, r4, r5]) - hV (keyB [52, 27, r2, r3, r4, r5]) + FzF zq [52, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_27 :
    ∀ r2, r2 < 64 → allowed (code3 52 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 27, r2, r3, r4, r5]) - hH (keyL [52, 27, r2, r3, r4, r5]) +
      hV (keyT [52, 27, r2, r3, r4, r5]) - hV (keyB [52, 27, r2, r3, r4, r5]) + FzF zq [52, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_27 = true := by decide +kernel
  simp only [chkB52_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 28, r2, r3, r4, r5]) - hH (keyL [52, 28, r2, r3, r4, r5]) +
      hV (keyT [52, 28, r2, r3, r4, r5]) - hV (keyB [52, 28, r2, r3, r4, r5]) + FzF zq [52, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_28 :
    ∀ r2, r2 < 64 → allowed (code3 52 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 28, r2, r3, r4, r5]) - hH (keyL [52, 28, r2, r3, r4, r5]) +
      hV (keyT [52, 28, r2, r3, r4, r5]) - hV (keyB [52, 28, r2, r3, r4, r5]) + FzF zq [52, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_28 = true := by decide +kernel
  simp only [chkB52_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 29, r2, r3, r4, r5]) - hH (keyL [52, 29, r2, r3, r4, r5]) +
      hV (keyT [52, 29, r2, r3, r4, r5]) - hV (keyB [52, 29, r2, r3, r4, r5]) + FzF zq [52, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_29 :
    ∀ r2, r2 < 64 → allowed (code3 52 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 29, r2, r3, r4, r5]) - hH (keyL [52, 29, r2, r3, r4, r5]) +
      hV (keyT [52, 29, r2, r3, r4, r5]) - hV (keyB [52, 29, r2, r3, r4, r5]) + FzF zq [52, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_29 = true := by decide +kernel
  simp only [chkB52_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 30, r2, r3, r4, r5]) - hH (keyL [52, 30, r2, r3, r4, r5]) +
      hV (keyT [52, 30, r2, r3, r4, r5]) - hV (keyB [52, 30, r2, r3, r4, r5]) + FzF zq [52, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_30 :
    ∀ r2, r2 < 64 → allowed (code3 52 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 30, r2, r3, r4, r5]) - hH (keyL [52, 30, r2, r3, r4, r5]) +
      hV (keyT [52, 30, r2, r3, r4, r5]) - hV (keyB [52, 30, r2, r3, r4, r5]) + FzF zq [52, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_30 = true := by decide +kernel
  simp only [chkB52_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 31, r2, r3, r4, r5]) - hH (keyL [52, 31, r2, r3, r4, r5]) +
      hV (keyT [52, 31, r2, r3, r4, r5]) - hV (keyB [52, 31, r2, r3, r4, r5]) + FzF zq [52, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_31 :
    ∀ r2, r2 < 64 → allowed (code3 52 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 31, r2, r3, r4, r5]) - hH (keyL [52, 31, r2, r3, r4, r5]) +
      hV (keyT [52, 31, r2, r3, r4, r5]) - hV (keyB [52, 31, r2, r3, r4, r5]) + FzF zq [52, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_31 = true := by decide +kernel
  simp only [chkB52_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 32, r2, r3, r4, r5]) - hH (keyL [52, 32, r2, r3, r4, r5]) +
      hV (keyT [52, 32, r2, r3, r4, r5]) - hV (keyB [52, 32, r2, r3, r4, r5]) + FzF zq [52, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_32 :
    ∀ r2, r2 < 64 → allowed (code3 52 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 32, r2, r3, r4, r5]) - hH (keyL [52, 32, r2, r3, r4, r5]) +
      hV (keyT [52, 32, r2, r3, r4, r5]) - hV (keyB [52, 32, r2, r3, r4, r5]) + FzF zq [52, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_32 = true := by decide +kernel
  simp only [chkB52_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 33, r2, r3, r4, r5]) - hH (keyL [52, 33, r2, r3, r4, r5]) +
      hV (keyT [52, 33, r2, r3, r4, r5]) - hV (keyB [52, 33, r2, r3, r4, r5]) + FzF zq [52, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_33 :
    ∀ r2, r2 < 64 → allowed (code3 52 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 33, r2, r3, r4, r5]) - hH (keyL [52, 33, r2, r3, r4, r5]) +
      hV (keyT [52, 33, r2, r3, r4, r5]) - hV (keyB [52, 33, r2, r3, r4, r5]) + FzF zq [52, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_33 = true := by decide +kernel
  simp only [chkB52_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 34, r2, r3, r4, r5]) - hH (keyL [52, 34, r2, r3, r4, r5]) +
      hV (keyT [52, 34, r2, r3, r4, r5]) - hV (keyB [52, 34, r2, r3, r4, r5]) + FzF zq [52, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_34 :
    ∀ r2, r2 < 64 → allowed (code3 52 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 34, r2, r3, r4, r5]) - hH (keyL [52, 34, r2, r3, r4, r5]) +
      hV (keyT [52, 34, r2, r3, r4, r5]) - hV (keyB [52, 34, r2, r3, r4, r5]) + FzF zq [52, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_34 = true := by decide +kernel
  simp only [chkB52_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 35, r2, r3, r4, r5]) - hH (keyL [52, 35, r2, r3, r4, r5]) +
      hV (keyT [52, 35, r2, r3, r4, r5]) - hV (keyB [52, 35, r2, r3, r4, r5]) + FzF zq [52, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_35 :
    ∀ r2, r2 < 64 → allowed (code3 52 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 35, r2, r3, r4, r5]) - hH (keyL [52, 35, r2, r3, r4, r5]) +
      hV (keyT [52, 35, r2, r3, r4, r5]) - hV (keyB [52, 35, r2, r3, r4, r5]) + FzF zq [52, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_35 = true := by decide +kernel
  simp only [chkB52_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 36, r2, r3, r4, r5]) - hH (keyL [52, 36, r2, r3, r4, r5]) +
      hV (keyT [52, 36, r2, r3, r4, r5]) - hV (keyB [52, 36, r2, r3, r4, r5]) + FzF zq [52, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_36 :
    ∀ r2, r2 < 64 → allowed (code3 52 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 36, r2, r3, r4, r5]) - hH (keyL [52, 36, r2, r3, r4, r5]) +
      hV (keyT [52, 36, r2, r3, r4, r5]) - hV (keyB [52, 36, r2, r3, r4, r5]) + FzF zq [52, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_36 = true := by decide +kernel
  simp only [chkB52_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 37, r2, r3, r4, r5]) - hH (keyL [52, 37, r2, r3, r4, r5]) +
      hV (keyT [52, 37, r2, r3, r4, r5]) - hV (keyB [52, 37, r2, r3, r4, r5]) + FzF zq [52, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_37 :
    ∀ r2, r2 < 64 → allowed (code3 52 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 37, r2, r3, r4, r5]) - hH (keyL [52, 37, r2, r3, r4, r5]) +
      hV (keyT [52, 37, r2, r3, r4, r5]) - hV (keyB [52, 37, r2, r3, r4, r5]) + FzF zq [52, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_37 = true := by decide +kernel
  simp only [chkB52_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 38, r2, r3, r4, r5]) - hH (keyL [52, 38, r2, r3, r4, r5]) +
      hV (keyT [52, 38, r2, r3, r4, r5]) - hV (keyB [52, 38, r2, r3, r4, r5]) + FzF zq [52, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_38 :
    ∀ r2, r2 < 64 → allowed (code3 52 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 38, r2, r3, r4, r5]) - hH (keyL [52, 38, r2, r3, r4, r5]) +
      hV (keyT [52, 38, r2, r3, r4, r5]) - hV (keyB [52, 38, r2, r3, r4, r5]) + FzF zq [52, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_38 = true := by decide +kernel
  simp only [chkB52_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 39, r2, r3, r4, r5]) - hH (keyL [52, 39, r2, r3, r4, r5]) +
      hV (keyT [52, 39, r2, r3, r4, r5]) - hV (keyB [52, 39, r2, r3, r4, r5]) + FzF zq [52, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_39 :
    ∀ r2, r2 < 64 → allowed (code3 52 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 39, r2, r3, r4, r5]) - hH (keyL [52, 39, r2, r3, r4, r5]) +
      hV (keyT [52, 39, r2, r3, r4, r5]) - hV (keyB [52, 39, r2, r3, r4, r5]) + FzF zq [52, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_39 = true := by decide +kernel
  simp only [chkB52_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 40, r2, r3, r4, r5]) - hH (keyL [52, 40, r2, r3, r4, r5]) +
      hV (keyT [52, 40, r2, r3, r4, r5]) - hV (keyB [52, 40, r2, r3, r4, r5]) + FzF zq [52, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_40 :
    ∀ r2, r2 < 64 → allowed (code3 52 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 40, r2, r3, r4, r5]) - hH (keyL [52, 40, r2, r3, r4, r5]) +
      hV (keyT [52, 40, r2, r3, r4, r5]) - hV (keyB [52, 40, r2, r3, r4, r5]) + FzF zq [52, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_40 = true := by decide +kernel
  simp only [chkB52_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 41, r2, r3, r4, r5]) - hH (keyL [52, 41, r2, r3, r4, r5]) +
      hV (keyT [52, 41, r2, r3, r4, r5]) - hV (keyB [52, 41, r2, r3, r4, r5]) + FzF zq [52, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_41 :
    ∀ r2, r2 < 64 → allowed (code3 52 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 41, r2, r3, r4, r5]) - hH (keyL [52, 41, r2, r3, r4, r5]) +
      hV (keyT [52, 41, r2, r3, r4, r5]) - hV (keyB [52, 41, r2, r3, r4, r5]) + FzF zq [52, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_41 = true := by decide +kernel
  simp only [chkB52_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 42, r2, r3, r4, r5]) - hH (keyL [52, 42, r2, r3, r4, r5]) +
      hV (keyT [52, 42, r2, r3, r4, r5]) - hV (keyB [52, 42, r2, r3, r4, r5]) + FzF zq [52, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_42 :
    ∀ r2, r2 < 64 → allowed (code3 52 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 42, r2, r3, r4, r5]) - hH (keyL [52, 42, r2, r3, r4, r5]) +
      hV (keyT [52, 42, r2, r3, r4, r5]) - hV (keyB [52, 42, r2, r3, r4, r5]) + FzF zq [52, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_42 = true := by decide +kernel
  simp only [chkB52_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 43, r2, r3, r4, r5]) - hH (keyL [52, 43, r2, r3, r4, r5]) +
      hV (keyT [52, 43, r2, r3, r4, r5]) - hV (keyB [52, 43, r2, r3, r4, r5]) + FzF zq [52, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_43 :
    ∀ r2, r2 < 64 → allowed (code3 52 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 43, r2, r3, r4, r5]) - hH (keyL [52, 43, r2, r3, r4, r5]) +
      hV (keyT [52, 43, r2, r3, r4, r5]) - hV (keyB [52, 43, r2, r3, r4, r5]) + FzF zq [52, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_43 = true := by decide +kernel
  simp only [chkB52_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 44, r2, r3, r4, r5]) - hH (keyL [52, 44, r2, r3, r4, r5]) +
      hV (keyT [52, 44, r2, r3, r4, r5]) - hV (keyB [52, 44, r2, r3, r4, r5]) + FzF zq [52, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_44 :
    ∀ r2, r2 < 64 → allowed (code3 52 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 44, r2, r3, r4, r5]) - hH (keyL [52, 44, r2, r3, r4, r5]) +
      hV (keyT [52, 44, r2, r3, r4, r5]) - hV (keyB [52, 44, r2, r3, r4, r5]) + FzF zq [52, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_44 = true := by decide +kernel
  simp only [chkB52_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 45, r2, r3, r4, r5]) - hH (keyL [52, 45, r2, r3, r4, r5]) +
      hV (keyT [52, 45, r2, r3, r4, r5]) - hV (keyB [52, 45, r2, r3, r4, r5]) + FzF zq [52, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_45 :
    ∀ r2, r2 < 64 → allowed (code3 52 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 45, r2, r3, r4, r5]) - hH (keyL [52, 45, r2, r3, r4, r5]) +
      hV (keyT [52, 45, r2, r3, r4, r5]) - hV (keyB [52, 45, r2, r3, r4, r5]) + FzF zq [52, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_45 = true := by decide +kernel
  simp only [chkB52_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 46, r2, r3, r4, r5]) - hH (keyL [52, 46, r2, r3, r4, r5]) +
      hV (keyT [52, 46, r2, r3, r4, r5]) - hV (keyB [52, 46, r2, r3, r4, r5]) + FzF zq [52, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_46 :
    ∀ r2, r2 < 64 → allowed (code3 52 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 46, r2, r3, r4, r5]) - hH (keyL [52, 46, r2, r3, r4, r5]) +
      hV (keyT [52, 46, r2, r3, r4, r5]) - hV (keyB [52, 46, r2, r3, r4, r5]) + FzF zq [52, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_46 = true := by decide +kernel
  simp only [chkB52_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 47, r2, r3, r4, r5]) - hH (keyL [52, 47, r2, r3, r4, r5]) +
      hV (keyT [52, 47, r2, r3, r4, r5]) - hV (keyB [52, 47, r2, r3, r4, r5]) + FzF zq [52, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_47 :
    ∀ r2, r2 < 64 → allowed (code3 52 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 47, r2, r3, r4, r5]) - hH (keyL [52, 47, r2, r3, r4, r5]) +
      hV (keyT [52, 47, r2, r3, r4, r5]) - hV (keyB [52, 47, r2, r3, r4, r5]) + FzF zq [52, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_47 = true := by decide +kernel
  simp only [chkB52_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 48, r2, r3, r4, r5]) - hH (keyL [52, 48, r2, r3, r4, r5]) +
      hV (keyT [52, 48, r2, r3, r4, r5]) - hV (keyB [52, 48, r2, r3, r4, r5]) + FzF zq [52, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_48 :
    ∀ r2, r2 < 64 → allowed (code3 52 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 48, r2, r3, r4, r5]) - hH (keyL [52, 48, r2, r3, r4, r5]) +
      hV (keyT [52, 48, r2, r3, r4, r5]) - hV (keyB [52, 48, r2, r3, r4, r5]) + FzF zq [52, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_48 = true := by decide +kernel
  simp only [chkB52_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 49, r2, r3, r4, r5]) - hH (keyL [52, 49, r2, r3, r4, r5]) +
      hV (keyT [52, 49, r2, r3, r4, r5]) - hV (keyB [52, 49, r2, r3, r4, r5]) + FzF zq [52, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_49 :
    ∀ r2, r2 < 64 → allowed (code3 52 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 49, r2, r3, r4, r5]) - hH (keyL [52, 49, r2, r3, r4, r5]) +
      hV (keyT [52, 49, r2, r3, r4, r5]) - hV (keyB [52, 49, r2, r3, r4, r5]) + FzF zq [52, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_49 = true := by decide +kernel
  simp only [chkB52_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 50, r2, r3, r4, r5]) - hH (keyL [52, 50, r2, r3, r4, r5]) +
      hV (keyT [52, 50, r2, r3, r4, r5]) - hV (keyB [52, 50, r2, r3, r4, r5]) + FzF zq [52, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_50 :
    ∀ r2, r2 < 64 → allowed (code3 52 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 50, r2, r3, r4, r5]) - hH (keyL [52, 50, r2, r3, r4, r5]) +
      hV (keyT [52, 50, r2, r3, r4, r5]) - hV (keyB [52, 50, r2, r3, r4, r5]) + FzF zq [52, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_50 = true := by decide +kernel
  simp only [chkB52_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 51, r2, r3, r4, r5]) - hH (keyL [52, 51, r2, r3, r4, r5]) +
      hV (keyT [52, 51, r2, r3, r4, r5]) - hV (keyB [52, 51, r2, r3, r4, r5]) + FzF zq [52, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_51 :
    ∀ r2, r2 < 64 → allowed (code3 52 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 51, r2, r3, r4, r5]) - hH (keyL [52, 51, r2, r3, r4, r5]) +
      hV (keyT [52, 51, r2, r3, r4, r5]) - hV (keyB [52, 51, r2, r3, r4, r5]) + FzF zq [52, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_51 = true := by decide +kernel
  simp only [chkB52_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 52, r2, r3, r4, r5]) - hH (keyL [52, 52, r2, r3, r4, r5]) +
      hV (keyT [52, 52, r2, r3, r4, r5]) - hV (keyB [52, 52, r2, r3, r4, r5]) + FzF zq [52, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_52 :
    ∀ r2, r2 < 64 → allowed (code3 52 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 52, r2, r3, r4, r5]) - hH (keyL [52, 52, r2, r3, r4, r5]) +
      hV (keyT [52, 52, r2, r3, r4, r5]) - hV (keyB [52, 52, r2, r3, r4, r5]) + FzF zq [52, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_52 = true := by decide +kernel
  simp only [chkB52_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 53, r2, r3, r4, r5]) - hH (keyL [52, 53, r2, r3, r4, r5]) +
      hV (keyT [52, 53, r2, r3, r4, r5]) - hV (keyB [52, 53, r2, r3, r4, r5]) + FzF zq [52, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_53 :
    ∀ r2, r2 < 64 → allowed (code3 52 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 53, r2, r3, r4, r5]) - hH (keyL [52, 53, r2, r3, r4, r5]) +
      hV (keyT [52, 53, r2, r3, r4, r5]) - hV (keyB [52, 53, r2, r3, r4, r5]) + FzF zq [52, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_53 = true := by decide +kernel
  simp only [chkB52_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 54, r2, r3, r4, r5]) - hH (keyL [52, 54, r2, r3, r4, r5]) +
      hV (keyT [52, 54, r2, r3, r4, r5]) - hV (keyB [52, 54, r2, r3, r4, r5]) + FzF zq [52, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_54 :
    ∀ r2, r2 < 64 → allowed (code3 52 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 54, r2, r3, r4, r5]) - hH (keyL [52, 54, r2, r3, r4, r5]) +
      hV (keyT [52, 54, r2, r3, r4, r5]) - hV (keyB [52, 54, r2, r3, r4, r5]) + FzF zq [52, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_54 = true := by decide +kernel
  simp only [chkB52_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 55, r2, r3, r4, r5]) - hH (keyL [52, 55, r2, r3, r4, r5]) +
      hV (keyT [52, 55, r2, r3, r4, r5]) - hV (keyB [52, 55, r2, r3, r4, r5]) + FzF zq [52, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_55 :
    ∀ r2, r2 < 64 → allowed (code3 52 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 55, r2, r3, r4, r5]) - hH (keyL [52, 55, r2, r3, r4, r5]) +
      hV (keyT [52, 55, r2, r3, r4, r5]) - hV (keyB [52, 55, r2, r3, r4, r5]) + FzF zq [52, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_55 = true := by decide +kernel
  simp only [chkB52_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 56, r2, r3, r4, r5]) - hH (keyL [52, 56, r2, r3, r4, r5]) +
      hV (keyT [52, 56, r2, r3, r4, r5]) - hV (keyB [52, 56, r2, r3, r4, r5]) + FzF zq [52, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_56 :
    ∀ r2, r2 < 64 → allowed (code3 52 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 56, r2, r3, r4, r5]) - hH (keyL [52, 56, r2, r3, r4, r5]) +
      hV (keyT [52, 56, r2, r3, r4, r5]) - hV (keyB [52, 56, r2, r3, r4, r5]) + FzF zq [52, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_56 = true := by decide +kernel
  simp only [chkB52_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 57, r2, r3, r4, r5]) - hH (keyL [52, 57, r2, r3, r4, r5]) +
      hV (keyT [52, 57, r2, r3, r4, r5]) - hV (keyB [52, 57, r2, r3, r4, r5]) + FzF zq [52, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_57 :
    ∀ r2, r2 < 64 → allowed (code3 52 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 57, r2, r3, r4, r5]) - hH (keyL [52, 57, r2, r3, r4, r5]) +
      hV (keyT [52, 57, r2, r3, r4, r5]) - hV (keyB [52, 57, r2, r3, r4, r5]) + FzF zq [52, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_57 = true := by decide +kernel
  simp only [chkB52_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 58, r2, r3, r4, r5]) - hH (keyL [52, 58, r2, r3, r4, r5]) +
      hV (keyT [52, 58, r2, r3, r4, r5]) - hV (keyB [52, 58, r2, r3, r4, r5]) + FzF zq [52, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_58 :
    ∀ r2, r2 < 64 → allowed (code3 52 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 58, r2, r3, r4, r5]) - hH (keyL [52, 58, r2, r3, r4, r5]) +
      hV (keyT [52, 58, r2, r3, r4, r5]) - hV (keyB [52, 58, r2, r3, r4, r5]) + FzF zq [52, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_58 = true := by decide +kernel
  simp only [chkB52_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 59, r2, r3, r4, r5]) - hH (keyL [52, 59, r2, r3, r4, r5]) +
      hV (keyT [52, 59, r2, r3, r4, r5]) - hV (keyB [52, 59, r2, r3, r4, r5]) + FzF zq [52, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_59 :
    ∀ r2, r2 < 64 → allowed (code3 52 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 59, r2, r3, r4, r5]) - hH (keyL [52, 59, r2, r3, r4, r5]) +
      hV (keyT [52, 59, r2, r3, r4, r5]) - hV (keyB [52, 59, r2, r3, r4, r5]) + FzF zq [52, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_59 = true := by decide +kernel
  simp only [chkB52_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 60, r2, r3, r4, r5]) - hH (keyL [52, 60, r2, r3, r4, r5]) +
      hV (keyT [52, 60, r2, r3, r4, r5]) - hV (keyB [52, 60, r2, r3, r4, r5]) + FzF zq [52, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_60 :
    ∀ r2, r2 < 64 → allowed (code3 52 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 60, r2, r3, r4, r5]) - hH (keyL [52, 60, r2, r3, r4, r5]) +
      hV (keyT [52, 60, r2, r3, r4, r5]) - hV (keyB [52, 60, r2, r3, r4, r5]) + FzF zq [52, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_60 = true := by decide +kernel
  simp only [chkB52_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 61, r2, r3, r4, r5]) - hH (keyL [52, 61, r2, r3, r4, r5]) +
      hV (keyT [52, 61, r2, r3, r4, r5]) - hV (keyB [52, 61, r2, r3, r4, r5]) + FzF zq [52, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_61 :
    ∀ r2, r2 < 64 → allowed (code3 52 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 61, r2, r3, r4, r5]) - hH (keyL [52, 61, r2, r3, r4, r5]) +
      hV (keyT [52, 61, r2, r3, r4, r5]) - hV (keyB [52, 61, r2, r3, r4, r5]) + FzF zq [52, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_61 = true := by decide +kernel
  simp only [chkB52_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 62, r2, r3, r4, r5]) - hH (keyL [52, 62, r2, r3, r4, r5]) +
      hV (keyT [52, 62, r2, r3, r4, r5]) - hV (keyB [52, 62, r2, r3, r4, r5]) + FzF zq [52, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_62 :
    ∀ r2, r2 < 64 → allowed (code3 52 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 62, r2, r3, r4, r5]) - hH (keyL [52, 62, r2, r3, r4, r5]) +
      hV (keyT [52, 62, r2, r3, r4, r5]) - hV (keyB [52, 62, r2, r3, r4, r5]) + FzF zq [52, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_62 = true := by decide +kernel
  simp only [chkB52_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB52_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 52 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [52, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 63, r2, r3, r4, r5]) - hH (keyL [52, 63, r2, r3, r4, r5]) +
      hV (keyT [52, 63, r2, r3, r4, r5]) - hV (keyB [52, 63, r2, r3, r4, r5]) + FzF zq [52, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk52_63 :
    ∀ r2, r2 < 64 → allowed (code3 52 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, 63, r2, r3, r4, r5]) - hH (keyL [52, 63, r2, r3, r4, r5]) +
      hV (keyT [52, 63, r2, r3, r4, r5]) - hV (keyB [52, 63, r2, r3, r4, r5]) + FzF zq [52, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB52_63 = true := by decide +kernel
  simp only [chkB52_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 52 satisfies the certificate inequality. -/
theorem chk52 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 52 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [52, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [52, r1, r2, r3, r4, r5]) - hH (keyL [52, r1, r2, r3, r4, r5]) +
      hV (keyT [52, r1, r2, r3, r4, r5]) - hV (keyB [52, r1, r2, r3, r4, r5]) + FzF zq [52, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk52_0
  · exact chk52_1
  · exact chk52_2
  · exact chk52_3
  · exact chk52_4
  · exact chk52_5
  · exact chk52_6
  · exact chk52_7
  · exact chk52_8
  · exact chk52_9
  · exact chk52_10
  · exact chk52_11
  · exact chk52_12
  · exact chk52_13
  · exact chk52_14
  · exact chk52_15
  · exact chk52_16
  · exact chk52_17
  · exact chk52_18
  · exact chk52_19
  · exact chk52_20
  · exact chk52_21
  · exact chk52_22
  · exact chk52_23
  · exact chk52_24
  · exact chk52_25
  · exact chk52_26
  · exact chk52_27
  · exact chk52_28
  · exact chk52_29
  · exact chk52_30
  · exact chk52_31
  · exact chk52_32
  · exact chk52_33
  · exact chk52_34
  · exact chk52_35
  · exact chk52_36
  · exact chk52_37
  · exact chk52_38
  · exact chk52_39
  · exact chk52_40
  · exact chk52_41
  · exact chk52_42
  · exact chk52_43
  · exact chk52_44
  · exact chk52_45
  · exact chk52_46
  · exact chk52_47
  · exact chk52_48
  · exact chk52_49
  · exact chk52_50
  · exact chk52_51
  · exact chk52_52
  · exact chk52_53
  · exact chk52_54
  · exact chk52_55
  · exact chk52_56
  · exact chk52_57
  · exact chk52_58
  · exact chk52_59
  · exact chk52_60
  · exact chk52_61
  · exact chk52_62
  · exact chk52_63

end ThinCoupled.Proto6
