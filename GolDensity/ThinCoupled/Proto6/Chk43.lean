import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB43_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 0, r2, r3, r4, r5]) - hH (keyL [43, 0, r2, r3, r4, r5]) +
      hV (keyT [43, 0, r2, r3, r4, r5]) - hV (keyB [43, 0, r2, r3, r4, r5]) + FzF zq [43, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_0 :
    ∀ r2, r2 < 64 → allowed (code3 43 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 0, r2, r3, r4, r5]) - hH (keyL [43, 0, r2, r3, r4, r5]) +
      hV (keyT [43, 0, r2, r3, r4, r5]) - hV (keyB [43, 0, r2, r3, r4, r5]) + FzF zq [43, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_0 = true := by decide +kernel
  simp only [chkB43_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 1, r2, r3, r4, r5]) - hH (keyL [43, 1, r2, r3, r4, r5]) +
      hV (keyT [43, 1, r2, r3, r4, r5]) - hV (keyB [43, 1, r2, r3, r4, r5]) + FzF zq [43, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_1 :
    ∀ r2, r2 < 64 → allowed (code3 43 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 1, r2, r3, r4, r5]) - hH (keyL [43, 1, r2, r3, r4, r5]) +
      hV (keyT [43, 1, r2, r3, r4, r5]) - hV (keyB [43, 1, r2, r3, r4, r5]) + FzF zq [43, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_1 = true := by decide +kernel
  simp only [chkB43_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 2, r2, r3, r4, r5]) - hH (keyL [43, 2, r2, r3, r4, r5]) +
      hV (keyT [43, 2, r2, r3, r4, r5]) - hV (keyB [43, 2, r2, r3, r4, r5]) + FzF zq [43, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_2 :
    ∀ r2, r2 < 64 → allowed (code3 43 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 2, r2, r3, r4, r5]) - hH (keyL [43, 2, r2, r3, r4, r5]) +
      hV (keyT [43, 2, r2, r3, r4, r5]) - hV (keyB [43, 2, r2, r3, r4, r5]) + FzF zq [43, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_2 = true := by decide +kernel
  simp only [chkB43_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 3, r2, r3, r4, r5]) - hH (keyL [43, 3, r2, r3, r4, r5]) +
      hV (keyT [43, 3, r2, r3, r4, r5]) - hV (keyB [43, 3, r2, r3, r4, r5]) + FzF zq [43, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_3 :
    ∀ r2, r2 < 64 → allowed (code3 43 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 3, r2, r3, r4, r5]) - hH (keyL [43, 3, r2, r3, r4, r5]) +
      hV (keyT [43, 3, r2, r3, r4, r5]) - hV (keyB [43, 3, r2, r3, r4, r5]) + FzF zq [43, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_3 = true := by decide +kernel
  simp only [chkB43_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 4, r2, r3, r4, r5]) - hH (keyL [43, 4, r2, r3, r4, r5]) +
      hV (keyT [43, 4, r2, r3, r4, r5]) - hV (keyB [43, 4, r2, r3, r4, r5]) + FzF zq [43, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_4 :
    ∀ r2, r2 < 64 → allowed (code3 43 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 4, r2, r3, r4, r5]) - hH (keyL [43, 4, r2, r3, r4, r5]) +
      hV (keyT [43, 4, r2, r3, r4, r5]) - hV (keyB [43, 4, r2, r3, r4, r5]) + FzF zq [43, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_4 = true := by decide +kernel
  simp only [chkB43_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 5, r2, r3, r4, r5]) - hH (keyL [43, 5, r2, r3, r4, r5]) +
      hV (keyT [43, 5, r2, r3, r4, r5]) - hV (keyB [43, 5, r2, r3, r4, r5]) + FzF zq [43, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_5 :
    ∀ r2, r2 < 64 → allowed (code3 43 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 5, r2, r3, r4, r5]) - hH (keyL [43, 5, r2, r3, r4, r5]) +
      hV (keyT [43, 5, r2, r3, r4, r5]) - hV (keyB [43, 5, r2, r3, r4, r5]) + FzF zq [43, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_5 = true := by decide +kernel
  simp only [chkB43_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 6, r2, r3, r4, r5]) - hH (keyL [43, 6, r2, r3, r4, r5]) +
      hV (keyT [43, 6, r2, r3, r4, r5]) - hV (keyB [43, 6, r2, r3, r4, r5]) + FzF zq [43, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_6 :
    ∀ r2, r2 < 64 → allowed (code3 43 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 6, r2, r3, r4, r5]) - hH (keyL [43, 6, r2, r3, r4, r5]) +
      hV (keyT [43, 6, r2, r3, r4, r5]) - hV (keyB [43, 6, r2, r3, r4, r5]) + FzF zq [43, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_6 = true := by decide +kernel
  simp only [chkB43_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 7, r2, r3, r4, r5]) - hH (keyL [43, 7, r2, r3, r4, r5]) +
      hV (keyT [43, 7, r2, r3, r4, r5]) - hV (keyB [43, 7, r2, r3, r4, r5]) + FzF zq [43, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_7 :
    ∀ r2, r2 < 64 → allowed (code3 43 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 7, r2, r3, r4, r5]) - hH (keyL [43, 7, r2, r3, r4, r5]) +
      hV (keyT [43, 7, r2, r3, r4, r5]) - hV (keyB [43, 7, r2, r3, r4, r5]) + FzF zq [43, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_7 = true := by decide +kernel
  simp only [chkB43_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 8, r2, r3, r4, r5]) - hH (keyL [43, 8, r2, r3, r4, r5]) +
      hV (keyT [43, 8, r2, r3, r4, r5]) - hV (keyB [43, 8, r2, r3, r4, r5]) + FzF zq [43, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_8 :
    ∀ r2, r2 < 64 → allowed (code3 43 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 8, r2, r3, r4, r5]) - hH (keyL [43, 8, r2, r3, r4, r5]) +
      hV (keyT [43, 8, r2, r3, r4, r5]) - hV (keyB [43, 8, r2, r3, r4, r5]) + FzF zq [43, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_8 = true := by decide +kernel
  simp only [chkB43_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 9, r2, r3, r4, r5]) - hH (keyL [43, 9, r2, r3, r4, r5]) +
      hV (keyT [43, 9, r2, r3, r4, r5]) - hV (keyB [43, 9, r2, r3, r4, r5]) + FzF zq [43, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_9 :
    ∀ r2, r2 < 64 → allowed (code3 43 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 9, r2, r3, r4, r5]) - hH (keyL [43, 9, r2, r3, r4, r5]) +
      hV (keyT [43, 9, r2, r3, r4, r5]) - hV (keyB [43, 9, r2, r3, r4, r5]) + FzF zq [43, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_9 = true := by decide +kernel
  simp only [chkB43_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 10, r2, r3, r4, r5]) - hH (keyL [43, 10, r2, r3, r4, r5]) +
      hV (keyT [43, 10, r2, r3, r4, r5]) - hV (keyB [43, 10, r2, r3, r4, r5]) + FzF zq [43, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_10 :
    ∀ r2, r2 < 64 → allowed (code3 43 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 10, r2, r3, r4, r5]) - hH (keyL [43, 10, r2, r3, r4, r5]) +
      hV (keyT [43, 10, r2, r3, r4, r5]) - hV (keyB [43, 10, r2, r3, r4, r5]) + FzF zq [43, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_10 = true := by decide +kernel
  simp only [chkB43_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 11, r2, r3, r4, r5]) - hH (keyL [43, 11, r2, r3, r4, r5]) +
      hV (keyT [43, 11, r2, r3, r4, r5]) - hV (keyB [43, 11, r2, r3, r4, r5]) + FzF zq [43, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_11 :
    ∀ r2, r2 < 64 → allowed (code3 43 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 11, r2, r3, r4, r5]) - hH (keyL [43, 11, r2, r3, r4, r5]) +
      hV (keyT [43, 11, r2, r3, r4, r5]) - hV (keyB [43, 11, r2, r3, r4, r5]) + FzF zq [43, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_11 = true := by decide +kernel
  simp only [chkB43_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 12, r2, r3, r4, r5]) - hH (keyL [43, 12, r2, r3, r4, r5]) +
      hV (keyT [43, 12, r2, r3, r4, r5]) - hV (keyB [43, 12, r2, r3, r4, r5]) + FzF zq [43, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_12 :
    ∀ r2, r2 < 64 → allowed (code3 43 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 12, r2, r3, r4, r5]) - hH (keyL [43, 12, r2, r3, r4, r5]) +
      hV (keyT [43, 12, r2, r3, r4, r5]) - hV (keyB [43, 12, r2, r3, r4, r5]) + FzF zq [43, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_12 = true := by decide +kernel
  simp only [chkB43_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 13, r2, r3, r4, r5]) - hH (keyL [43, 13, r2, r3, r4, r5]) +
      hV (keyT [43, 13, r2, r3, r4, r5]) - hV (keyB [43, 13, r2, r3, r4, r5]) + FzF zq [43, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_13 :
    ∀ r2, r2 < 64 → allowed (code3 43 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 13, r2, r3, r4, r5]) - hH (keyL [43, 13, r2, r3, r4, r5]) +
      hV (keyT [43, 13, r2, r3, r4, r5]) - hV (keyB [43, 13, r2, r3, r4, r5]) + FzF zq [43, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_13 = true := by decide +kernel
  simp only [chkB43_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 14, r2, r3, r4, r5]) - hH (keyL [43, 14, r2, r3, r4, r5]) +
      hV (keyT [43, 14, r2, r3, r4, r5]) - hV (keyB [43, 14, r2, r3, r4, r5]) + FzF zq [43, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_14 :
    ∀ r2, r2 < 64 → allowed (code3 43 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 14, r2, r3, r4, r5]) - hH (keyL [43, 14, r2, r3, r4, r5]) +
      hV (keyT [43, 14, r2, r3, r4, r5]) - hV (keyB [43, 14, r2, r3, r4, r5]) + FzF zq [43, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_14 = true := by decide +kernel
  simp only [chkB43_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 15, r2, r3, r4, r5]) - hH (keyL [43, 15, r2, r3, r4, r5]) +
      hV (keyT [43, 15, r2, r3, r4, r5]) - hV (keyB [43, 15, r2, r3, r4, r5]) + FzF zq [43, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_15 :
    ∀ r2, r2 < 64 → allowed (code3 43 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 15, r2, r3, r4, r5]) - hH (keyL [43, 15, r2, r3, r4, r5]) +
      hV (keyT [43, 15, r2, r3, r4, r5]) - hV (keyB [43, 15, r2, r3, r4, r5]) + FzF zq [43, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_15 = true := by decide +kernel
  simp only [chkB43_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 16, r2, r3, r4, r5]) - hH (keyL [43, 16, r2, r3, r4, r5]) +
      hV (keyT [43, 16, r2, r3, r4, r5]) - hV (keyB [43, 16, r2, r3, r4, r5]) + FzF zq [43, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_16 :
    ∀ r2, r2 < 64 → allowed (code3 43 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 16, r2, r3, r4, r5]) - hH (keyL [43, 16, r2, r3, r4, r5]) +
      hV (keyT [43, 16, r2, r3, r4, r5]) - hV (keyB [43, 16, r2, r3, r4, r5]) + FzF zq [43, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_16 = true := by decide +kernel
  simp only [chkB43_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 17, r2, r3, r4, r5]) - hH (keyL [43, 17, r2, r3, r4, r5]) +
      hV (keyT [43, 17, r2, r3, r4, r5]) - hV (keyB [43, 17, r2, r3, r4, r5]) + FzF zq [43, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_17 :
    ∀ r2, r2 < 64 → allowed (code3 43 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 17, r2, r3, r4, r5]) - hH (keyL [43, 17, r2, r3, r4, r5]) +
      hV (keyT [43, 17, r2, r3, r4, r5]) - hV (keyB [43, 17, r2, r3, r4, r5]) + FzF zq [43, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_17 = true := by decide +kernel
  simp only [chkB43_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 18, r2, r3, r4, r5]) - hH (keyL [43, 18, r2, r3, r4, r5]) +
      hV (keyT [43, 18, r2, r3, r4, r5]) - hV (keyB [43, 18, r2, r3, r4, r5]) + FzF zq [43, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_18 :
    ∀ r2, r2 < 64 → allowed (code3 43 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 18, r2, r3, r4, r5]) - hH (keyL [43, 18, r2, r3, r4, r5]) +
      hV (keyT [43, 18, r2, r3, r4, r5]) - hV (keyB [43, 18, r2, r3, r4, r5]) + FzF zq [43, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_18 = true := by decide +kernel
  simp only [chkB43_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 19, r2, r3, r4, r5]) - hH (keyL [43, 19, r2, r3, r4, r5]) +
      hV (keyT [43, 19, r2, r3, r4, r5]) - hV (keyB [43, 19, r2, r3, r4, r5]) + FzF zq [43, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_19 :
    ∀ r2, r2 < 64 → allowed (code3 43 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 19, r2, r3, r4, r5]) - hH (keyL [43, 19, r2, r3, r4, r5]) +
      hV (keyT [43, 19, r2, r3, r4, r5]) - hV (keyB [43, 19, r2, r3, r4, r5]) + FzF zq [43, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_19 = true := by decide +kernel
  simp only [chkB43_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 20, r2, r3, r4, r5]) - hH (keyL [43, 20, r2, r3, r4, r5]) +
      hV (keyT [43, 20, r2, r3, r4, r5]) - hV (keyB [43, 20, r2, r3, r4, r5]) + FzF zq [43, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_20 :
    ∀ r2, r2 < 64 → allowed (code3 43 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 20, r2, r3, r4, r5]) - hH (keyL [43, 20, r2, r3, r4, r5]) +
      hV (keyT [43, 20, r2, r3, r4, r5]) - hV (keyB [43, 20, r2, r3, r4, r5]) + FzF zq [43, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_20 = true := by decide +kernel
  simp only [chkB43_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 21, r2, r3, r4, r5]) - hH (keyL [43, 21, r2, r3, r4, r5]) +
      hV (keyT [43, 21, r2, r3, r4, r5]) - hV (keyB [43, 21, r2, r3, r4, r5]) + FzF zq [43, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_21 :
    ∀ r2, r2 < 64 → allowed (code3 43 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 21, r2, r3, r4, r5]) - hH (keyL [43, 21, r2, r3, r4, r5]) +
      hV (keyT [43, 21, r2, r3, r4, r5]) - hV (keyB [43, 21, r2, r3, r4, r5]) + FzF zq [43, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_21 = true := by decide +kernel
  simp only [chkB43_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 22, r2, r3, r4, r5]) - hH (keyL [43, 22, r2, r3, r4, r5]) +
      hV (keyT [43, 22, r2, r3, r4, r5]) - hV (keyB [43, 22, r2, r3, r4, r5]) + FzF zq [43, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_22 :
    ∀ r2, r2 < 64 → allowed (code3 43 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 22, r2, r3, r4, r5]) - hH (keyL [43, 22, r2, r3, r4, r5]) +
      hV (keyT [43, 22, r2, r3, r4, r5]) - hV (keyB [43, 22, r2, r3, r4, r5]) + FzF zq [43, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_22 = true := by decide +kernel
  simp only [chkB43_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 23, r2, r3, r4, r5]) - hH (keyL [43, 23, r2, r3, r4, r5]) +
      hV (keyT [43, 23, r2, r3, r4, r5]) - hV (keyB [43, 23, r2, r3, r4, r5]) + FzF zq [43, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_23 :
    ∀ r2, r2 < 64 → allowed (code3 43 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 23, r2, r3, r4, r5]) - hH (keyL [43, 23, r2, r3, r4, r5]) +
      hV (keyT [43, 23, r2, r3, r4, r5]) - hV (keyB [43, 23, r2, r3, r4, r5]) + FzF zq [43, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_23 = true := by decide +kernel
  simp only [chkB43_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 24, r2, r3, r4, r5]) - hH (keyL [43, 24, r2, r3, r4, r5]) +
      hV (keyT [43, 24, r2, r3, r4, r5]) - hV (keyB [43, 24, r2, r3, r4, r5]) + FzF zq [43, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_24 :
    ∀ r2, r2 < 64 → allowed (code3 43 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 24, r2, r3, r4, r5]) - hH (keyL [43, 24, r2, r3, r4, r5]) +
      hV (keyT [43, 24, r2, r3, r4, r5]) - hV (keyB [43, 24, r2, r3, r4, r5]) + FzF zq [43, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_24 = true := by decide +kernel
  simp only [chkB43_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 25, r2, r3, r4, r5]) - hH (keyL [43, 25, r2, r3, r4, r5]) +
      hV (keyT [43, 25, r2, r3, r4, r5]) - hV (keyB [43, 25, r2, r3, r4, r5]) + FzF zq [43, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_25 :
    ∀ r2, r2 < 64 → allowed (code3 43 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 25, r2, r3, r4, r5]) - hH (keyL [43, 25, r2, r3, r4, r5]) +
      hV (keyT [43, 25, r2, r3, r4, r5]) - hV (keyB [43, 25, r2, r3, r4, r5]) + FzF zq [43, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_25 = true := by decide +kernel
  simp only [chkB43_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 26, r2, r3, r4, r5]) - hH (keyL [43, 26, r2, r3, r4, r5]) +
      hV (keyT [43, 26, r2, r3, r4, r5]) - hV (keyB [43, 26, r2, r3, r4, r5]) + FzF zq [43, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_26 :
    ∀ r2, r2 < 64 → allowed (code3 43 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 26, r2, r3, r4, r5]) - hH (keyL [43, 26, r2, r3, r4, r5]) +
      hV (keyT [43, 26, r2, r3, r4, r5]) - hV (keyB [43, 26, r2, r3, r4, r5]) + FzF zq [43, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_26 = true := by decide +kernel
  simp only [chkB43_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 27, r2, r3, r4, r5]) - hH (keyL [43, 27, r2, r3, r4, r5]) +
      hV (keyT [43, 27, r2, r3, r4, r5]) - hV (keyB [43, 27, r2, r3, r4, r5]) + FzF zq [43, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_27 :
    ∀ r2, r2 < 64 → allowed (code3 43 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 27, r2, r3, r4, r5]) - hH (keyL [43, 27, r2, r3, r4, r5]) +
      hV (keyT [43, 27, r2, r3, r4, r5]) - hV (keyB [43, 27, r2, r3, r4, r5]) + FzF zq [43, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_27 = true := by decide +kernel
  simp only [chkB43_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 28, r2, r3, r4, r5]) - hH (keyL [43, 28, r2, r3, r4, r5]) +
      hV (keyT [43, 28, r2, r3, r4, r5]) - hV (keyB [43, 28, r2, r3, r4, r5]) + FzF zq [43, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_28 :
    ∀ r2, r2 < 64 → allowed (code3 43 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 28, r2, r3, r4, r5]) - hH (keyL [43, 28, r2, r3, r4, r5]) +
      hV (keyT [43, 28, r2, r3, r4, r5]) - hV (keyB [43, 28, r2, r3, r4, r5]) + FzF zq [43, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_28 = true := by decide +kernel
  simp only [chkB43_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 29, r2, r3, r4, r5]) - hH (keyL [43, 29, r2, r3, r4, r5]) +
      hV (keyT [43, 29, r2, r3, r4, r5]) - hV (keyB [43, 29, r2, r3, r4, r5]) + FzF zq [43, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_29 :
    ∀ r2, r2 < 64 → allowed (code3 43 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 29, r2, r3, r4, r5]) - hH (keyL [43, 29, r2, r3, r4, r5]) +
      hV (keyT [43, 29, r2, r3, r4, r5]) - hV (keyB [43, 29, r2, r3, r4, r5]) + FzF zq [43, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_29 = true := by decide +kernel
  simp only [chkB43_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 30, r2, r3, r4, r5]) - hH (keyL [43, 30, r2, r3, r4, r5]) +
      hV (keyT [43, 30, r2, r3, r4, r5]) - hV (keyB [43, 30, r2, r3, r4, r5]) + FzF zq [43, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_30 :
    ∀ r2, r2 < 64 → allowed (code3 43 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 30, r2, r3, r4, r5]) - hH (keyL [43, 30, r2, r3, r4, r5]) +
      hV (keyT [43, 30, r2, r3, r4, r5]) - hV (keyB [43, 30, r2, r3, r4, r5]) + FzF zq [43, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_30 = true := by decide +kernel
  simp only [chkB43_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 31, r2, r3, r4, r5]) - hH (keyL [43, 31, r2, r3, r4, r5]) +
      hV (keyT [43, 31, r2, r3, r4, r5]) - hV (keyB [43, 31, r2, r3, r4, r5]) + FzF zq [43, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_31 :
    ∀ r2, r2 < 64 → allowed (code3 43 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 31, r2, r3, r4, r5]) - hH (keyL [43, 31, r2, r3, r4, r5]) +
      hV (keyT [43, 31, r2, r3, r4, r5]) - hV (keyB [43, 31, r2, r3, r4, r5]) + FzF zq [43, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_31 = true := by decide +kernel
  simp only [chkB43_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 32, r2, r3, r4, r5]) - hH (keyL [43, 32, r2, r3, r4, r5]) +
      hV (keyT [43, 32, r2, r3, r4, r5]) - hV (keyB [43, 32, r2, r3, r4, r5]) + FzF zq [43, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_32 :
    ∀ r2, r2 < 64 → allowed (code3 43 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 32, r2, r3, r4, r5]) - hH (keyL [43, 32, r2, r3, r4, r5]) +
      hV (keyT [43, 32, r2, r3, r4, r5]) - hV (keyB [43, 32, r2, r3, r4, r5]) + FzF zq [43, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_32 = true := by decide +kernel
  simp only [chkB43_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 33, r2, r3, r4, r5]) - hH (keyL [43, 33, r2, r3, r4, r5]) +
      hV (keyT [43, 33, r2, r3, r4, r5]) - hV (keyB [43, 33, r2, r3, r4, r5]) + FzF zq [43, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_33 :
    ∀ r2, r2 < 64 → allowed (code3 43 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 33, r2, r3, r4, r5]) - hH (keyL [43, 33, r2, r3, r4, r5]) +
      hV (keyT [43, 33, r2, r3, r4, r5]) - hV (keyB [43, 33, r2, r3, r4, r5]) + FzF zq [43, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_33 = true := by decide +kernel
  simp only [chkB43_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 34, r2, r3, r4, r5]) - hH (keyL [43, 34, r2, r3, r4, r5]) +
      hV (keyT [43, 34, r2, r3, r4, r5]) - hV (keyB [43, 34, r2, r3, r4, r5]) + FzF zq [43, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_34 :
    ∀ r2, r2 < 64 → allowed (code3 43 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 34, r2, r3, r4, r5]) - hH (keyL [43, 34, r2, r3, r4, r5]) +
      hV (keyT [43, 34, r2, r3, r4, r5]) - hV (keyB [43, 34, r2, r3, r4, r5]) + FzF zq [43, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_34 = true := by decide +kernel
  simp only [chkB43_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 35, r2, r3, r4, r5]) - hH (keyL [43, 35, r2, r3, r4, r5]) +
      hV (keyT [43, 35, r2, r3, r4, r5]) - hV (keyB [43, 35, r2, r3, r4, r5]) + FzF zq [43, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_35 :
    ∀ r2, r2 < 64 → allowed (code3 43 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 35, r2, r3, r4, r5]) - hH (keyL [43, 35, r2, r3, r4, r5]) +
      hV (keyT [43, 35, r2, r3, r4, r5]) - hV (keyB [43, 35, r2, r3, r4, r5]) + FzF zq [43, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_35 = true := by decide +kernel
  simp only [chkB43_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 36, r2, r3, r4, r5]) - hH (keyL [43, 36, r2, r3, r4, r5]) +
      hV (keyT [43, 36, r2, r3, r4, r5]) - hV (keyB [43, 36, r2, r3, r4, r5]) + FzF zq [43, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_36 :
    ∀ r2, r2 < 64 → allowed (code3 43 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 36, r2, r3, r4, r5]) - hH (keyL [43, 36, r2, r3, r4, r5]) +
      hV (keyT [43, 36, r2, r3, r4, r5]) - hV (keyB [43, 36, r2, r3, r4, r5]) + FzF zq [43, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_36 = true := by decide +kernel
  simp only [chkB43_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 37, r2, r3, r4, r5]) - hH (keyL [43, 37, r2, r3, r4, r5]) +
      hV (keyT [43, 37, r2, r3, r4, r5]) - hV (keyB [43, 37, r2, r3, r4, r5]) + FzF zq [43, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_37 :
    ∀ r2, r2 < 64 → allowed (code3 43 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 37, r2, r3, r4, r5]) - hH (keyL [43, 37, r2, r3, r4, r5]) +
      hV (keyT [43, 37, r2, r3, r4, r5]) - hV (keyB [43, 37, r2, r3, r4, r5]) + FzF zq [43, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_37 = true := by decide +kernel
  simp only [chkB43_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 38, r2, r3, r4, r5]) - hH (keyL [43, 38, r2, r3, r4, r5]) +
      hV (keyT [43, 38, r2, r3, r4, r5]) - hV (keyB [43, 38, r2, r3, r4, r5]) + FzF zq [43, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_38 :
    ∀ r2, r2 < 64 → allowed (code3 43 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 38, r2, r3, r4, r5]) - hH (keyL [43, 38, r2, r3, r4, r5]) +
      hV (keyT [43, 38, r2, r3, r4, r5]) - hV (keyB [43, 38, r2, r3, r4, r5]) + FzF zq [43, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_38 = true := by decide +kernel
  simp only [chkB43_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 39, r2, r3, r4, r5]) - hH (keyL [43, 39, r2, r3, r4, r5]) +
      hV (keyT [43, 39, r2, r3, r4, r5]) - hV (keyB [43, 39, r2, r3, r4, r5]) + FzF zq [43, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_39 :
    ∀ r2, r2 < 64 → allowed (code3 43 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 39, r2, r3, r4, r5]) - hH (keyL [43, 39, r2, r3, r4, r5]) +
      hV (keyT [43, 39, r2, r3, r4, r5]) - hV (keyB [43, 39, r2, r3, r4, r5]) + FzF zq [43, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_39 = true := by decide +kernel
  simp only [chkB43_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 40, r2, r3, r4, r5]) - hH (keyL [43, 40, r2, r3, r4, r5]) +
      hV (keyT [43, 40, r2, r3, r4, r5]) - hV (keyB [43, 40, r2, r3, r4, r5]) + FzF zq [43, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_40 :
    ∀ r2, r2 < 64 → allowed (code3 43 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 40, r2, r3, r4, r5]) - hH (keyL [43, 40, r2, r3, r4, r5]) +
      hV (keyT [43, 40, r2, r3, r4, r5]) - hV (keyB [43, 40, r2, r3, r4, r5]) + FzF zq [43, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_40 = true := by decide +kernel
  simp only [chkB43_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 41, r2, r3, r4, r5]) - hH (keyL [43, 41, r2, r3, r4, r5]) +
      hV (keyT [43, 41, r2, r3, r4, r5]) - hV (keyB [43, 41, r2, r3, r4, r5]) + FzF zq [43, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_41 :
    ∀ r2, r2 < 64 → allowed (code3 43 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 41, r2, r3, r4, r5]) - hH (keyL [43, 41, r2, r3, r4, r5]) +
      hV (keyT [43, 41, r2, r3, r4, r5]) - hV (keyB [43, 41, r2, r3, r4, r5]) + FzF zq [43, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_41 = true := by decide +kernel
  simp only [chkB43_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 42, r2, r3, r4, r5]) - hH (keyL [43, 42, r2, r3, r4, r5]) +
      hV (keyT [43, 42, r2, r3, r4, r5]) - hV (keyB [43, 42, r2, r3, r4, r5]) + FzF zq [43, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_42 :
    ∀ r2, r2 < 64 → allowed (code3 43 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 42, r2, r3, r4, r5]) - hH (keyL [43, 42, r2, r3, r4, r5]) +
      hV (keyT [43, 42, r2, r3, r4, r5]) - hV (keyB [43, 42, r2, r3, r4, r5]) + FzF zq [43, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_42 = true := by decide +kernel
  simp only [chkB43_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 43, r2, r3, r4, r5]) - hH (keyL [43, 43, r2, r3, r4, r5]) +
      hV (keyT [43, 43, r2, r3, r4, r5]) - hV (keyB [43, 43, r2, r3, r4, r5]) + FzF zq [43, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_43 :
    ∀ r2, r2 < 64 → allowed (code3 43 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 43, r2, r3, r4, r5]) - hH (keyL [43, 43, r2, r3, r4, r5]) +
      hV (keyT [43, 43, r2, r3, r4, r5]) - hV (keyB [43, 43, r2, r3, r4, r5]) + FzF zq [43, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_43 = true := by decide +kernel
  simp only [chkB43_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 44, r2, r3, r4, r5]) - hH (keyL [43, 44, r2, r3, r4, r5]) +
      hV (keyT [43, 44, r2, r3, r4, r5]) - hV (keyB [43, 44, r2, r3, r4, r5]) + FzF zq [43, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_44 :
    ∀ r2, r2 < 64 → allowed (code3 43 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 44, r2, r3, r4, r5]) - hH (keyL [43, 44, r2, r3, r4, r5]) +
      hV (keyT [43, 44, r2, r3, r4, r5]) - hV (keyB [43, 44, r2, r3, r4, r5]) + FzF zq [43, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_44 = true := by decide +kernel
  simp only [chkB43_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 45, r2, r3, r4, r5]) - hH (keyL [43, 45, r2, r3, r4, r5]) +
      hV (keyT [43, 45, r2, r3, r4, r5]) - hV (keyB [43, 45, r2, r3, r4, r5]) + FzF zq [43, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_45 :
    ∀ r2, r2 < 64 → allowed (code3 43 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 45, r2, r3, r4, r5]) - hH (keyL [43, 45, r2, r3, r4, r5]) +
      hV (keyT [43, 45, r2, r3, r4, r5]) - hV (keyB [43, 45, r2, r3, r4, r5]) + FzF zq [43, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_45 = true := by decide +kernel
  simp only [chkB43_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 46, r2, r3, r4, r5]) - hH (keyL [43, 46, r2, r3, r4, r5]) +
      hV (keyT [43, 46, r2, r3, r4, r5]) - hV (keyB [43, 46, r2, r3, r4, r5]) + FzF zq [43, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_46 :
    ∀ r2, r2 < 64 → allowed (code3 43 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 46, r2, r3, r4, r5]) - hH (keyL [43, 46, r2, r3, r4, r5]) +
      hV (keyT [43, 46, r2, r3, r4, r5]) - hV (keyB [43, 46, r2, r3, r4, r5]) + FzF zq [43, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_46 = true := by decide +kernel
  simp only [chkB43_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 47, r2, r3, r4, r5]) - hH (keyL [43, 47, r2, r3, r4, r5]) +
      hV (keyT [43, 47, r2, r3, r4, r5]) - hV (keyB [43, 47, r2, r3, r4, r5]) + FzF zq [43, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_47 :
    ∀ r2, r2 < 64 → allowed (code3 43 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 47, r2, r3, r4, r5]) - hH (keyL [43, 47, r2, r3, r4, r5]) +
      hV (keyT [43, 47, r2, r3, r4, r5]) - hV (keyB [43, 47, r2, r3, r4, r5]) + FzF zq [43, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_47 = true := by decide +kernel
  simp only [chkB43_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 48, r2, r3, r4, r5]) - hH (keyL [43, 48, r2, r3, r4, r5]) +
      hV (keyT [43, 48, r2, r3, r4, r5]) - hV (keyB [43, 48, r2, r3, r4, r5]) + FzF zq [43, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_48 :
    ∀ r2, r2 < 64 → allowed (code3 43 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 48, r2, r3, r4, r5]) - hH (keyL [43, 48, r2, r3, r4, r5]) +
      hV (keyT [43, 48, r2, r3, r4, r5]) - hV (keyB [43, 48, r2, r3, r4, r5]) + FzF zq [43, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_48 = true := by decide +kernel
  simp only [chkB43_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 49, r2, r3, r4, r5]) - hH (keyL [43, 49, r2, r3, r4, r5]) +
      hV (keyT [43, 49, r2, r3, r4, r5]) - hV (keyB [43, 49, r2, r3, r4, r5]) + FzF zq [43, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_49 :
    ∀ r2, r2 < 64 → allowed (code3 43 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 49, r2, r3, r4, r5]) - hH (keyL [43, 49, r2, r3, r4, r5]) +
      hV (keyT [43, 49, r2, r3, r4, r5]) - hV (keyB [43, 49, r2, r3, r4, r5]) + FzF zq [43, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_49 = true := by decide +kernel
  simp only [chkB43_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 50, r2, r3, r4, r5]) - hH (keyL [43, 50, r2, r3, r4, r5]) +
      hV (keyT [43, 50, r2, r3, r4, r5]) - hV (keyB [43, 50, r2, r3, r4, r5]) + FzF zq [43, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_50 :
    ∀ r2, r2 < 64 → allowed (code3 43 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 50, r2, r3, r4, r5]) - hH (keyL [43, 50, r2, r3, r4, r5]) +
      hV (keyT [43, 50, r2, r3, r4, r5]) - hV (keyB [43, 50, r2, r3, r4, r5]) + FzF zq [43, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_50 = true := by decide +kernel
  simp only [chkB43_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 51, r2, r3, r4, r5]) - hH (keyL [43, 51, r2, r3, r4, r5]) +
      hV (keyT [43, 51, r2, r3, r4, r5]) - hV (keyB [43, 51, r2, r3, r4, r5]) + FzF zq [43, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_51 :
    ∀ r2, r2 < 64 → allowed (code3 43 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 51, r2, r3, r4, r5]) - hH (keyL [43, 51, r2, r3, r4, r5]) +
      hV (keyT [43, 51, r2, r3, r4, r5]) - hV (keyB [43, 51, r2, r3, r4, r5]) + FzF zq [43, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_51 = true := by decide +kernel
  simp only [chkB43_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 52, r2, r3, r4, r5]) - hH (keyL [43, 52, r2, r3, r4, r5]) +
      hV (keyT [43, 52, r2, r3, r4, r5]) - hV (keyB [43, 52, r2, r3, r4, r5]) + FzF zq [43, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_52 :
    ∀ r2, r2 < 64 → allowed (code3 43 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 52, r2, r3, r4, r5]) - hH (keyL [43, 52, r2, r3, r4, r5]) +
      hV (keyT [43, 52, r2, r3, r4, r5]) - hV (keyB [43, 52, r2, r3, r4, r5]) + FzF zq [43, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_52 = true := by decide +kernel
  simp only [chkB43_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 53, r2, r3, r4, r5]) - hH (keyL [43, 53, r2, r3, r4, r5]) +
      hV (keyT [43, 53, r2, r3, r4, r5]) - hV (keyB [43, 53, r2, r3, r4, r5]) + FzF zq [43, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_53 :
    ∀ r2, r2 < 64 → allowed (code3 43 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 53, r2, r3, r4, r5]) - hH (keyL [43, 53, r2, r3, r4, r5]) +
      hV (keyT [43, 53, r2, r3, r4, r5]) - hV (keyB [43, 53, r2, r3, r4, r5]) + FzF zq [43, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_53 = true := by decide +kernel
  simp only [chkB43_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 54, r2, r3, r4, r5]) - hH (keyL [43, 54, r2, r3, r4, r5]) +
      hV (keyT [43, 54, r2, r3, r4, r5]) - hV (keyB [43, 54, r2, r3, r4, r5]) + FzF zq [43, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_54 :
    ∀ r2, r2 < 64 → allowed (code3 43 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 54, r2, r3, r4, r5]) - hH (keyL [43, 54, r2, r3, r4, r5]) +
      hV (keyT [43, 54, r2, r3, r4, r5]) - hV (keyB [43, 54, r2, r3, r4, r5]) + FzF zq [43, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_54 = true := by decide +kernel
  simp only [chkB43_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 55, r2, r3, r4, r5]) - hH (keyL [43, 55, r2, r3, r4, r5]) +
      hV (keyT [43, 55, r2, r3, r4, r5]) - hV (keyB [43, 55, r2, r3, r4, r5]) + FzF zq [43, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_55 :
    ∀ r2, r2 < 64 → allowed (code3 43 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 55, r2, r3, r4, r5]) - hH (keyL [43, 55, r2, r3, r4, r5]) +
      hV (keyT [43, 55, r2, r3, r4, r5]) - hV (keyB [43, 55, r2, r3, r4, r5]) + FzF zq [43, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_55 = true := by decide +kernel
  simp only [chkB43_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 56, r2, r3, r4, r5]) - hH (keyL [43, 56, r2, r3, r4, r5]) +
      hV (keyT [43, 56, r2, r3, r4, r5]) - hV (keyB [43, 56, r2, r3, r4, r5]) + FzF zq [43, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_56 :
    ∀ r2, r2 < 64 → allowed (code3 43 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 56, r2, r3, r4, r5]) - hH (keyL [43, 56, r2, r3, r4, r5]) +
      hV (keyT [43, 56, r2, r3, r4, r5]) - hV (keyB [43, 56, r2, r3, r4, r5]) + FzF zq [43, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_56 = true := by decide +kernel
  simp only [chkB43_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 57, r2, r3, r4, r5]) - hH (keyL [43, 57, r2, r3, r4, r5]) +
      hV (keyT [43, 57, r2, r3, r4, r5]) - hV (keyB [43, 57, r2, r3, r4, r5]) + FzF zq [43, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_57 :
    ∀ r2, r2 < 64 → allowed (code3 43 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 57, r2, r3, r4, r5]) - hH (keyL [43, 57, r2, r3, r4, r5]) +
      hV (keyT [43, 57, r2, r3, r4, r5]) - hV (keyB [43, 57, r2, r3, r4, r5]) + FzF zq [43, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_57 = true := by decide +kernel
  simp only [chkB43_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 58, r2, r3, r4, r5]) - hH (keyL [43, 58, r2, r3, r4, r5]) +
      hV (keyT [43, 58, r2, r3, r4, r5]) - hV (keyB [43, 58, r2, r3, r4, r5]) + FzF zq [43, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_58 :
    ∀ r2, r2 < 64 → allowed (code3 43 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 58, r2, r3, r4, r5]) - hH (keyL [43, 58, r2, r3, r4, r5]) +
      hV (keyT [43, 58, r2, r3, r4, r5]) - hV (keyB [43, 58, r2, r3, r4, r5]) + FzF zq [43, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_58 = true := by decide +kernel
  simp only [chkB43_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 59, r2, r3, r4, r5]) - hH (keyL [43, 59, r2, r3, r4, r5]) +
      hV (keyT [43, 59, r2, r3, r4, r5]) - hV (keyB [43, 59, r2, r3, r4, r5]) + FzF zq [43, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_59 :
    ∀ r2, r2 < 64 → allowed (code3 43 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 59, r2, r3, r4, r5]) - hH (keyL [43, 59, r2, r3, r4, r5]) +
      hV (keyT [43, 59, r2, r3, r4, r5]) - hV (keyB [43, 59, r2, r3, r4, r5]) + FzF zq [43, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_59 = true := by decide +kernel
  simp only [chkB43_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 60, r2, r3, r4, r5]) - hH (keyL [43, 60, r2, r3, r4, r5]) +
      hV (keyT [43, 60, r2, r3, r4, r5]) - hV (keyB [43, 60, r2, r3, r4, r5]) + FzF zq [43, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_60 :
    ∀ r2, r2 < 64 → allowed (code3 43 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 60, r2, r3, r4, r5]) - hH (keyL [43, 60, r2, r3, r4, r5]) +
      hV (keyT [43, 60, r2, r3, r4, r5]) - hV (keyB [43, 60, r2, r3, r4, r5]) + FzF zq [43, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_60 = true := by decide +kernel
  simp only [chkB43_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 61, r2, r3, r4, r5]) - hH (keyL [43, 61, r2, r3, r4, r5]) +
      hV (keyT [43, 61, r2, r3, r4, r5]) - hV (keyB [43, 61, r2, r3, r4, r5]) + FzF zq [43, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_61 :
    ∀ r2, r2 < 64 → allowed (code3 43 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 61, r2, r3, r4, r5]) - hH (keyL [43, 61, r2, r3, r4, r5]) +
      hV (keyT [43, 61, r2, r3, r4, r5]) - hV (keyB [43, 61, r2, r3, r4, r5]) + FzF zq [43, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_61 = true := by decide +kernel
  simp only [chkB43_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 62, r2, r3, r4, r5]) - hH (keyL [43, 62, r2, r3, r4, r5]) +
      hV (keyT [43, 62, r2, r3, r4, r5]) - hV (keyB [43, 62, r2, r3, r4, r5]) + FzF zq [43, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_62 :
    ∀ r2, r2 < 64 → allowed (code3 43 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 62, r2, r3, r4, r5]) - hH (keyL [43, 62, r2, r3, r4, r5]) +
      hV (keyT [43, 62, r2, r3, r4, r5]) - hV (keyB [43, 62, r2, r3, r4, r5]) + FzF zq [43, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_62 = true := by decide +kernel
  simp only [chkB43_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB43_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 43 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [43, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 63, r2, r3, r4, r5]) - hH (keyL [43, 63, r2, r3, r4, r5]) +
      hV (keyT [43, 63, r2, r3, r4, r5]) - hV (keyB [43, 63, r2, r3, r4, r5]) + FzF zq [43, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk43_63 :
    ∀ r2, r2 < 64 → allowed (code3 43 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, 63, r2, r3, r4, r5]) - hH (keyL [43, 63, r2, r3, r4, r5]) +
      hV (keyT [43, 63, r2, r3, r4, r5]) - hV (keyB [43, 63, r2, r3, r4, r5]) + FzF zq [43, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB43_63 = true := by decide +kernel
  simp only [chkB43_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 43 satisfies the certificate inequality. -/
theorem chk43 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 43 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [43, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [43, r1, r2, r3, r4, r5]) - hH (keyL [43, r1, r2, r3, r4, r5]) +
      hV (keyT [43, r1, r2, r3, r4, r5]) - hV (keyB [43, r1, r2, r3, r4, r5]) + FzF zq [43, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk43_0
  · exact chk43_1
  · exact chk43_2
  · exact chk43_3
  · exact chk43_4
  · exact chk43_5
  · exact chk43_6
  · exact chk43_7
  · exact chk43_8
  · exact chk43_9
  · exact chk43_10
  · exact chk43_11
  · exact chk43_12
  · exact chk43_13
  · exact chk43_14
  · exact chk43_15
  · exact chk43_16
  · exact chk43_17
  · exact chk43_18
  · exact chk43_19
  · exact chk43_20
  · exact chk43_21
  · exact chk43_22
  · exact chk43_23
  · exact chk43_24
  · exact chk43_25
  · exact chk43_26
  · exact chk43_27
  · exact chk43_28
  · exact chk43_29
  · exact chk43_30
  · exact chk43_31
  · exact chk43_32
  · exact chk43_33
  · exact chk43_34
  · exact chk43_35
  · exact chk43_36
  · exact chk43_37
  · exact chk43_38
  · exact chk43_39
  · exact chk43_40
  · exact chk43_41
  · exact chk43_42
  · exact chk43_43
  · exact chk43_44
  · exact chk43_45
  · exact chk43_46
  · exact chk43_47
  · exact chk43_48
  · exact chk43_49
  · exact chk43_50
  · exact chk43_51
  · exact chk43_52
  · exact chk43_53
  · exact chk43_54
  · exact chk43_55
  · exact chk43_56
  · exact chk43_57
  · exact chk43_58
  · exact chk43_59
  · exact chk43_60
  · exact chk43_61
  · exact chk43_62
  · exact chk43_63

end ThinCoupled.Proto6
