import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB60_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 0, r2, r3, r4, r5]) - hH (keyL [60, 0, r2, r3, r4, r5]) +
      hV (keyT [60, 0, r2, r3, r4, r5]) - hV (keyB [60, 0, r2, r3, r4, r5]) + FzF zq [60, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_0 :
    ∀ r2, r2 < 64 → allowed (code3 60 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 0, r2, r3, r4, r5]) - hH (keyL [60, 0, r2, r3, r4, r5]) +
      hV (keyT [60, 0, r2, r3, r4, r5]) - hV (keyB [60, 0, r2, r3, r4, r5]) + FzF zq [60, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_0 = true := by decide +kernel
  simp only [chkB60_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 1, r2, r3, r4, r5]) - hH (keyL [60, 1, r2, r3, r4, r5]) +
      hV (keyT [60, 1, r2, r3, r4, r5]) - hV (keyB [60, 1, r2, r3, r4, r5]) + FzF zq [60, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_1 :
    ∀ r2, r2 < 64 → allowed (code3 60 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 1, r2, r3, r4, r5]) - hH (keyL [60, 1, r2, r3, r4, r5]) +
      hV (keyT [60, 1, r2, r3, r4, r5]) - hV (keyB [60, 1, r2, r3, r4, r5]) + FzF zq [60, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_1 = true := by decide +kernel
  simp only [chkB60_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 2, r2, r3, r4, r5]) - hH (keyL [60, 2, r2, r3, r4, r5]) +
      hV (keyT [60, 2, r2, r3, r4, r5]) - hV (keyB [60, 2, r2, r3, r4, r5]) + FzF zq [60, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_2 :
    ∀ r2, r2 < 64 → allowed (code3 60 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 2, r2, r3, r4, r5]) - hH (keyL [60, 2, r2, r3, r4, r5]) +
      hV (keyT [60, 2, r2, r3, r4, r5]) - hV (keyB [60, 2, r2, r3, r4, r5]) + FzF zq [60, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_2 = true := by decide +kernel
  simp only [chkB60_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 3, r2, r3, r4, r5]) - hH (keyL [60, 3, r2, r3, r4, r5]) +
      hV (keyT [60, 3, r2, r3, r4, r5]) - hV (keyB [60, 3, r2, r3, r4, r5]) + FzF zq [60, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_3 :
    ∀ r2, r2 < 64 → allowed (code3 60 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 3, r2, r3, r4, r5]) - hH (keyL [60, 3, r2, r3, r4, r5]) +
      hV (keyT [60, 3, r2, r3, r4, r5]) - hV (keyB [60, 3, r2, r3, r4, r5]) + FzF zq [60, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_3 = true := by decide +kernel
  simp only [chkB60_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 4, r2, r3, r4, r5]) - hH (keyL [60, 4, r2, r3, r4, r5]) +
      hV (keyT [60, 4, r2, r3, r4, r5]) - hV (keyB [60, 4, r2, r3, r4, r5]) + FzF zq [60, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_4 :
    ∀ r2, r2 < 64 → allowed (code3 60 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 4, r2, r3, r4, r5]) - hH (keyL [60, 4, r2, r3, r4, r5]) +
      hV (keyT [60, 4, r2, r3, r4, r5]) - hV (keyB [60, 4, r2, r3, r4, r5]) + FzF zq [60, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_4 = true := by decide +kernel
  simp only [chkB60_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 5, r2, r3, r4, r5]) - hH (keyL [60, 5, r2, r3, r4, r5]) +
      hV (keyT [60, 5, r2, r3, r4, r5]) - hV (keyB [60, 5, r2, r3, r4, r5]) + FzF zq [60, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_5 :
    ∀ r2, r2 < 64 → allowed (code3 60 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 5, r2, r3, r4, r5]) - hH (keyL [60, 5, r2, r3, r4, r5]) +
      hV (keyT [60, 5, r2, r3, r4, r5]) - hV (keyB [60, 5, r2, r3, r4, r5]) + FzF zq [60, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_5 = true := by decide +kernel
  simp only [chkB60_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 6, r2, r3, r4, r5]) - hH (keyL [60, 6, r2, r3, r4, r5]) +
      hV (keyT [60, 6, r2, r3, r4, r5]) - hV (keyB [60, 6, r2, r3, r4, r5]) + FzF zq [60, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_6 :
    ∀ r2, r2 < 64 → allowed (code3 60 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 6, r2, r3, r4, r5]) - hH (keyL [60, 6, r2, r3, r4, r5]) +
      hV (keyT [60, 6, r2, r3, r4, r5]) - hV (keyB [60, 6, r2, r3, r4, r5]) + FzF zq [60, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_6 = true := by decide +kernel
  simp only [chkB60_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 7, r2, r3, r4, r5]) - hH (keyL [60, 7, r2, r3, r4, r5]) +
      hV (keyT [60, 7, r2, r3, r4, r5]) - hV (keyB [60, 7, r2, r3, r4, r5]) + FzF zq [60, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_7 :
    ∀ r2, r2 < 64 → allowed (code3 60 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 7, r2, r3, r4, r5]) - hH (keyL [60, 7, r2, r3, r4, r5]) +
      hV (keyT [60, 7, r2, r3, r4, r5]) - hV (keyB [60, 7, r2, r3, r4, r5]) + FzF zq [60, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_7 = true := by decide +kernel
  simp only [chkB60_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 8, r2, r3, r4, r5]) - hH (keyL [60, 8, r2, r3, r4, r5]) +
      hV (keyT [60, 8, r2, r3, r4, r5]) - hV (keyB [60, 8, r2, r3, r4, r5]) + FzF zq [60, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_8 :
    ∀ r2, r2 < 64 → allowed (code3 60 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 8, r2, r3, r4, r5]) - hH (keyL [60, 8, r2, r3, r4, r5]) +
      hV (keyT [60, 8, r2, r3, r4, r5]) - hV (keyB [60, 8, r2, r3, r4, r5]) + FzF zq [60, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_8 = true := by decide +kernel
  simp only [chkB60_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 9, r2, r3, r4, r5]) - hH (keyL [60, 9, r2, r3, r4, r5]) +
      hV (keyT [60, 9, r2, r3, r4, r5]) - hV (keyB [60, 9, r2, r3, r4, r5]) + FzF zq [60, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_9 :
    ∀ r2, r2 < 64 → allowed (code3 60 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 9, r2, r3, r4, r5]) - hH (keyL [60, 9, r2, r3, r4, r5]) +
      hV (keyT [60, 9, r2, r3, r4, r5]) - hV (keyB [60, 9, r2, r3, r4, r5]) + FzF zq [60, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_9 = true := by decide +kernel
  simp only [chkB60_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 10, r2, r3, r4, r5]) - hH (keyL [60, 10, r2, r3, r4, r5]) +
      hV (keyT [60, 10, r2, r3, r4, r5]) - hV (keyB [60, 10, r2, r3, r4, r5]) + FzF zq [60, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_10 :
    ∀ r2, r2 < 64 → allowed (code3 60 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 10, r2, r3, r4, r5]) - hH (keyL [60, 10, r2, r3, r4, r5]) +
      hV (keyT [60, 10, r2, r3, r4, r5]) - hV (keyB [60, 10, r2, r3, r4, r5]) + FzF zq [60, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_10 = true := by decide +kernel
  simp only [chkB60_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 11, r2, r3, r4, r5]) - hH (keyL [60, 11, r2, r3, r4, r5]) +
      hV (keyT [60, 11, r2, r3, r4, r5]) - hV (keyB [60, 11, r2, r3, r4, r5]) + FzF zq [60, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_11 :
    ∀ r2, r2 < 64 → allowed (code3 60 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 11, r2, r3, r4, r5]) - hH (keyL [60, 11, r2, r3, r4, r5]) +
      hV (keyT [60, 11, r2, r3, r4, r5]) - hV (keyB [60, 11, r2, r3, r4, r5]) + FzF zq [60, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_11 = true := by decide +kernel
  simp only [chkB60_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 12, r2, r3, r4, r5]) - hH (keyL [60, 12, r2, r3, r4, r5]) +
      hV (keyT [60, 12, r2, r3, r4, r5]) - hV (keyB [60, 12, r2, r3, r4, r5]) + FzF zq [60, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_12 :
    ∀ r2, r2 < 64 → allowed (code3 60 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 12, r2, r3, r4, r5]) - hH (keyL [60, 12, r2, r3, r4, r5]) +
      hV (keyT [60, 12, r2, r3, r4, r5]) - hV (keyB [60, 12, r2, r3, r4, r5]) + FzF zq [60, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_12 = true := by decide +kernel
  simp only [chkB60_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 13, r2, r3, r4, r5]) - hH (keyL [60, 13, r2, r3, r4, r5]) +
      hV (keyT [60, 13, r2, r3, r4, r5]) - hV (keyB [60, 13, r2, r3, r4, r5]) + FzF zq [60, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_13 :
    ∀ r2, r2 < 64 → allowed (code3 60 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 13, r2, r3, r4, r5]) - hH (keyL [60, 13, r2, r3, r4, r5]) +
      hV (keyT [60, 13, r2, r3, r4, r5]) - hV (keyB [60, 13, r2, r3, r4, r5]) + FzF zq [60, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_13 = true := by decide +kernel
  simp only [chkB60_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 14, r2, r3, r4, r5]) - hH (keyL [60, 14, r2, r3, r4, r5]) +
      hV (keyT [60, 14, r2, r3, r4, r5]) - hV (keyB [60, 14, r2, r3, r4, r5]) + FzF zq [60, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_14 :
    ∀ r2, r2 < 64 → allowed (code3 60 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 14, r2, r3, r4, r5]) - hH (keyL [60, 14, r2, r3, r4, r5]) +
      hV (keyT [60, 14, r2, r3, r4, r5]) - hV (keyB [60, 14, r2, r3, r4, r5]) + FzF zq [60, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_14 = true := by decide +kernel
  simp only [chkB60_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 15, r2, r3, r4, r5]) - hH (keyL [60, 15, r2, r3, r4, r5]) +
      hV (keyT [60, 15, r2, r3, r4, r5]) - hV (keyB [60, 15, r2, r3, r4, r5]) + FzF zq [60, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_15 :
    ∀ r2, r2 < 64 → allowed (code3 60 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 15, r2, r3, r4, r5]) - hH (keyL [60, 15, r2, r3, r4, r5]) +
      hV (keyT [60, 15, r2, r3, r4, r5]) - hV (keyB [60, 15, r2, r3, r4, r5]) + FzF zq [60, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_15 = true := by decide +kernel
  simp only [chkB60_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 16, r2, r3, r4, r5]) - hH (keyL [60, 16, r2, r3, r4, r5]) +
      hV (keyT [60, 16, r2, r3, r4, r5]) - hV (keyB [60, 16, r2, r3, r4, r5]) + FzF zq [60, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_16 :
    ∀ r2, r2 < 64 → allowed (code3 60 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 16, r2, r3, r4, r5]) - hH (keyL [60, 16, r2, r3, r4, r5]) +
      hV (keyT [60, 16, r2, r3, r4, r5]) - hV (keyB [60, 16, r2, r3, r4, r5]) + FzF zq [60, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_16 = true := by decide +kernel
  simp only [chkB60_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 17, r2, r3, r4, r5]) - hH (keyL [60, 17, r2, r3, r4, r5]) +
      hV (keyT [60, 17, r2, r3, r4, r5]) - hV (keyB [60, 17, r2, r3, r4, r5]) + FzF zq [60, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_17 :
    ∀ r2, r2 < 64 → allowed (code3 60 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 17, r2, r3, r4, r5]) - hH (keyL [60, 17, r2, r3, r4, r5]) +
      hV (keyT [60, 17, r2, r3, r4, r5]) - hV (keyB [60, 17, r2, r3, r4, r5]) + FzF zq [60, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_17 = true := by decide +kernel
  simp only [chkB60_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 18, r2, r3, r4, r5]) - hH (keyL [60, 18, r2, r3, r4, r5]) +
      hV (keyT [60, 18, r2, r3, r4, r5]) - hV (keyB [60, 18, r2, r3, r4, r5]) + FzF zq [60, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_18 :
    ∀ r2, r2 < 64 → allowed (code3 60 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 18, r2, r3, r4, r5]) - hH (keyL [60, 18, r2, r3, r4, r5]) +
      hV (keyT [60, 18, r2, r3, r4, r5]) - hV (keyB [60, 18, r2, r3, r4, r5]) + FzF zq [60, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_18 = true := by decide +kernel
  simp only [chkB60_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 19, r2, r3, r4, r5]) - hH (keyL [60, 19, r2, r3, r4, r5]) +
      hV (keyT [60, 19, r2, r3, r4, r5]) - hV (keyB [60, 19, r2, r3, r4, r5]) + FzF zq [60, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_19 :
    ∀ r2, r2 < 64 → allowed (code3 60 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 19, r2, r3, r4, r5]) - hH (keyL [60, 19, r2, r3, r4, r5]) +
      hV (keyT [60, 19, r2, r3, r4, r5]) - hV (keyB [60, 19, r2, r3, r4, r5]) + FzF zq [60, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_19 = true := by decide +kernel
  simp only [chkB60_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 20, r2, r3, r4, r5]) - hH (keyL [60, 20, r2, r3, r4, r5]) +
      hV (keyT [60, 20, r2, r3, r4, r5]) - hV (keyB [60, 20, r2, r3, r4, r5]) + FzF zq [60, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_20 :
    ∀ r2, r2 < 64 → allowed (code3 60 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 20, r2, r3, r4, r5]) - hH (keyL [60, 20, r2, r3, r4, r5]) +
      hV (keyT [60, 20, r2, r3, r4, r5]) - hV (keyB [60, 20, r2, r3, r4, r5]) + FzF zq [60, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_20 = true := by decide +kernel
  simp only [chkB60_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 21, r2, r3, r4, r5]) - hH (keyL [60, 21, r2, r3, r4, r5]) +
      hV (keyT [60, 21, r2, r3, r4, r5]) - hV (keyB [60, 21, r2, r3, r4, r5]) + FzF zq [60, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_21 :
    ∀ r2, r2 < 64 → allowed (code3 60 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 21, r2, r3, r4, r5]) - hH (keyL [60, 21, r2, r3, r4, r5]) +
      hV (keyT [60, 21, r2, r3, r4, r5]) - hV (keyB [60, 21, r2, r3, r4, r5]) + FzF zq [60, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_21 = true := by decide +kernel
  simp only [chkB60_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 22, r2, r3, r4, r5]) - hH (keyL [60, 22, r2, r3, r4, r5]) +
      hV (keyT [60, 22, r2, r3, r4, r5]) - hV (keyB [60, 22, r2, r3, r4, r5]) + FzF zq [60, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_22 :
    ∀ r2, r2 < 64 → allowed (code3 60 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 22, r2, r3, r4, r5]) - hH (keyL [60, 22, r2, r3, r4, r5]) +
      hV (keyT [60, 22, r2, r3, r4, r5]) - hV (keyB [60, 22, r2, r3, r4, r5]) + FzF zq [60, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_22 = true := by decide +kernel
  simp only [chkB60_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 23, r2, r3, r4, r5]) - hH (keyL [60, 23, r2, r3, r4, r5]) +
      hV (keyT [60, 23, r2, r3, r4, r5]) - hV (keyB [60, 23, r2, r3, r4, r5]) + FzF zq [60, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_23 :
    ∀ r2, r2 < 64 → allowed (code3 60 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 23, r2, r3, r4, r5]) - hH (keyL [60, 23, r2, r3, r4, r5]) +
      hV (keyT [60, 23, r2, r3, r4, r5]) - hV (keyB [60, 23, r2, r3, r4, r5]) + FzF zq [60, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_23 = true := by decide +kernel
  simp only [chkB60_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 24, r2, r3, r4, r5]) - hH (keyL [60, 24, r2, r3, r4, r5]) +
      hV (keyT [60, 24, r2, r3, r4, r5]) - hV (keyB [60, 24, r2, r3, r4, r5]) + FzF zq [60, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_24 :
    ∀ r2, r2 < 64 → allowed (code3 60 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 24, r2, r3, r4, r5]) - hH (keyL [60, 24, r2, r3, r4, r5]) +
      hV (keyT [60, 24, r2, r3, r4, r5]) - hV (keyB [60, 24, r2, r3, r4, r5]) + FzF zq [60, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_24 = true := by decide +kernel
  simp only [chkB60_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 25, r2, r3, r4, r5]) - hH (keyL [60, 25, r2, r3, r4, r5]) +
      hV (keyT [60, 25, r2, r3, r4, r5]) - hV (keyB [60, 25, r2, r3, r4, r5]) + FzF zq [60, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_25 :
    ∀ r2, r2 < 64 → allowed (code3 60 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 25, r2, r3, r4, r5]) - hH (keyL [60, 25, r2, r3, r4, r5]) +
      hV (keyT [60, 25, r2, r3, r4, r5]) - hV (keyB [60, 25, r2, r3, r4, r5]) + FzF zq [60, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_25 = true := by decide +kernel
  simp only [chkB60_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 26, r2, r3, r4, r5]) - hH (keyL [60, 26, r2, r3, r4, r5]) +
      hV (keyT [60, 26, r2, r3, r4, r5]) - hV (keyB [60, 26, r2, r3, r4, r5]) + FzF zq [60, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_26 :
    ∀ r2, r2 < 64 → allowed (code3 60 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 26, r2, r3, r4, r5]) - hH (keyL [60, 26, r2, r3, r4, r5]) +
      hV (keyT [60, 26, r2, r3, r4, r5]) - hV (keyB [60, 26, r2, r3, r4, r5]) + FzF zq [60, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_26 = true := by decide +kernel
  simp only [chkB60_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 27, r2, r3, r4, r5]) - hH (keyL [60, 27, r2, r3, r4, r5]) +
      hV (keyT [60, 27, r2, r3, r4, r5]) - hV (keyB [60, 27, r2, r3, r4, r5]) + FzF zq [60, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_27 :
    ∀ r2, r2 < 64 → allowed (code3 60 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 27, r2, r3, r4, r5]) - hH (keyL [60, 27, r2, r3, r4, r5]) +
      hV (keyT [60, 27, r2, r3, r4, r5]) - hV (keyB [60, 27, r2, r3, r4, r5]) + FzF zq [60, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_27 = true := by decide +kernel
  simp only [chkB60_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 28, r2, r3, r4, r5]) - hH (keyL [60, 28, r2, r3, r4, r5]) +
      hV (keyT [60, 28, r2, r3, r4, r5]) - hV (keyB [60, 28, r2, r3, r4, r5]) + FzF zq [60, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_28 :
    ∀ r2, r2 < 64 → allowed (code3 60 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 28, r2, r3, r4, r5]) - hH (keyL [60, 28, r2, r3, r4, r5]) +
      hV (keyT [60, 28, r2, r3, r4, r5]) - hV (keyB [60, 28, r2, r3, r4, r5]) + FzF zq [60, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_28 = true := by decide +kernel
  simp only [chkB60_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 29, r2, r3, r4, r5]) - hH (keyL [60, 29, r2, r3, r4, r5]) +
      hV (keyT [60, 29, r2, r3, r4, r5]) - hV (keyB [60, 29, r2, r3, r4, r5]) + FzF zq [60, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_29 :
    ∀ r2, r2 < 64 → allowed (code3 60 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 29, r2, r3, r4, r5]) - hH (keyL [60, 29, r2, r3, r4, r5]) +
      hV (keyT [60, 29, r2, r3, r4, r5]) - hV (keyB [60, 29, r2, r3, r4, r5]) + FzF zq [60, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_29 = true := by decide +kernel
  simp only [chkB60_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 30, r2, r3, r4, r5]) - hH (keyL [60, 30, r2, r3, r4, r5]) +
      hV (keyT [60, 30, r2, r3, r4, r5]) - hV (keyB [60, 30, r2, r3, r4, r5]) + FzF zq [60, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_30 :
    ∀ r2, r2 < 64 → allowed (code3 60 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 30, r2, r3, r4, r5]) - hH (keyL [60, 30, r2, r3, r4, r5]) +
      hV (keyT [60, 30, r2, r3, r4, r5]) - hV (keyB [60, 30, r2, r3, r4, r5]) + FzF zq [60, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_30 = true := by decide +kernel
  simp only [chkB60_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 31, r2, r3, r4, r5]) - hH (keyL [60, 31, r2, r3, r4, r5]) +
      hV (keyT [60, 31, r2, r3, r4, r5]) - hV (keyB [60, 31, r2, r3, r4, r5]) + FzF zq [60, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_31 :
    ∀ r2, r2 < 64 → allowed (code3 60 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 31, r2, r3, r4, r5]) - hH (keyL [60, 31, r2, r3, r4, r5]) +
      hV (keyT [60, 31, r2, r3, r4, r5]) - hV (keyB [60, 31, r2, r3, r4, r5]) + FzF zq [60, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_31 = true := by decide +kernel
  simp only [chkB60_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 32, r2, r3, r4, r5]) - hH (keyL [60, 32, r2, r3, r4, r5]) +
      hV (keyT [60, 32, r2, r3, r4, r5]) - hV (keyB [60, 32, r2, r3, r4, r5]) + FzF zq [60, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_32 :
    ∀ r2, r2 < 64 → allowed (code3 60 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 32, r2, r3, r4, r5]) - hH (keyL [60, 32, r2, r3, r4, r5]) +
      hV (keyT [60, 32, r2, r3, r4, r5]) - hV (keyB [60, 32, r2, r3, r4, r5]) + FzF zq [60, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_32 = true := by decide +kernel
  simp only [chkB60_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 33, r2, r3, r4, r5]) - hH (keyL [60, 33, r2, r3, r4, r5]) +
      hV (keyT [60, 33, r2, r3, r4, r5]) - hV (keyB [60, 33, r2, r3, r4, r5]) + FzF zq [60, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_33 :
    ∀ r2, r2 < 64 → allowed (code3 60 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 33, r2, r3, r4, r5]) - hH (keyL [60, 33, r2, r3, r4, r5]) +
      hV (keyT [60, 33, r2, r3, r4, r5]) - hV (keyB [60, 33, r2, r3, r4, r5]) + FzF zq [60, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_33 = true := by decide +kernel
  simp only [chkB60_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 34, r2, r3, r4, r5]) - hH (keyL [60, 34, r2, r3, r4, r5]) +
      hV (keyT [60, 34, r2, r3, r4, r5]) - hV (keyB [60, 34, r2, r3, r4, r5]) + FzF zq [60, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_34 :
    ∀ r2, r2 < 64 → allowed (code3 60 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 34, r2, r3, r4, r5]) - hH (keyL [60, 34, r2, r3, r4, r5]) +
      hV (keyT [60, 34, r2, r3, r4, r5]) - hV (keyB [60, 34, r2, r3, r4, r5]) + FzF zq [60, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_34 = true := by decide +kernel
  simp only [chkB60_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 35, r2, r3, r4, r5]) - hH (keyL [60, 35, r2, r3, r4, r5]) +
      hV (keyT [60, 35, r2, r3, r4, r5]) - hV (keyB [60, 35, r2, r3, r4, r5]) + FzF zq [60, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_35 :
    ∀ r2, r2 < 64 → allowed (code3 60 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 35, r2, r3, r4, r5]) - hH (keyL [60, 35, r2, r3, r4, r5]) +
      hV (keyT [60, 35, r2, r3, r4, r5]) - hV (keyB [60, 35, r2, r3, r4, r5]) + FzF zq [60, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_35 = true := by decide +kernel
  simp only [chkB60_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 36, r2, r3, r4, r5]) - hH (keyL [60, 36, r2, r3, r4, r5]) +
      hV (keyT [60, 36, r2, r3, r4, r5]) - hV (keyB [60, 36, r2, r3, r4, r5]) + FzF zq [60, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_36 :
    ∀ r2, r2 < 64 → allowed (code3 60 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 36, r2, r3, r4, r5]) - hH (keyL [60, 36, r2, r3, r4, r5]) +
      hV (keyT [60, 36, r2, r3, r4, r5]) - hV (keyB [60, 36, r2, r3, r4, r5]) + FzF zq [60, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_36 = true := by decide +kernel
  simp only [chkB60_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 37, r2, r3, r4, r5]) - hH (keyL [60, 37, r2, r3, r4, r5]) +
      hV (keyT [60, 37, r2, r3, r4, r5]) - hV (keyB [60, 37, r2, r3, r4, r5]) + FzF zq [60, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_37 :
    ∀ r2, r2 < 64 → allowed (code3 60 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 37, r2, r3, r4, r5]) - hH (keyL [60, 37, r2, r3, r4, r5]) +
      hV (keyT [60, 37, r2, r3, r4, r5]) - hV (keyB [60, 37, r2, r3, r4, r5]) + FzF zq [60, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_37 = true := by decide +kernel
  simp only [chkB60_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 38, r2, r3, r4, r5]) - hH (keyL [60, 38, r2, r3, r4, r5]) +
      hV (keyT [60, 38, r2, r3, r4, r5]) - hV (keyB [60, 38, r2, r3, r4, r5]) + FzF zq [60, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_38 :
    ∀ r2, r2 < 64 → allowed (code3 60 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 38, r2, r3, r4, r5]) - hH (keyL [60, 38, r2, r3, r4, r5]) +
      hV (keyT [60, 38, r2, r3, r4, r5]) - hV (keyB [60, 38, r2, r3, r4, r5]) + FzF zq [60, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_38 = true := by decide +kernel
  simp only [chkB60_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 39, r2, r3, r4, r5]) - hH (keyL [60, 39, r2, r3, r4, r5]) +
      hV (keyT [60, 39, r2, r3, r4, r5]) - hV (keyB [60, 39, r2, r3, r4, r5]) + FzF zq [60, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_39 :
    ∀ r2, r2 < 64 → allowed (code3 60 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 39, r2, r3, r4, r5]) - hH (keyL [60, 39, r2, r3, r4, r5]) +
      hV (keyT [60, 39, r2, r3, r4, r5]) - hV (keyB [60, 39, r2, r3, r4, r5]) + FzF zq [60, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_39 = true := by decide +kernel
  simp only [chkB60_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 40, r2, r3, r4, r5]) - hH (keyL [60, 40, r2, r3, r4, r5]) +
      hV (keyT [60, 40, r2, r3, r4, r5]) - hV (keyB [60, 40, r2, r3, r4, r5]) + FzF zq [60, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_40 :
    ∀ r2, r2 < 64 → allowed (code3 60 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 40, r2, r3, r4, r5]) - hH (keyL [60, 40, r2, r3, r4, r5]) +
      hV (keyT [60, 40, r2, r3, r4, r5]) - hV (keyB [60, 40, r2, r3, r4, r5]) + FzF zq [60, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_40 = true := by decide +kernel
  simp only [chkB60_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 41, r2, r3, r4, r5]) - hH (keyL [60, 41, r2, r3, r4, r5]) +
      hV (keyT [60, 41, r2, r3, r4, r5]) - hV (keyB [60, 41, r2, r3, r4, r5]) + FzF zq [60, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_41 :
    ∀ r2, r2 < 64 → allowed (code3 60 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 41, r2, r3, r4, r5]) - hH (keyL [60, 41, r2, r3, r4, r5]) +
      hV (keyT [60, 41, r2, r3, r4, r5]) - hV (keyB [60, 41, r2, r3, r4, r5]) + FzF zq [60, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_41 = true := by decide +kernel
  simp only [chkB60_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 42, r2, r3, r4, r5]) - hH (keyL [60, 42, r2, r3, r4, r5]) +
      hV (keyT [60, 42, r2, r3, r4, r5]) - hV (keyB [60, 42, r2, r3, r4, r5]) + FzF zq [60, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_42 :
    ∀ r2, r2 < 64 → allowed (code3 60 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 42, r2, r3, r4, r5]) - hH (keyL [60, 42, r2, r3, r4, r5]) +
      hV (keyT [60, 42, r2, r3, r4, r5]) - hV (keyB [60, 42, r2, r3, r4, r5]) + FzF zq [60, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_42 = true := by decide +kernel
  simp only [chkB60_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 43, r2, r3, r4, r5]) - hH (keyL [60, 43, r2, r3, r4, r5]) +
      hV (keyT [60, 43, r2, r3, r4, r5]) - hV (keyB [60, 43, r2, r3, r4, r5]) + FzF zq [60, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_43 :
    ∀ r2, r2 < 64 → allowed (code3 60 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 43, r2, r3, r4, r5]) - hH (keyL [60, 43, r2, r3, r4, r5]) +
      hV (keyT [60, 43, r2, r3, r4, r5]) - hV (keyB [60, 43, r2, r3, r4, r5]) + FzF zq [60, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_43 = true := by decide +kernel
  simp only [chkB60_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 44, r2, r3, r4, r5]) - hH (keyL [60, 44, r2, r3, r4, r5]) +
      hV (keyT [60, 44, r2, r3, r4, r5]) - hV (keyB [60, 44, r2, r3, r4, r5]) + FzF zq [60, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_44 :
    ∀ r2, r2 < 64 → allowed (code3 60 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 44, r2, r3, r4, r5]) - hH (keyL [60, 44, r2, r3, r4, r5]) +
      hV (keyT [60, 44, r2, r3, r4, r5]) - hV (keyB [60, 44, r2, r3, r4, r5]) + FzF zq [60, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_44 = true := by decide +kernel
  simp only [chkB60_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 45, r2, r3, r4, r5]) - hH (keyL [60, 45, r2, r3, r4, r5]) +
      hV (keyT [60, 45, r2, r3, r4, r5]) - hV (keyB [60, 45, r2, r3, r4, r5]) + FzF zq [60, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_45 :
    ∀ r2, r2 < 64 → allowed (code3 60 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 45, r2, r3, r4, r5]) - hH (keyL [60, 45, r2, r3, r4, r5]) +
      hV (keyT [60, 45, r2, r3, r4, r5]) - hV (keyB [60, 45, r2, r3, r4, r5]) + FzF zq [60, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_45 = true := by decide +kernel
  simp only [chkB60_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 46, r2, r3, r4, r5]) - hH (keyL [60, 46, r2, r3, r4, r5]) +
      hV (keyT [60, 46, r2, r3, r4, r5]) - hV (keyB [60, 46, r2, r3, r4, r5]) + FzF zq [60, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_46 :
    ∀ r2, r2 < 64 → allowed (code3 60 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 46, r2, r3, r4, r5]) - hH (keyL [60, 46, r2, r3, r4, r5]) +
      hV (keyT [60, 46, r2, r3, r4, r5]) - hV (keyB [60, 46, r2, r3, r4, r5]) + FzF zq [60, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_46 = true := by decide +kernel
  simp only [chkB60_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 47, r2, r3, r4, r5]) - hH (keyL [60, 47, r2, r3, r4, r5]) +
      hV (keyT [60, 47, r2, r3, r4, r5]) - hV (keyB [60, 47, r2, r3, r4, r5]) + FzF zq [60, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_47 :
    ∀ r2, r2 < 64 → allowed (code3 60 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 47, r2, r3, r4, r5]) - hH (keyL [60, 47, r2, r3, r4, r5]) +
      hV (keyT [60, 47, r2, r3, r4, r5]) - hV (keyB [60, 47, r2, r3, r4, r5]) + FzF zq [60, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_47 = true := by decide +kernel
  simp only [chkB60_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 48, r2, r3, r4, r5]) - hH (keyL [60, 48, r2, r3, r4, r5]) +
      hV (keyT [60, 48, r2, r3, r4, r5]) - hV (keyB [60, 48, r2, r3, r4, r5]) + FzF zq [60, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_48 :
    ∀ r2, r2 < 64 → allowed (code3 60 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 48, r2, r3, r4, r5]) - hH (keyL [60, 48, r2, r3, r4, r5]) +
      hV (keyT [60, 48, r2, r3, r4, r5]) - hV (keyB [60, 48, r2, r3, r4, r5]) + FzF zq [60, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_48 = true := by decide +kernel
  simp only [chkB60_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 49, r2, r3, r4, r5]) - hH (keyL [60, 49, r2, r3, r4, r5]) +
      hV (keyT [60, 49, r2, r3, r4, r5]) - hV (keyB [60, 49, r2, r3, r4, r5]) + FzF zq [60, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_49 :
    ∀ r2, r2 < 64 → allowed (code3 60 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 49, r2, r3, r4, r5]) - hH (keyL [60, 49, r2, r3, r4, r5]) +
      hV (keyT [60, 49, r2, r3, r4, r5]) - hV (keyB [60, 49, r2, r3, r4, r5]) + FzF zq [60, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_49 = true := by decide +kernel
  simp only [chkB60_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 50, r2, r3, r4, r5]) - hH (keyL [60, 50, r2, r3, r4, r5]) +
      hV (keyT [60, 50, r2, r3, r4, r5]) - hV (keyB [60, 50, r2, r3, r4, r5]) + FzF zq [60, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_50 :
    ∀ r2, r2 < 64 → allowed (code3 60 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 50, r2, r3, r4, r5]) - hH (keyL [60, 50, r2, r3, r4, r5]) +
      hV (keyT [60, 50, r2, r3, r4, r5]) - hV (keyB [60, 50, r2, r3, r4, r5]) + FzF zq [60, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_50 = true := by decide +kernel
  simp only [chkB60_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 51, r2, r3, r4, r5]) - hH (keyL [60, 51, r2, r3, r4, r5]) +
      hV (keyT [60, 51, r2, r3, r4, r5]) - hV (keyB [60, 51, r2, r3, r4, r5]) + FzF zq [60, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_51 :
    ∀ r2, r2 < 64 → allowed (code3 60 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 51, r2, r3, r4, r5]) - hH (keyL [60, 51, r2, r3, r4, r5]) +
      hV (keyT [60, 51, r2, r3, r4, r5]) - hV (keyB [60, 51, r2, r3, r4, r5]) + FzF zq [60, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_51 = true := by decide +kernel
  simp only [chkB60_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 52, r2, r3, r4, r5]) - hH (keyL [60, 52, r2, r3, r4, r5]) +
      hV (keyT [60, 52, r2, r3, r4, r5]) - hV (keyB [60, 52, r2, r3, r4, r5]) + FzF zq [60, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_52 :
    ∀ r2, r2 < 64 → allowed (code3 60 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 52, r2, r3, r4, r5]) - hH (keyL [60, 52, r2, r3, r4, r5]) +
      hV (keyT [60, 52, r2, r3, r4, r5]) - hV (keyB [60, 52, r2, r3, r4, r5]) + FzF zq [60, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_52 = true := by decide +kernel
  simp only [chkB60_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 53, r2, r3, r4, r5]) - hH (keyL [60, 53, r2, r3, r4, r5]) +
      hV (keyT [60, 53, r2, r3, r4, r5]) - hV (keyB [60, 53, r2, r3, r4, r5]) + FzF zq [60, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_53 :
    ∀ r2, r2 < 64 → allowed (code3 60 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 53, r2, r3, r4, r5]) - hH (keyL [60, 53, r2, r3, r4, r5]) +
      hV (keyT [60, 53, r2, r3, r4, r5]) - hV (keyB [60, 53, r2, r3, r4, r5]) + FzF zq [60, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_53 = true := by decide +kernel
  simp only [chkB60_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 54, r2, r3, r4, r5]) - hH (keyL [60, 54, r2, r3, r4, r5]) +
      hV (keyT [60, 54, r2, r3, r4, r5]) - hV (keyB [60, 54, r2, r3, r4, r5]) + FzF zq [60, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_54 :
    ∀ r2, r2 < 64 → allowed (code3 60 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 54, r2, r3, r4, r5]) - hH (keyL [60, 54, r2, r3, r4, r5]) +
      hV (keyT [60, 54, r2, r3, r4, r5]) - hV (keyB [60, 54, r2, r3, r4, r5]) + FzF zq [60, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_54 = true := by decide +kernel
  simp only [chkB60_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 55, r2, r3, r4, r5]) - hH (keyL [60, 55, r2, r3, r4, r5]) +
      hV (keyT [60, 55, r2, r3, r4, r5]) - hV (keyB [60, 55, r2, r3, r4, r5]) + FzF zq [60, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_55 :
    ∀ r2, r2 < 64 → allowed (code3 60 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 55, r2, r3, r4, r5]) - hH (keyL [60, 55, r2, r3, r4, r5]) +
      hV (keyT [60, 55, r2, r3, r4, r5]) - hV (keyB [60, 55, r2, r3, r4, r5]) + FzF zq [60, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_55 = true := by decide +kernel
  simp only [chkB60_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 56, r2, r3, r4, r5]) - hH (keyL [60, 56, r2, r3, r4, r5]) +
      hV (keyT [60, 56, r2, r3, r4, r5]) - hV (keyB [60, 56, r2, r3, r4, r5]) + FzF zq [60, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_56 :
    ∀ r2, r2 < 64 → allowed (code3 60 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 56, r2, r3, r4, r5]) - hH (keyL [60, 56, r2, r3, r4, r5]) +
      hV (keyT [60, 56, r2, r3, r4, r5]) - hV (keyB [60, 56, r2, r3, r4, r5]) + FzF zq [60, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_56 = true := by decide +kernel
  simp only [chkB60_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 57, r2, r3, r4, r5]) - hH (keyL [60, 57, r2, r3, r4, r5]) +
      hV (keyT [60, 57, r2, r3, r4, r5]) - hV (keyB [60, 57, r2, r3, r4, r5]) + FzF zq [60, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_57 :
    ∀ r2, r2 < 64 → allowed (code3 60 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 57, r2, r3, r4, r5]) - hH (keyL [60, 57, r2, r3, r4, r5]) +
      hV (keyT [60, 57, r2, r3, r4, r5]) - hV (keyB [60, 57, r2, r3, r4, r5]) + FzF zq [60, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_57 = true := by decide +kernel
  simp only [chkB60_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 58, r2, r3, r4, r5]) - hH (keyL [60, 58, r2, r3, r4, r5]) +
      hV (keyT [60, 58, r2, r3, r4, r5]) - hV (keyB [60, 58, r2, r3, r4, r5]) + FzF zq [60, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_58 :
    ∀ r2, r2 < 64 → allowed (code3 60 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 58, r2, r3, r4, r5]) - hH (keyL [60, 58, r2, r3, r4, r5]) +
      hV (keyT [60, 58, r2, r3, r4, r5]) - hV (keyB [60, 58, r2, r3, r4, r5]) + FzF zq [60, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_58 = true := by decide +kernel
  simp only [chkB60_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 59, r2, r3, r4, r5]) - hH (keyL [60, 59, r2, r3, r4, r5]) +
      hV (keyT [60, 59, r2, r3, r4, r5]) - hV (keyB [60, 59, r2, r3, r4, r5]) + FzF zq [60, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_59 :
    ∀ r2, r2 < 64 → allowed (code3 60 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 59, r2, r3, r4, r5]) - hH (keyL [60, 59, r2, r3, r4, r5]) +
      hV (keyT [60, 59, r2, r3, r4, r5]) - hV (keyB [60, 59, r2, r3, r4, r5]) + FzF zq [60, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_59 = true := by decide +kernel
  simp only [chkB60_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 60, r2, r3, r4, r5]) - hH (keyL [60, 60, r2, r3, r4, r5]) +
      hV (keyT [60, 60, r2, r3, r4, r5]) - hV (keyB [60, 60, r2, r3, r4, r5]) + FzF zq [60, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_60 :
    ∀ r2, r2 < 64 → allowed (code3 60 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 60, r2, r3, r4, r5]) - hH (keyL [60, 60, r2, r3, r4, r5]) +
      hV (keyT [60, 60, r2, r3, r4, r5]) - hV (keyB [60, 60, r2, r3, r4, r5]) + FzF zq [60, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_60 = true := by decide +kernel
  simp only [chkB60_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 61, r2, r3, r4, r5]) - hH (keyL [60, 61, r2, r3, r4, r5]) +
      hV (keyT [60, 61, r2, r3, r4, r5]) - hV (keyB [60, 61, r2, r3, r4, r5]) + FzF zq [60, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_61 :
    ∀ r2, r2 < 64 → allowed (code3 60 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 61, r2, r3, r4, r5]) - hH (keyL [60, 61, r2, r3, r4, r5]) +
      hV (keyT [60, 61, r2, r3, r4, r5]) - hV (keyB [60, 61, r2, r3, r4, r5]) + FzF zq [60, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_61 = true := by decide +kernel
  simp only [chkB60_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 62, r2, r3, r4, r5]) - hH (keyL [60, 62, r2, r3, r4, r5]) +
      hV (keyT [60, 62, r2, r3, r4, r5]) - hV (keyB [60, 62, r2, r3, r4, r5]) + FzF zq [60, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_62 :
    ∀ r2, r2 < 64 → allowed (code3 60 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 62, r2, r3, r4, r5]) - hH (keyL [60, 62, r2, r3, r4, r5]) +
      hV (keyT [60, 62, r2, r3, r4, r5]) - hV (keyB [60, 62, r2, r3, r4, r5]) + FzF zq [60, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_62 = true := by decide +kernel
  simp only [chkB60_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB60_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 60 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [60, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 63, r2, r3, r4, r5]) - hH (keyL [60, 63, r2, r3, r4, r5]) +
      hV (keyT [60, 63, r2, r3, r4, r5]) - hV (keyB [60, 63, r2, r3, r4, r5]) + FzF zq [60, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk60_63 :
    ∀ r2, r2 < 64 → allowed (code3 60 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, 63, r2, r3, r4, r5]) - hH (keyL [60, 63, r2, r3, r4, r5]) +
      hV (keyT [60, 63, r2, r3, r4, r5]) - hV (keyB [60, 63, r2, r3, r4, r5]) + FzF zq [60, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB60_63 = true := by decide +kernel
  simp only [chkB60_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 60 satisfies the certificate inequality. -/
theorem chk60 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 60 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [60, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [60, r1, r2, r3, r4, r5]) - hH (keyL [60, r1, r2, r3, r4, r5]) +
      hV (keyT [60, r1, r2, r3, r4, r5]) - hV (keyB [60, r1, r2, r3, r4, r5]) + FzF zq [60, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk60_0
  · exact chk60_1
  · exact chk60_2
  · exact chk60_3
  · exact chk60_4
  · exact chk60_5
  · exact chk60_6
  · exact chk60_7
  · exact chk60_8
  · exact chk60_9
  · exact chk60_10
  · exact chk60_11
  · exact chk60_12
  · exact chk60_13
  · exact chk60_14
  · exact chk60_15
  · exact chk60_16
  · exact chk60_17
  · exact chk60_18
  · exact chk60_19
  · exact chk60_20
  · exact chk60_21
  · exact chk60_22
  · exact chk60_23
  · exact chk60_24
  · exact chk60_25
  · exact chk60_26
  · exact chk60_27
  · exact chk60_28
  · exact chk60_29
  · exact chk60_30
  · exact chk60_31
  · exact chk60_32
  · exact chk60_33
  · exact chk60_34
  · exact chk60_35
  · exact chk60_36
  · exact chk60_37
  · exact chk60_38
  · exact chk60_39
  · exact chk60_40
  · exact chk60_41
  · exact chk60_42
  · exact chk60_43
  · exact chk60_44
  · exact chk60_45
  · exact chk60_46
  · exact chk60_47
  · exact chk60_48
  · exact chk60_49
  · exact chk60_50
  · exact chk60_51
  · exact chk60_52
  · exact chk60_53
  · exact chk60_54
  · exact chk60_55
  · exact chk60_56
  · exact chk60_57
  · exact chk60_58
  · exact chk60_59
  · exact chk60_60
  · exact chk60_61
  · exact chk60_62
  · exact chk60_63

end ThinCoupled.Proto6
