import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB11_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 0, r2, r3, r4, r5]) - hH (keyL [11, 0, r2, r3, r4, r5]) +
      hV (keyT [11, 0, r2, r3, r4, r5]) - hV (keyB [11, 0, r2, r3, r4, r5]) + FzF zq [11, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_0 :
    ∀ r2, r2 < 64 → allowed (code3 11 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 0, r2, r3, r4, r5]) - hH (keyL [11, 0, r2, r3, r4, r5]) +
      hV (keyT [11, 0, r2, r3, r4, r5]) - hV (keyB [11, 0, r2, r3, r4, r5]) + FzF zq [11, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_0 = true := by decide +kernel
  simp only [chkB11_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 1, r2, r3, r4, r5]) - hH (keyL [11, 1, r2, r3, r4, r5]) +
      hV (keyT [11, 1, r2, r3, r4, r5]) - hV (keyB [11, 1, r2, r3, r4, r5]) + FzF zq [11, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_1 :
    ∀ r2, r2 < 64 → allowed (code3 11 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 1, r2, r3, r4, r5]) - hH (keyL [11, 1, r2, r3, r4, r5]) +
      hV (keyT [11, 1, r2, r3, r4, r5]) - hV (keyB [11, 1, r2, r3, r4, r5]) + FzF zq [11, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_1 = true := by decide +kernel
  simp only [chkB11_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 2, r2, r3, r4, r5]) - hH (keyL [11, 2, r2, r3, r4, r5]) +
      hV (keyT [11, 2, r2, r3, r4, r5]) - hV (keyB [11, 2, r2, r3, r4, r5]) + FzF zq [11, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_2 :
    ∀ r2, r2 < 64 → allowed (code3 11 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 2, r2, r3, r4, r5]) - hH (keyL [11, 2, r2, r3, r4, r5]) +
      hV (keyT [11, 2, r2, r3, r4, r5]) - hV (keyB [11, 2, r2, r3, r4, r5]) + FzF zq [11, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_2 = true := by decide +kernel
  simp only [chkB11_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 3, r2, r3, r4, r5]) - hH (keyL [11, 3, r2, r3, r4, r5]) +
      hV (keyT [11, 3, r2, r3, r4, r5]) - hV (keyB [11, 3, r2, r3, r4, r5]) + FzF zq [11, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_3 :
    ∀ r2, r2 < 64 → allowed (code3 11 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 3, r2, r3, r4, r5]) - hH (keyL [11, 3, r2, r3, r4, r5]) +
      hV (keyT [11, 3, r2, r3, r4, r5]) - hV (keyB [11, 3, r2, r3, r4, r5]) + FzF zq [11, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_3 = true := by decide +kernel
  simp only [chkB11_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 4, r2, r3, r4, r5]) - hH (keyL [11, 4, r2, r3, r4, r5]) +
      hV (keyT [11, 4, r2, r3, r4, r5]) - hV (keyB [11, 4, r2, r3, r4, r5]) + FzF zq [11, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_4 :
    ∀ r2, r2 < 64 → allowed (code3 11 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 4, r2, r3, r4, r5]) - hH (keyL [11, 4, r2, r3, r4, r5]) +
      hV (keyT [11, 4, r2, r3, r4, r5]) - hV (keyB [11, 4, r2, r3, r4, r5]) + FzF zq [11, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_4 = true := by decide +kernel
  simp only [chkB11_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 5, r2, r3, r4, r5]) - hH (keyL [11, 5, r2, r3, r4, r5]) +
      hV (keyT [11, 5, r2, r3, r4, r5]) - hV (keyB [11, 5, r2, r3, r4, r5]) + FzF zq [11, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_5 :
    ∀ r2, r2 < 64 → allowed (code3 11 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 5, r2, r3, r4, r5]) - hH (keyL [11, 5, r2, r3, r4, r5]) +
      hV (keyT [11, 5, r2, r3, r4, r5]) - hV (keyB [11, 5, r2, r3, r4, r5]) + FzF zq [11, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_5 = true := by decide +kernel
  simp only [chkB11_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 6, r2, r3, r4, r5]) - hH (keyL [11, 6, r2, r3, r4, r5]) +
      hV (keyT [11, 6, r2, r3, r4, r5]) - hV (keyB [11, 6, r2, r3, r4, r5]) + FzF zq [11, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_6 :
    ∀ r2, r2 < 64 → allowed (code3 11 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 6, r2, r3, r4, r5]) - hH (keyL [11, 6, r2, r3, r4, r5]) +
      hV (keyT [11, 6, r2, r3, r4, r5]) - hV (keyB [11, 6, r2, r3, r4, r5]) + FzF zq [11, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_6 = true := by decide +kernel
  simp only [chkB11_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 7, r2, r3, r4, r5]) - hH (keyL [11, 7, r2, r3, r4, r5]) +
      hV (keyT [11, 7, r2, r3, r4, r5]) - hV (keyB [11, 7, r2, r3, r4, r5]) + FzF zq [11, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_7 :
    ∀ r2, r2 < 64 → allowed (code3 11 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 7, r2, r3, r4, r5]) - hH (keyL [11, 7, r2, r3, r4, r5]) +
      hV (keyT [11, 7, r2, r3, r4, r5]) - hV (keyB [11, 7, r2, r3, r4, r5]) + FzF zq [11, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_7 = true := by decide +kernel
  simp only [chkB11_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 8, r2, r3, r4, r5]) - hH (keyL [11, 8, r2, r3, r4, r5]) +
      hV (keyT [11, 8, r2, r3, r4, r5]) - hV (keyB [11, 8, r2, r3, r4, r5]) + FzF zq [11, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_8 :
    ∀ r2, r2 < 64 → allowed (code3 11 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 8, r2, r3, r4, r5]) - hH (keyL [11, 8, r2, r3, r4, r5]) +
      hV (keyT [11, 8, r2, r3, r4, r5]) - hV (keyB [11, 8, r2, r3, r4, r5]) + FzF zq [11, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_8 = true := by decide +kernel
  simp only [chkB11_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 9, r2, r3, r4, r5]) - hH (keyL [11, 9, r2, r3, r4, r5]) +
      hV (keyT [11, 9, r2, r3, r4, r5]) - hV (keyB [11, 9, r2, r3, r4, r5]) + FzF zq [11, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_9 :
    ∀ r2, r2 < 64 → allowed (code3 11 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 9, r2, r3, r4, r5]) - hH (keyL [11, 9, r2, r3, r4, r5]) +
      hV (keyT [11, 9, r2, r3, r4, r5]) - hV (keyB [11, 9, r2, r3, r4, r5]) + FzF zq [11, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_9 = true := by decide +kernel
  simp only [chkB11_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 10, r2, r3, r4, r5]) - hH (keyL [11, 10, r2, r3, r4, r5]) +
      hV (keyT [11, 10, r2, r3, r4, r5]) - hV (keyB [11, 10, r2, r3, r4, r5]) + FzF zq [11, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_10 :
    ∀ r2, r2 < 64 → allowed (code3 11 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 10, r2, r3, r4, r5]) - hH (keyL [11, 10, r2, r3, r4, r5]) +
      hV (keyT [11, 10, r2, r3, r4, r5]) - hV (keyB [11, 10, r2, r3, r4, r5]) + FzF zq [11, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_10 = true := by decide +kernel
  simp only [chkB11_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 11, r2, r3, r4, r5]) - hH (keyL [11, 11, r2, r3, r4, r5]) +
      hV (keyT [11, 11, r2, r3, r4, r5]) - hV (keyB [11, 11, r2, r3, r4, r5]) + FzF zq [11, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_11 :
    ∀ r2, r2 < 64 → allowed (code3 11 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 11, r2, r3, r4, r5]) - hH (keyL [11, 11, r2, r3, r4, r5]) +
      hV (keyT [11, 11, r2, r3, r4, r5]) - hV (keyB [11, 11, r2, r3, r4, r5]) + FzF zq [11, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_11 = true := by decide +kernel
  simp only [chkB11_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 12, r2, r3, r4, r5]) - hH (keyL [11, 12, r2, r3, r4, r5]) +
      hV (keyT [11, 12, r2, r3, r4, r5]) - hV (keyB [11, 12, r2, r3, r4, r5]) + FzF zq [11, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_12 :
    ∀ r2, r2 < 64 → allowed (code3 11 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 12, r2, r3, r4, r5]) - hH (keyL [11, 12, r2, r3, r4, r5]) +
      hV (keyT [11, 12, r2, r3, r4, r5]) - hV (keyB [11, 12, r2, r3, r4, r5]) + FzF zq [11, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_12 = true := by decide +kernel
  simp only [chkB11_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 13, r2, r3, r4, r5]) - hH (keyL [11, 13, r2, r3, r4, r5]) +
      hV (keyT [11, 13, r2, r3, r4, r5]) - hV (keyB [11, 13, r2, r3, r4, r5]) + FzF zq [11, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_13 :
    ∀ r2, r2 < 64 → allowed (code3 11 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 13, r2, r3, r4, r5]) - hH (keyL [11, 13, r2, r3, r4, r5]) +
      hV (keyT [11, 13, r2, r3, r4, r5]) - hV (keyB [11, 13, r2, r3, r4, r5]) + FzF zq [11, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_13 = true := by decide +kernel
  simp only [chkB11_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 14, r2, r3, r4, r5]) - hH (keyL [11, 14, r2, r3, r4, r5]) +
      hV (keyT [11, 14, r2, r3, r4, r5]) - hV (keyB [11, 14, r2, r3, r4, r5]) + FzF zq [11, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_14 :
    ∀ r2, r2 < 64 → allowed (code3 11 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 14, r2, r3, r4, r5]) - hH (keyL [11, 14, r2, r3, r4, r5]) +
      hV (keyT [11, 14, r2, r3, r4, r5]) - hV (keyB [11, 14, r2, r3, r4, r5]) + FzF zq [11, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_14 = true := by decide +kernel
  simp only [chkB11_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 15, r2, r3, r4, r5]) - hH (keyL [11, 15, r2, r3, r4, r5]) +
      hV (keyT [11, 15, r2, r3, r4, r5]) - hV (keyB [11, 15, r2, r3, r4, r5]) + FzF zq [11, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_15 :
    ∀ r2, r2 < 64 → allowed (code3 11 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 15, r2, r3, r4, r5]) - hH (keyL [11, 15, r2, r3, r4, r5]) +
      hV (keyT [11, 15, r2, r3, r4, r5]) - hV (keyB [11, 15, r2, r3, r4, r5]) + FzF zq [11, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_15 = true := by decide +kernel
  simp only [chkB11_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 16, r2, r3, r4, r5]) - hH (keyL [11, 16, r2, r3, r4, r5]) +
      hV (keyT [11, 16, r2, r3, r4, r5]) - hV (keyB [11, 16, r2, r3, r4, r5]) + FzF zq [11, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_16 :
    ∀ r2, r2 < 64 → allowed (code3 11 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 16, r2, r3, r4, r5]) - hH (keyL [11, 16, r2, r3, r4, r5]) +
      hV (keyT [11, 16, r2, r3, r4, r5]) - hV (keyB [11, 16, r2, r3, r4, r5]) + FzF zq [11, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_16 = true := by decide +kernel
  simp only [chkB11_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 17, r2, r3, r4, r5]) - hH (keyL [11, 17, r2, r3, r4, r5]) +
      hV (keyT [11, 17, r2, r3, r4, r5]) - hV (keyB [11, 17, r2, r3, r4, r5]) + FzF zq [11, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_17 :
    ∀ r2, r2 < 64 → allowed (code3 11 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 17, r2, r3, r4, r5]) - hH (keyL [11, 17, r2, r3, r4, r5]) +
      hV (keyT [11, 17, r2, r3, r4, r5]) - hV (keyB [11, 17, r2, r3, r4, r5]) + FzF zq [11, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_17 = true := by decide +kernel
  simp only [chkB11_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 18, r2, r3, r4, r5]) - hH (keyL [11, 18, r2, r3, r4, r5]) +
      hV (keyT [11, 18, r2, r3, r4, r5]) - hV (keyB [11, 18, r2, r3, r4, r5]) + FzF zq [11, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_18 :
    ∀ r2, r2 < 64 → allowed (code3 11 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 18, r2, r3, r4, r5]) - hH (keyL [11, 18, r2, r3, r4, r5]) +
      hV (keyT [11, 18, r2, r3, r4, r5]) - hV (keyB [11, 18, r2, r3, r4, r5]) + FzF zq [11, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_18 = true := by decide +kernel
  simp only [chkB11_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 19, r2, r3, r4, r5]) - hH (keyL [11, 19, r2, r3, r4, r5]) +
      hV (keyT [11, 19, r2, r3, r4, r5]) - hV (keyB [11, 19, r2, r3, r4, r5]) + FzF zq [11, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_19 :
    ∀ r2, r2 < 64 → allowed (code3 11 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 19, r2, r3, r4, r5]) - hH (keyL [11, 19, r2, r3, r4, r5]) +
      hV (keyT [11, 19, r2, r3, r4, r5]) - hV (keyB [11, 19, r2, r3, r4, r5]) + FzF zq [11, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_19 = true := by decide +kernel
  simp only [chkB11_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 20, r2, r3, r4, r5]) - hH (keyL [11, 20, r2, r3, r4, r5]) +
      hV (keyT [11, 20, r2, r3, r4, r5]) - hV (keyB [11, 20, r2, r3, r4, r5]) + FzF zq [11, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_20 :
    ∀ r2, r2 < 64 → allowed (code3 11 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 20, r2, r3, r4, r5]) - hH (keyL [11, 20, r2, r3, r4, r5]) +
      hV (keyT [11, 20, r2, r3, r4, r5]) - hV (keyB [11, 20, r2, r3, r4, r5]) + FzF zq [11, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_20 = true := by decide +kernel
  simp only [chkB11_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 21, r2, r3, r4, r5]) - hH (keyL [11, 21, r2, r3, r4, r5]) +
      hV (keyT [11, 21, r2, r3, r4, r5]) - hV (keyB [11, 21, r2, r3, r4, r5]) + FzF zq [11, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_21 :
    ∀ r2, r2 < 64 → allowed (code3 11 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 21, r2, r3, r4, r5]) - hH (keyL [11, 21, r2, r3, r4, r5]) +
      hV (keyT [11, 21, r2, r3, r4, r5]) - hV (keyB [11, 21, r2, r3, r4, r5]) + FzF zq [11, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_21 = true := by decide +kernel
  simp only [chkB11_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 22, r2, r3, r4, r5]) - hH (keyL [11, 22, r2, r3, r4, r5]) +
      hV (keyT [11, 22, r2, r3, r4, r5]) - hV (keyB [11, 22, r2, r3, r4, r5]) + FzF zq [11, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_22 :
    ∀ r2, r2 < 64 → allowed (code3 11 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 22, r2, r3, r4, r5]) - hH (keyL [11, 22, r2, r3, r4, r5]) +
      hV (keyT [11, 22, r2, r3, r4, r5]) - hV (keyB [11, 22, r2, r3, r4, r5]) + FzF zq [11, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_22 = true := by decide +kernel
  simp only [chkB11_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 23, r2, r3, r4, r5]) - hH (keyL [11, 23, r2, r3, r4, r5]) +
      hV (keyT [11, 23, r2, r3, r4, r5]) - hV (keyB [11, 23, r2, r3, r4, r5]) + FzF zq [11, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_23 :
    ∀ r2, r2 < 64 → allowed (code3 11 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 23, r2, r3, r4, r5]) - hH (keyL [11, 23, r2, r3, r4, r5]) +
      hV (keyT [11, 23, r2, r3, r4, r5]) - hV (keyB [11, 23, r2, r3, r4, r5]) + FzF zq [11, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_23 = true := by decide +kernel
  simp only [chkB11_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 24, r2, r3, r4, r5]) - hH (keyL [11, 24, r2, r3, r4, r5]) +
      hV (keyT [11, 24, r2, r3, r4, r5]) - hV (keyB [11, 24, r2, r3, r4, r5]) + FzF zq [11, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_24 :
    ∀ r2, r2 < 64 → allowed (code3 11 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 24, r2, r3, r4, r5]) - hH (keyL [11, 24, r2, r3, r4, r5]) +
      hV (keyT [11, 24, r2, r3, r4, r5]) - hV (keyB [11, 24, r2, r3, r4, r5]) + FzF zq [11, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_24 = true := by decide +kernel
  simp only [chkB11_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 25, r2, r3, r4, r5]) - hH (keyL [11, 25, r2, r3, r4, r5]) +
      hV (keyT [11, 25, r2, r3, r4, r5]) - hV (keyB [11, 25, r2, r3, r4, r5]) + FzF zq [11, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_25 :
    ∀ r2, r2 < 64 → allowed (code3 11 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 25, r2, r3, r4, r5]) - hH (keyL [11, 25, r2, r3, r4, r5]) +
      hV (keyT [11, 25, r2, r3, r4, r5]) - hV (keyB [11, 25, r2, r3, r4, r5]) + FzF zq [11, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_25 = true := by decide +kernel
  simp only [chkB11_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 26, r2, r3, r4, r5]) - hH (keyL [11, 26, r2, r3, r4, r5]) +
      hV (keyT [11, 26, r2, r3, r4, r5]) - hV (keyB [11, 26, r2, r3, r4, r5]) + FzF zq [11, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_26 :
    ∀ r2, r2 < 64 → allowed (code3 11 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 26, r2, r3, r4, r5]) - hH (keyL [11, 26, r2, r3, r4, r5]) +
      hV (keyT [11, 26, r2, r3, r4, r5]) - hV (keyB [11, 26, r2, r3, r4, r5]) + FzF zq [11, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_26 = true := by decide +kernel
  simp only [chkB11_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 27, r2, r3, r4, r5]) - hH (keyL [11, 27, r2, r3, r4, r5]) +
      hV (keyT [11, 27, r2, r3, r4, r5]) - hV (keyB [11, 27, r2, r3, r4, r5]) + FzF zq [11, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_27 :
    ∀ r2, r2 < 64 → allowed (code3 11 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 27, r2, r3, r4, r5]) - hH (keyL [11, 27, r2, r3, r4, r5]) +
      hV (keyT [11, 27, r2, r3, r4, r5]) - hV (keyB [11, 27, r2, r3, r4, r5]) + FzF zq [11, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_27 = true := by decide +kernel
  simp only [chkB11_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 28, r2, r3, r4, r5]) - hH (keyL [11, 28, r2, r3, r4, r5]) +
      hV (keyT [11, 28, r2, r3, r4, r5]) - hV (keyB [11, 28, r2, r3, r4, r5]) + FzF zq [11, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_28 :
    ∀ r2, r2 < 64 → allowed (code3 11 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 28, r2, r3, r4, r5]) - hH (keyL [11, 28, r2, r3, r4, r5]) +
      hV (keyT [11, 28, r2, r3, r4, r5]) - hV (keyB [11, 28, r2, r3, r4, r5]) + FzF zq [11, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_28 = true := by decide +kernel
  simp only [chkB11_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 29, r2, r3, r4, r5]) - hH (keyL [11, 29, r2, r3, r4, r5]) +
      hV (keyT [11, 29, r2, r3, r4, r5]) - hV (keyB [11, 29, r2, r3, r4, r5]) + FzF zq [11, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_29 :
    ∀ r2, r2 < 64 → allowed (code3 11 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 29, r2, r3, r4, r5]) - hH (keyL [11, 29, r2, r3, r4, r5]) +
      hV (keyT [11, 29, r2, r3, r4, r5]) - hV (keyB [11, 29, r2, r3, r4, r5]) + FzF zq [11, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_29 = true := by decide +kernel
  simp only [chkB11_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 30, r2, r3, r4, r5]) - hH (keyL [11, 30, r2, r3, r4, r5]) +
      hV (keyT [11, 30, r2, r3, r4, r5]) - hV (keyB [11, 30, r2, r3, r4, r5]) + FzF zq [11, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_30 :
    ∀ r2, r2 < 64 → allowed (code3 11 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 30, r2, r3, r4, r5]) - hH (keyL [11, 30, r2, r3, r4, r5]) +
      hV (keyT [11, 30, r2, r3, r4, r5]) - hV (keyB [11, 30, r2, r3, r4, r5]) + FzF zq [11, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_30 = true := by decide +kernel
  simp only [chkB11_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 31, r2, r3, r4, r5]) - hH (keyL [11, 31, r2, r3, r4, r5]) +
      hV (keyT [11, 31, r2, r3, r4, r5]) - hV (keyB [11, 31, r2, r3, r4, r5]) + FzF zq [11, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_31 :
    ∀ r2, r2 < 64 → allowed (code3 11 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 31, r2, r3, r4, r5]) - hH (keyL [11, 31, r2, r3, r4, r5]) +
      hV (keyT [11, 31, r2, r3, r4, r5]) - hV (keyB [11, 31, r2, r3, r4, r5]) + FzF zq [11, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_31 = true := by decide +kernel
  simp only [chkB11_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 32, r2, r3, r4, r5]) - hH (keyL [11, 32, r2, r3, r4, r5]) +
      hV (keyT [11, 32, r2, r3, r4, r5]) - hV (keyB [11, 32, r2, r3, r4, r5]) + FzF zq [11, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_32 :
    ∀ r2, r2 < 64 → allowed (code3 11 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 32, r2, r3, r4, r5]) - hH (keyL [11, 32, r2, r3, r4, r5]) +
      hV (keyT [11, 32, r2, r3, r4, r5]) - hV (keyB [11, 32, r2, r3, r4, r5]) + FzF zq [11, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_32 = true := by decide +kernel
  simp only [chkB11_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 33, r2, r3, r4, r5]) - hH (keyL [11, 33, r2, r3, r4, r5]) +
      hV (keyT [11, 33, r2, r3, r4, r5]) - hV (keyB [11, 33, r2, r3, r4, r5]) + FzF zq [11, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_33 :
    ∀ r2, r2 < 64 → allowed (code3 11 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 33, r2, r3, r4, r5]) - hH (keyL [11, 33, r2, r3, r4, r5]) +
      hV (keyT [11, 33, r2, r3, r4, r5]) - hV (keyB [11, 33, r2, r3, r4, r5]) + FzF zq [11, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_33 = true := by decide +kernel
  simp only [chkB11_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 34, r2, r3, r4, r5]) - hH (keyL [11, 34, r2, r3, r4, r5]) +
      hV (keyT [11, 34, r2, r3, r4, r5]) - hV (keyB [11, 34, r2, r3, r4, r5]) + FzF zq [11, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_34 :
    ∀ r2, r2 < 64 → allowed (code3 11 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 34, r2, r3, r4, r5]) - hH (keyL [11, 34, r2, r3, r4, r5]) +
      hV (keyT [11, 34, r2, r3, r4, r5]) - hV (keyB [11, 34, r2, r3, r4, r5]) + FzF zq [11, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_34 = true := by decide +kernel
  simp only [chkB11_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 35, r2, r3, r4, r5]) - hH (keyL [11, 35, r2, r3, r4, r5]) +
      hV (keyT [11, 35, r2, r3, r4, r5]) - hV (keyB [11, 35, r2, r3, r4, r5]) + FzF zq [11, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_35 :
    ∀ r2, r2 < 64 → allowed (code3 11 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 35, r2, r3, r4, r5]) - hH (keyL [11, 35, r2, r3, r4, r5]) +
      hV (keyT [11, 35, r2, r3, r4, r5]) - hV (keyB [11, 35, r2, r3, r4, r5]) + FzF zq [11, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_35 = true := by decide +kernel
  simp only [chkB11_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 36, r2, r3, r4, r5]) - hH (keyL [11, 36, r2, r3, r4, r5]) +
      hV (keyT [11, 36, r2, r3, r4, r5]) - hV (keyB [11, 36, r2, r3, r4, r5]) + FzF zq [11, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_36 :
    ∀ r2, r2 < 64 → allowed (code3 11 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 36, r2, r3, r4, r5]) - hH (keyL [11, 36, r2, r3, r4, r5]) +
      hV (keyT [11, 36, r2, r3, r4, r5]) - hV (keyB [11, 36, r2, r3, r4, r5]) + FzF zq [11, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_36 = true := by decide +kernel
  simp only [chkB11_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 37, r2, r3, r4, r5]) - hH (keyL [11, 37, r2, r3, r4, r5]) +
      hV (keyT [11, 37, r2, r3, r4, r5]) - hV (keyB [11, 37, r2, r3, r4, r5]) + FzF zq [11, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_37 :
    ∀ r2, r2 < 64 → allowed (code3 11 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 37, r2, r3, r4, r5]) - hH (keyL [11, 37, r2, r3, r4, r5]) +
      hV (keyT [11, 37, r2, r3, r4, r5]) - hV (keyB [11, 37, r2, r3, r4, r5]) + FzF zq [11, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_37 = true := by decide +kernel
  simp only [chkB11_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 38, r2, r3, r4, r5]) - hH (keyL [11, 38, r2, r3, r4, r5]) +
      hV (keyT [11, 38, r2, r3, r4, r5]) - hV (keyB [11, 38, r2, r3, r4, r5]) + FzF zq [11, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_38 :
    ∀ r2, r2 < 64 → allowed (code3 11 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 38, r2, r3, r4, r5]) - hH (keyL [11, 38, r2, r3, r4, r5]) +
      hV (keyT [11, 38, r2, r3, r4, r5]) - hV (keyB [11, 38, r2, r3, r4, r5]) + FzF zq [11, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_38 = true := by decide +kernel
  simp only [chkB11_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 39, r2, r3, r4, r5]) - hH (keyL [11, 39, r2, r3, r4, r5]) +
      hV (keyT [11, 39, r2, r3, r4, r5]) - hV (keyB [11, 39, r2, r3, r4, r5]) + FzF zq [11, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_39 :
    ∀ r2, r2 < 64 → allowed (code3 11 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 39, r2, r3, r4, r5]) - hH (keyL [11, 39, r2, r3, r4, r5]) +
      hV (keyT [11, 39, r2, r3, r4, r5]) - hV (keyB [11, 39, r2, r3, r4, r5]) + FzF zq [11, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_39 = true := by decide +kernel
  simp only [chkB11_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 40, r2, r3, r4, r5]) - hH (keyL [11, 40, r2, r3, r4, r5]) +
      hV (keyT [11, 40, r2, r3, r4, r5]) - hV (keyB [11, 40, r2, r3, r4, r5]) + FzF zq [11, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_40 :
    ∀ r2, r2 < 64 → allowed (code3 11 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 40, r2, r3, r4, r5]) - hH (keyL [11, 40, r2, r3, r4, r5]) +
      hV (keyT [11, 40, r2, r3, r4, r5]) - hV (keyB [11, 40, r2, r3, r4, r5]) + FzF zq [11, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_40 = true := by decide +kernel
  simp only [chkB11_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 41, r2, r3, r4, r5]) - hH (keyL [11, 41, r2, r3, r4, r5]) +
      hV (keyT [11, 41, r2, r3, r4, r5]) - hV (keyB [11, 41, r2, r3, r4, r5]) + FzF zq [11, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_41 :
    ∀ r2, r2 < 64 → allowed (code3 11 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 41, r2, r3, r4, r5]) - hH (keyL [11, 41, r2, r3, r4, r5]) +
      hV (keyT [11, 41, r2, r3, r4, r5]) - hV (keyB [11, 41, r2, r3, r4, r5]) + FzF zq [11, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_41 = true := by decide +kernel
  simp only [chkB11_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 42, r2, r3, r4, r5]) - hH (keyL [11, 42, r2, r3, r4, r5]) +
      hV (keyT [11, 42, r2, r3, r4, r5]) - hV (keyB [11, 42, r2, r3, r4, r5]) + FzF zq [11, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_42 :
    ∀ r2, r2 < 64 → allowed (code3 11 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 42, r2, r3, r4, r5]) - hH (keyL [11, 42, r2, r3, r4, r5]) +
      hV (keyT [11, 42, r2, r3, r4, r5]) - hV (keyB [11, 42, r2, r3, r4, r5]) + FzF zq [11, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_42 = true := by decide +kernel
  simp only [chkB11_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 43, r2, r3, r4, r5]) - hH (keyL [11, 43, r2, r3, r4, r5]) +
      hV (keyT [11, 43, r2, r3, r4, r5]) - hV (keyB [11, 43, r2, r3, r4, r5]) + FzF zq [11, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_43 :
    ∀ r2, r2 < 64 → allowed (code3 11 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 43, r2, r3, r4, r5]) - hH (keyL [11, 43, r2, r3, r4, r5]) +
      hV (keyT [11, 43, r2, r3, r4, r5]) - hV (keyB [11, 43, r2, r3, r4, r5]) + FzF zq [11, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_43 = true := by decide +kernel
  simp only [chkB11_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 44, r2, r3, r4, r5]) - hH (keyL [11, 44, r2, r3, r4, r5]) +
      hV (keyT [11, 44, r2, r3, r4, r5]) - hV (keyB [11, 44, r2, r3, r4, r5]) + FzF zq [11, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_44 :
    ∀ r2, r2 < 64 → allowed (code3 11 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 44, r2, r3, r4, r5]) - hH (keyL [11, 44, r2, r3, r4, r5]) +
      hV (keyT [11, 44, r2, r3, r4, r5]) - hV (keyB [11, 44, r2, r3, r4, r5]) + FzF zq [11, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_44 = true := by decide +kernel
  simp only [chkB11_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 45, r2, r3, r4, r5]) - hH (keyL [11, 45, r2, r3, r4, r5]) +
      hV (keyT [11, 45, r2, r3, r4, r5]) - hV (keyB [11, 45, r2, r3, r4, r5]) + FzF zq [11, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_45 :
    ∀ r2, r2 < 64 → allowed (code3 11 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 45, r2, r3, r4, r5]) - hH (keyL [11, 45, r2, r3, r4, r5]) +
      hV (keyT [11, 45, r2, r3, r4, r5]) - hV (keyB [11, 45, r2, r3, r4, r5]) + FzF zq [11, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_45 = true := by decide +kernel
  simp only [chkB11_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 46, r2, r3, r4, r5]) - hH (keyL [11, 46, r2, r3, r4, r5]) +
      hV (keyT [11, 46, r2, r3, r4, r5]) - hV (keyB [11, 46, r2, r3, r4, r5]) + FzF zq [11, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_46 :
    ∀ r2, r2 < 64 → allowed (code3 11 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 46, r2, r3, r4, r5]) - hH (keyL [11, 46, r2, r3, r4, r5]) +
      hV (keyT [11, 46, r2, r3, r4, r5]) - hV (keyB [11, 46, r2, r3, r4, r5]) + FzF zq [11, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_46 = true := by decide +kernel
  simp only [chkB11_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 47, r2, r3, r4, r5]) - hH (keyL [11, 47, r2, r3, r4, r5]) +
      hV (keyT [11, 47, r2, r3, r4, r5]) - hV (keyB [11, 47, r2, r3, r4, r5]) + FzF zq [11, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_47 :
    ∀ r2, r2 < 64 → allowed (code3 11 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 47, r2, r3, r4, r5]) - hH (keyL [11, 47, r2, r3, r4, r5]) +
      hV (keyT [11, 47, r2, r3, r4, r5]) - hV (keyB [11, 47, r2, r3, r4, r5]) + FzF zq [11, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_47 = true := by decide +kernel
  simp only [chkB11_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 48, r2, r3, r4, r5]) - hH (keyL [11, 48, r2, r3, r4, r5]) +
      hV (keyT [11, 48, r2, r3, r4, r5]) - hV (keyB [11, 48, r2, r3, r4, r5]) + FzF zq [11, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_48 :
    ∀ r2, r2 < 64 → allowed (code3 11 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 48, r2, r3, r4, r5]) - hH (keyL [11, 48, r2, r3, r4, r5]) +
      hV (keyT [11, 48, r2, r3, r4, r5]) - hV (keyB [11, 48, r2, r3, r4, r5]) + FzF zq [11, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_48 = true := by decide +kernel
  simp only [chkB11_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 49, r2, r3, r4, r5]) - hH (keyL [11, 49, r2, r3, r4, r5]) +
      hV (keyT [11, 49, r2, r3, r4, r5]) - hV (keyB [11, 49, r2, r3, r4, r5]) + FzF zq [11, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_49 :
    ∀ r2, r2 < 64 → allowed (code3 11 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 49, r2, r3, r4, r5]) - hH (keyL [11, 49, r2, r3, r4, r5]) +
      hV (keyT [11, 49, r2, r3, r4, r5]) - hV (keyB [11, 49, r2, r3, r4, r5]) + FzF zq [11, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_49 = true := by decide +kernel
  simp only [chkB11_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 50, r2, r3, r4, r5]) - hH (keyL [11, 50, r2, r3, r4, r5]) +
      hV (keyT [11, 50, r2, r3, r4, r5]) - hV (keyB [11, 50, r2, r3, r4, r5]) + FzF zq [11, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_50 :
    ∀ r2, r2 < 64 → allowed (code3 11 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 50, r2, r3, r4, r5]) - hH (keyL [11, 50, r2, r3, r4, r5]) +
      hV (keyT [11, 50, r2, r3, r4, r5]) - hV (keyB [11, 50, r2, r3, r4, r5]) + FzF zq [11, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_50 = true := by decide +kernel
  simp only [chkB11_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 51, r2, r3, r4, r5]) - hH (keyL [11, 51, r2, r3, r4, r5]) +
      hV (keyT [11, 51, r2, r3, r4, r5]) - hV (keyB [11, 51, r2, r3, r4, r5]) + FzF zq [11, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_51 :
    ∀ r2, r2 < 64 → allowed (code3 11 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 51, r2, r3, r4, r5]) - hH (keyL [11, 51, r2, r3, r4, r5]) +
      hV (keyT [11, 51, r2, r3, r4, r5]) - hV (keyB [11, 51, r2, r3, r4, r5]) + FzF zq [11, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_51 = true := by decide +kernel
  simp only [chkB11_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 52, r2, r3, r4, r5]) - hH (keyL [11, 52, r2, r3, r4, r5]) +
      hV (keyT [11, 52, r2, r3, r4, r5]) - hV (keyB [11, 52, r2, r3, r4, r5]) + FzF zq [11, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_52 :
    ∀ r2, r2 < 64 → allowed (code3 11 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 52, r2, r3, r4, r5]) - hH (keyL [11, 52, r2, r3, r4, r5]) +
      hV (keyT [11, 52, r2, r3, r4, r5]) - hV (keyB [11, 52, r2, r3, r4, r5]) + FzF zq [11, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_52 = true := by decide +kernel
  simp only [chkB11_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 53, r2, r3, r4, r5]) - hH (keyL [11, 53, r2, r3, r4, r5]) +
      hV (keyT [11, 53, r2, r3, r4, r5]) - hV (keyB [11, 53, r2, r3, r4, r5]) + FzF zq [11, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_53 :
    ∀ r2, r2 < 64 → allowed (code3 11 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 53, r2, r3, r4, r5]) - hH (keyL [11, 53, r2, r3, r4, r5]) +
      hV (keyT [11, 53, r2, r3, r4, r5]) - hV (keyB [11, 53, r2, r3, r4, r5]) + FzF zq [11, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_53 = true := by decide +kernel
  simp only [chkB11_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 54, r2, r3, r4, r5]) - hH (keyL [11, 54, r2, r3, r4, r5]) +
      hV (keyT [11, 54, r2, r3, r4, r5]) - hV (keyB [11, 54, r2, r3, r4, r5]) + FzF zq [11, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_54 :
    ∀ r2, r2 < 64 → allowed (code3 11 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 54, r2, r3, r4, r5]) - hH (keyL [11, 54, r2, r3, r4, r5]) +
      hV (keyT [11, 54, r2, r3, r4, r5]) - hV (keyB [11, 54, r2, r3, r4, r5]) + FzF zq [11, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_54 = true := by decide +kernel
  simp only [chkB11_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 55, r2, r3, r4, r5]) - hH (keyL [11, 55, r2, r3, r4, r5]) +
      hV (keyT [11, 55, r2, r3, r4, r5]) - hV (keyB [11, 55, r2, r3, r4, r5]) + FzF zq [11, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_55 :
    ∀ r2, r2 < 64 → allowed (code3 11 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 55, r2, r3, r4, r5]) - hH (keyL [11, 55, r2, r3, r4, r5]) +
      hV (keyT [11, 55, r2, r3, r4, r5]) - hV (keyB [11, 55, r2, r3, r4, r5]) + FzF zq [11, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_55 = true := by decide +kernel
  simp only [chkB11_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 56, r2, r3, r4, r5]) - hH (keyL [11, 56, r2, r3, r4, r5]) +
      hV (keyT [11, 56, r2, r3, r4, r5]) - hV (keyB [11, 56, r2, r3, r4, r5]) + FzF zq [11, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_56 :
    ∀ r2, r2 < 64 → allowed (code3 11 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 56, r2, r3, r4, r5]) - hH (keyL [11, 56, r2, r3, r4, r5]) +
      hV (keyT [11, 56, r2, r3, r4, r5]) - hV (keyB [11, 56, r2, r3, r4, r5]) + FzF zq [11, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_56 = true := by decide +kernel
  simp only [chkB11_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 57, r2, r3, r4, r5]) - hH (keyL [11, 57, r2, r3, r4, r5]) +
      hV (keyT [11, 57, r2, r3, r4, r5]) - hV (keyB [11, 57, r2, r3, r4, r5]) + FzF zq [11, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_57 :
    ∀ r2, r2 < 64 → allowed (code3 11 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 57, r2, r3, r4, r5]) - hH (keyL [11, 57, r2, r3, r4, r5]) +
      hV (keyT [11, 57, r2, r3, r4, r5]) - hV (keyB [11, 57, r2, r3, r4, r5]) + FzF zq [11, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_57 = true := by decide +kernel
  simp only [chkB11_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 58, r2, r3, r4, r5]) - hH (keyL [11, 58, r2, r3, r4, r5]) +
      hV (keyT [11, 58, r2, r3, r4, r5]) - hV (keyB [11, 58, r2, r3, r4, r5]) + FzF zq [11, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_58 :
    ∀ r2, r2 < 64 → allowed (code3 11 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 58, r2, r3, r4, r5]) - hH (keyL [11, 58, r2, r3, r4, r5]) +
      hV (keyT [11, 58, r2, r3, r4, r5]) - hV (keyB [11, 58, r2, r3, r4, r5]) + FzF zq [11, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_58 = true := by decide +kernel
  simp only [chkB11_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 59, r2, r3, r4, r5]) - hH (keyL [11, 59, r2, r3, r4, r5]) +
      hV (keyT [11, 59, r2, r3, r4, r5]) - hV (keyB [11, 59, r2, r3, r4, r5]) + FzF zq [11, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_59 :
    ∀ r2, r2 < 64 → allowed (code3 11 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 59, r2, r3, r4, r5]) - hH (keyL [11, 59, r2, r3, r4, r5]) +
      hV (keyT [11, 59, r2, r3, r4, r5]) - hV (keyB [11, 59, r2, r3, r4, r5]) + FzF zq [11, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_59 = true := by decide +kernel
  simp only [chkB11_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 60, r2, r3, r4, r5]) - hH (keyL [11, 60, r2, r3, r4, r5]) +
      hV (keyT [11, 60, r2, r3, r4, r5]) - hV (keyB [11, 60, r2, r3, r4, r5]) + FzF zq [11, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_60 :
    ∀ r2, r2 < 64 → allowed (code3 11 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 60, r2, r3, r4, r5]) - hH (keyL [11, 60, r2, r3, r4, r5]) +
      hV (keyT [11, 60, r2, r3, r4, r5]) - hV (keyB [11, 60, r2, r3, r4, r5]) + FzF zq [11, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_60 = true := by decide +kernel
  simp only [chkB11_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 61, r2, r3, r4, r5]) - hH (keyL [11, 61, r2, r3, r4, r5]) +
      hV (keyT [11, 61, r2, r3, r4, r5]) - hV (keyB [11, 61, r2, r3, r4, r5]) + FzF zq [11, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_61 :
    ∀ r2, r2 < 64 → allowed (code3 11 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 61, r2, r3, r4, r5]) - hH (keyL [11, 61, r2, r3, r4, r5]) +
      hV (keyT [11, 61, r2, r3, r4, r5]) - hV (keyB [11, 61, r2, r3, r4, r5]) + FzF zq [11, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_61 = true := by decide +kernel
  simp only [chkB11_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 62, r2, r3, r4, r5]) - hH (keyL [11, 62, r2, r3, r4, r5]) +
      hV (keyT [11, 62, r2, r3, r4, r5]) - hV (keyB [11, 62, r2, r3, r4, r5]) + FzF zq [11, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_62 :
    ∀ r2, r2 < 64 → allowed (code3 11 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 62, r2, r3, r4, r5]) - hH (keyL [11, 62, r2, r3, r4, r5]) +
      hV (keyT [11, 62, r2, r3, r4, r5]) - hV (keyB [11, 62, r2, r3, r4, r5]) + FzF zq [11, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_62 = true := by decide +kernel
  simp only [chkB11_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB11_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 11 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [11, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 63, r2, r3, r4, r5]) - hH (keyL [11, 63, r2, r3, r4, r5]) +
      hV (keyT [11, 63, r2, r3, r4, r5]) - hV (keyB [11, 63, r2, r3, r4, r5]) + FzF zq [11, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk11_63 :
    ∀ r2, r2 < 64 → allowed (code3 11 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, 63, r2, r3, r4, r5]) - hH (keyL [11, 63, r2, r3, r4, r5]) +
      hV (keyT [11, 63, r2, r3, r4, r5]) - hV (keyB [11, 63, r2, r3, r4, r5]) + FzF zq [11, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB11_63 = true := by decide +kernel
  simp only [chkB11_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 11 satisfies the certificate inequality. -/
theorem chk11 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 11 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [11, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [11, r1, r2, r3, r4, r5]) - hH (keyL [11, r1, r2, r3, r4, r5]) +
      hV (keyT [11, r1, r2, r3, r4, r5]) - hV (keyB [11, r1, r2, r3, r4, r5]) + FzF zq [11, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk11_0
  · exact chk11_1
  · exact chk11_2
  · exact chk11_3
  · exact chk11_4
  · exact chk11_5
  · exact chk11_6
  · exact chk11_7
  · exact chk11_8
  · exact chk11_9
  · exact chk11_10
  · exact chk11_11
  · exact chk11_12
  · exact chk11_13
  · exact chk11_14
  · exact chk11_15
  · exact chk11_16
  · exact chk11_17
  · exact chk11_18
  · exact chk11_19
  · exact chk11_20
  · exact chk11_21
  · exact chk11_22
  · exact chk11_23
  · exact chk11_24
  · exact chk11_25
  · exact chk11_26
  · exact chk11_27
  · exact chk11_28
  · exact chk11_29
  · exact chk11_30
  · exact chk11_31
  · exact chk11_32
  · exact chk11_33
  · exact chk11_34
  · exact chk11_35
  · exact chk11_36
  · exact chk11_37
  · exact chk11_38
  · exact chk11_39
  · exact chk11_40
  · exact chk11_41
  · exact chk11_42
  · exact chk11_43
  · exact chk11_44
  · exact chk11_45
  · exact chk11_46
  · exact chk11_47
  · exact chk11_48
  · exact chk11_49
  · exact chk11_50
  · exact chk11_51
  · exact chk11_52
  · exact chk11_53
  · exact chk11_54
  · exact chk11_55
  · exact chk11_56
  · exact chk11_57
  · exact chk11_58
  · exact chk11_59
  · exact chk11_60
  · exact chk11_61
  · exact chk11_62
  · exact chk11_63

end ThinCoupled.Proto6
