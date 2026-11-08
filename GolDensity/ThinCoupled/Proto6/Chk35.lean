import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB35_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 0, r2, r3, r4, r5]) - hH (keyL [35, 0, r2, r3, r4, r5]) +
      hV (keyT [35, 0, r2, r3, r4, r5]) - hV (keyB [35, 0, r2, r3, r4, r5]) + FzF zq [35, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_0 :
    ∀ r2, r2 < 64 → allowed (code3 35 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 0, r2, r3, r4, r5]) - hH (keyL [35, 0, r2, r3, r4, r5]) +
      hV (keyT [35, 0, r2, r3, r4, r5]) - hV (keyB [35, 0, r2, r3, r4, r5]) + FzF zq [35, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_0 = true := by decide +kernel
  simp only [chkB35_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 1, r2, r3, r4, r5]) - hH (keyL [35, 1, r2, r3, r4, r5]) +
      hV (keyT [35, 1, r2, r3, r4, r5]) - hV (keyB [35, 1, r2, r3, r4, r5]) + FzF zq [35, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_1 :
    ∀ r2, r2 < 64 → allowed (code3 35 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 1, r2, r3, r4, r5]) - hH (keyL [35, 1, r2, r3, r4, r5]) +
      hV (keyT [35, 1, r2, r3, r4, r5]) - hV (keyB [35, 1, r2, r3, r4, r5]) + FzF zq [35, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_1 = true := by decide +kernel
  simp only [chkB35_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 2, r2, r3, r4, r5]) - hH (keyL [35, 2, r2, r3, r4, r5]) +
      hV (keyT [35, 2, r2, r3, r4, r5]) - hV (keyB [35, 2, r2, r3, r4, r5]) + FzF zq [35, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_2 :
    ∀ r2, r2 < 64 → allowed (code3 35 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 2, r2, r3, r4, r5]) - hH (keyL [35, 2, r2, r3, r4, r5]) +
      hV (keyT [35, 2, r2, r3, r4, r5]) - hV (keyB [35, 2, r2, r3, r4, r5]) + FzF zq [35, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_2 = true := by decide +kernel
  simp only [chkB35_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 3, r2, r3, r4, r5]) - hH (keyL [35, 3, r2, r3, r4, r5]) +
      hV (keyT [35, 3, r2, r3, r4, r5]) - hV (keyB [35, 3, r2, r3, r4, r5]) + FzF zq [35, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_3 :
    ∀ r2, r2 < 64 → allowed (code3 35 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 3, r2, r3, r4, r5]) - hH (keyL [35, 3, r2, r3, r4, r5]) +
      hV (keyT [35, 3, r2, r3, r4, r5]) - hV (keyB [35, 3, r2, r3, r4, r5]) + FzF zq [35, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_3 = true := by decide +kernel
  simp only [chkB35_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 4, r2, r3, r4, r5]) - hH (keyL [35, 4, r2, r3, r4, r5]) +
      hV (keyT [35, 4, r2, r3, r4, r5]) - hV (keyB [35, 4, r2, r3, r4, r5]) + FzF zq [35, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_4 :
    ∀ r2, r2 < 64 → allowed (code3 35 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 4, r2, r3, r4, r5]) - hH (keyL [35, 4, r2, r3, r4, r5]) +
      hV (keyT [35, 4, r2, r3, r4, r5]) - hV (keyB [35, 4, r2, r3, r4, r5]) + FzF zq [35, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_4 = true := by decide +kernel
  simp only [chkB35_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 5, r2, r3, r4, r5]) - hH (keyL [35, 5, r2, r3, r4, r5]) +
      hV (keyT [35, 5, r2, r3, r4, r5]) - hV (keyB [35, 5, r2, r3, r4, r5]) + FzF zq [35, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_5 :
    ∀ r2, r2 < 64 → allowed (code3 35 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 5, r2, r3, r4, r5]) - hH (keyL [35, 5, r2, r3, r4, r5]) +
      hV (keyT [35, 5, r2, r3, r4, r5]) - hV (keyB [35, 5, r2, r3, r4, r5]) + FzF zq [35, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_5 = true := by decide +kernel
  simp only [chkB35_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 6, r2, r3, r4, r5]) - hH (keyL [35, 6, r2, r3, r4, r5]) +
      hV (keyT [35, 6, r2, r3, r4, r5]) - hV (keyB [35, 6, r2, r3, r4, r5]) + FzF zq [35, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_6 :
    ∀ r2, r2 < 64 → allowed (code3 35 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 6, r2, r3, r4, r5]) - hH (keyL [35, 6, r2, r3, r4, r5]) +
      hV (keyT [35, 6, r2, r3, r4, r5]) - hV (keyB [35, 6, r2, r3, r4, r5]) + FzF zq [35, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_6 = true := by decide +kernel
  simp only [chkB35_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 7, r2, r3, r4, r5]) - hH (keyL [35, 7, r2, r3, r4, r5]) +
      hV (keyT [35, 7, r2, r3, r4, r5]) - hV (keyB [35, 7, r2, r3, r4, r5]) + FzF zq [35, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_7 :
    ∀ r2, r2 < 64 → allowed (code3 35 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 7, r2, r3, r4, r5]) - hH (keyL [35, 7, r2, r3, r4, r5]) +
      hV (keyT [35, 7, r2, r3, r4, r5]) - hV (keyB [35, 7, r2, r3, r4, r5]) + FzF zq [35, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_7 = true := by decide +kernel
  simp only [chkB35_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 8, r2, r3, r4, r5]) - hH (keyL [35, 8, r2, r3, r4, r5]) +
      hV (keyT [35, 8, r2, r3, r4, r5]) - hV (keyB [35, 8, r2, r3, r4, r5]) + FzF zq [35, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_8 :
    ∀ r2, r2 < 64 → allowed (code3 35 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 8, r2, r3, r4, r5]) - hH (keyL [35, 8, r2, r3, r4, r5]) +
      hV (keyT [35, 8, r2, r3, r4, r5]) - hV (keyB [35, 8, r2, r3, r4, r5]) + FzF zq [35, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_8 = true := by decide +kernel
  simp only [chkB35_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 9, r2, r3, r4, r5]) - hH (keyL [35, 9, r2, r3, r4, r5]) +
      hV (keyT [35, 9, r2, r3, r4, r5]) - hV (keyB [35, 9, r2, r3, r4, r5]) + FzF zq [35, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_9 :
    ∀ r2, r2 < 64 → allowed (code3 35 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 9, r2, r3, r4, r5]) - hH (keyL [35, 9, r2, r3, r4, r5]) +
      hV (keyT [35, 9, r2, r3, r4, r5]) - hV (keyB [35, 9, r2, r3, r4, r5]) + FzF zq [35, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_9 = true := by decide +kernel
  simp only [chkB35_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 10, r2, r3, r4, r5]) - hH (keyL [35, 10, r2, r3, r4, r5]) +
      hV (keyT [35, 10, r2, r3, r4, r5]) - hV (keyB [35, 10, r2, r3, r4, r5]) + FzF zq [35, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_10 :
    ∀ r2, r2 < 64 → allowed (code3 35 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 10, r2, r3, r4, r5]) - hH (keyL [35, 10, r2, r3, r4, r5]) +
      hV (keyT [35, 10, r2, r3, r4, r5]) - hV (keyB [35, 10, r2, r3, r4, r5]) + FzF zq [35, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_10 = true := by decide +kernel
  simp only [chkB35_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 11, r2, r3, r4, r5]) - hH (keyL [35, 11, r2, r3, r4, r5]) +
      hV (keyT [35, 11, r2, r3, r4, r5]) - hV (keyB [35, 11, r2, r3, r4, r5]) + FzF zq [35, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_11 :
    ∀ r2, r2 < 64 → allowed (code3 35 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 11, r2, r3, r4, r5]) - hH (keyL [35, 11, r2, r3, r4, r5]) +
      hV (keyT [35, 11, r2, r3, r4, r5]) - hV (keyB [35, 11, r2, r3, r4, r5]) + FzF zq [35, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_11 = true := by decide +kernel
  simp only [chkB35_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 12, r2, r3, r4, r5]) - hH (keyL [35, 12, r2, r3, r4, r5]) +
      hV (keyT [35, 12, r2, r3, r4, r5]) - hV (keyB [35, 12, r2, r3, r4, r5]) + FzF zq [35, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_12 :
    ∀ r2, r2 < 64 → allowed (code3 35 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 12, r2, r3, r4, r5]) - hH (keyL [35, 12, r2, r3, r4, r5]) +
      hV (keyT [35, 12, r2, r3, r4, r5]) - hV (keyB [35, 12, r2, r3, r4, r5]) + FzF zq [35, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_12 = true := by decide +kernel
  simp only [chkB35_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 13, r2, r3, r4, r5]) - hH (keyL [35, 13, r2, r3, r4, r5]) +
      hV (keyT [35, 13, r2, r3, r4, r5]) - hV (keyB [35, 13, r2, r3, r4, r5]) + FzF zq [35, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_13 :
    ∀ r2, r2 < 64 → allowed (code3 35 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 13, r2, r3, r4, r5]) - hH (keyL [35, 13, r2, r3, r4, r5]) +
      hV (keyT [35, 13, r2, r3, r4, r5]) - hV (keyB [35, 13, r2, r3, r4, r5]) + FzF zq [35, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_13 = true := by decide +kernel
  simp only [chkB35_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 14, r2, r3, r4, r5]) - hH (keyL [35, 14, r2, r3, r4, r5]) +
      hV (keyT [35, 14, r2, r3, r4, r5]) - hV (keyB [35, 14, r2, r3, r4, r5]) + FzF zq [35, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_14 :
    ∀ r2, r2 < 64 → allowed (code3 35 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 14, r2, r3, r4, r5]) - hH (keyL [35, 14, r2, r3, r4, r5]) +
      hV (keyT [35, 14, r2, r3, r4, r5]) - hV (keyB [35, 14, r2, r3, r4, r5]) + FzF zq [35, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_14 = true := by decide +kernel
  simp only [chkB35_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 15, r2, r3, r4, r5]) - hH (keyL [35, 15, r2, r3, r4, r5]) +
      hV (keyT [35, 15, r2, r3, r4, r5]) - hV (keyB [35, 15, r2, r3, r4, r5]) + FzF zq [35, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_15 :
    ∀ r2, r2 < 64 → allowed (code3 35 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 15, r2, r3, r4, r5]) - hH (keyL [35, 15, r2, r3, r4, r5]) +
      hV (keyT [35, 15, r2, r3, r4, r5]) - hV (keyB [35, 15, r2, r3, r4, r5]) + FzF zq [35, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_15 = true := by decide +kernel
  simp only [chkB35_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 16, r2, r3, r4, r5]) - hH (keyL [35, 16, r2, r3, r4, r5]) +
      hV (keyT [35, 16, r2, r3, r4, r5]) - hV (keyB [35, 16, r2, r3, r4, r5]) + FzF zq [35, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_16 :
    ∀ r2, r2 < 64 → allowed (code3 35 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 16, r2, r3, r4, r5]) - hH (keyL [35, 16, r2, r3, r4, r5]) +
      hV (keyT [35, 16, r2, r3, r4, r5]) - hV (keyB [35, 16, r2, r3, r4, r5]) + FzF zq [35, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_16 = true := by decide +kernel
  simp only [chkB35_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 17, r2, r3, r4, r5]) - hH (keyL [35, 17, r2, r3, r4, r5]) +
      hV (keyT [35, 17, r2, r3, r4, r5]) - hV (keyB [35, 17, r2, r3, r4, r5]) + FzF zq [35, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_17 :
    ∀ r2, r2 < 64 → allowed (code3 35 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 17, r2, r3, r4, r5]) - hH (keyL [35, 17, r2, r3, r4, r5]) +
      hV (keyT [35, 17, r2, r3, r4, r5]) - hV (keyB [35, 17, r2, r3, r4, r5]) + FzF zq [35, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_17 = true := by decide +kernel
  simp only [chkB35_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 18, r2, r3, r4, r5]) - hH (keyL [35, 18, r2, r3, r4, r5]) +
      hV (keyT [35, 18, r2, r3, r4, r5]) - hV (keyB [35, 18, r2, r3, r4, r5]) + FzF zq [35, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_18 :
    ∀ r2, r2 < 64 → allowed (code3 35 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 18, r2, r3, r4, r5]) - hH (keyL [35, 18, r2, r3, r4, r5]) +
      hV (keyT [35, 18, r2, r3, r4, r5]) - hV (keyB [35, 18, r2, r3, r4, r5]) + FzF zq [35, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_18 = true := by decide +kernel
  simp only [chkB35_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 19, r2, r3, r4, r5]) - hH (keyL [35, 19, r2, r3, r4, r5]) +
      hV (keyT [35, 19, r2, r3, r4, r5]) - hV (keyB [35, 19, r2, r3, r4, r5]) + FzF zq [35, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_19 :
    ∀ r2, r2 < 64 → allowed (code3 35 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 19, r2, r3, r4, r5]) - hH (keyL [35, 19, r2, r3, r4, r5]) +
      hV (keyT [35, 19, r2, r3, r4, r5]) - hV (keyB [35, 19, r2, r3, r4, r5]) + FzF zq [35, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_19 = true := by decide +kernel
  simp only [chkB35_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 20, r2, r3, r4, r5]) - hH (keyL [35, 20, r2, r3, r4, r5]) +
      hV (keyT [35, 20, r2, r3, r4, r5]) - hV (keyB [35, 20, r2, r3, r4, r5]) + FzF zq [35, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_20 :
    ∀ r2, r2 < 64 → allowed (code3 35 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 20, r2, r3, r4, r5]) - hH (keyL [35, 20, r2, r3, r4, r5]) +
      hV (keyT [35, 20, r2, r3, r4, r5]) - hV (keyB [35, 20, r2, r3, r4, r5]) + FzF zq [35, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_20 = true := by decide +kernel
  simp only [chkB35_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 21, r2, r3, r4, r5]) - hH (keyL [35, 21, r2, r3, r4, r5]) +
      hV (keyT [35, 21, r2, r3, r4, r5]) - hV (keyB [35, 21, r2, r3, r4, r5]) + FzF zq [35, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_21 :
    ∀ r2, r2 < 64 → allowed (code3 35 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 21, r2, r3, r4, r5]) - hH (keyL [35, 21, r2, r3, r4, r5]) +
      hV (keyT [35, 21, r2, r3, r4, r5]) - hV (keyB [35, 21, r2, r3, r4, r5]) + FzF zq [35, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_21 = true := by decide +kernel
  simp only [chkB35_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 22, r2, r3, r4, r5]) - hH (keyL [35, 22, r2, r3, r4, r5]) +
      hV (keyT [35, 22, r2, r3, r4, r5]) - hV (keyB [35, 22, r2, r3, r4, r5]) + FzF zq [35, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_22 :
    ∀ r2, r2 < 64 → allowed (code3 35 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 22, r2, r3, r4, r5]) - hH (keyL [35, 22, r2, r3, r4, r5]) +
      hV (keyT [35, 22, r2, r3, r4, r5]) - hV (keyB [35, 22, r2, r3, r4, r5]) + FzF zq [35, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_22 = true := by decide +kernel
  simp only [chkB35_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 23, r2, r3, r4, r5]) - hH (keyL [35, 23, r2, r3, r4, r5]) +
      hV (keyT [35, 23, r2, r3, r4, r5]) - hV (keyB [35, 23, r2, r3, r4, r5]) + FzF zq [35, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_23 :
    ∀ r2, r2 < 64 → allowed (code3 35 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 23, r2, r3, r4, r5]) - hH (keyL [35, 23, r2, r3, r4, r5]) +
      hV (keyT [35, 23, r2, r3, r4, r5]) - hV (keyB [35, 23, r2, r3, r4, r5]) + FzF zq [35, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_23 = true := by decide +kernel
  simp only [chkB35_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 24, r2, r3, r4, r5]) - hH (keyL [35, 24, r2, r3, r4, r5]) +
      hV (keyT [35, 24, r2, r3, r4, r5]) - hV (keyB [35, 24, r2, r3, r4, r5]) + FzF zq [35, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_24 :
    ∀ r2, r2 < 64 → allowed (code3 35 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 24, r2, r3, r4, r5]) - hH (keyL [35, 24, r2, r3, r4, r5]) +
      hV (keyT [35, 24, r2, r3, r4, r5]) - hV (keyB [35, 24, r2, r3, r4, r5]) + FzF zq [35, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_24 = true := by decide +kernel
  simp only [chkB35_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 25, r2, r3, r4, r5]) - hH (keyL [35, 25, r2, r3, r4, r5]) +
      hV (keyT [35, 25, r2, r3, r4, r5]) - hV (keyB [35, 25, r2, r3, r4, r5]) + FzF zq [35, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_25 :
    ∀ r2, r2 < 64 → allowed (code3 35 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 25, r2, r3, r4, r5]) - hH (keyL [35, 25, r2, r3, r4, r5]) +
      hV (keyT [35, 25, r2, r3, r4, r5]) - hV (keyB [35, 25, r2, r3, r4, r5]) + FzF zq [35, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_25 = true := by decide +kernel
  simp only [chkB35_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 26, r2, r3, r4, r5]) - hH (keyL [35, 26, r2, r3, r4, r5]) +
      hV (keyT [35, 26, r2, r3, r4, r5]) - hV (keyB [35, 26, r2, r3, r4, r5]) + FzF zq [35, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_26 :
    ∀ r2, r2 < 64 → allowed (code3 35 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 26, r2, r3, r4, r5]) - hH (keyL [35, 26, r2, r3, r4, r5]) +
      hV (keyT [35, 26, r2, r3, r4, r5]) - hV (keyB [35, 26, r2, r3, r4, r5]) + FzF zq [35, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_26 = true := by decide +kernel
  simp only [chkB35_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 27, r2, r3, r4, r5]) - hH (keyL [35, 27, r2, r3, r4, r5]) +
      hV (keyT [35, 27, r2, r3, r4, r5]) - hV (keyB [35, 27, r2, r3, r4, r5]) + FzF zq [35, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_27 :
    ∀ r2, r2 < 64 → allowed (code3 35 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 27, r2, r3, r4, r5]) - hH (keyL [35, 27, r2, r3, r4, r5]) +
      hV (keyT [35, 27, r2, r3, r4, r5]) - hV (keyB [35, 27, r2, r3, r4, r5]) + FzF zq [35, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_27 = true := by decide +kernel
  simp only [chkB35_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 28, r2, r3, r4, r5]) - hH (keyL [35, 28, r2, r3, r4, r5]) +
      hV (keyT [35, 28, r2, r3, r4, r5]) - hV (keyB [35, 28, r2, r3, r4, r5]) + FzF zq [35, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_28 :
    ∀ r2, r2 < 64 → allowed (code3 35 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 28, r2, r3, r4, r5]) - hH (keyL [35, 28, r2, r3, r4, r5]) +
      hV (keyT [35, 28, r2, r3, r4, r5]) - hV (keyB [35, 28, r2, r3, r4, r5]) + FzF zq [35, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_28 = true := by decide +kernel
  simp only [chkB35_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 29, r2, r3, r4, r5]) - hH (keyL [35, 29, r2, r3, r4, r5]) +
      hV (keyT [35, 29, r2, r3, r4, r5]) - hV (keyB [35, 29, r2, r3, r4, r5]) + FzF zq [35, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_29 :
    ∀ r2, r2 < 64 → allowed (code3 35 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 29, r2, r3, r4, r5]) - hH (keyL [35, 29, r2, r3, r4, r5]) +
      hV (keyT [35, 29, r2, r3, r4, r5]) - hV (keyB [35, 29, r2, r3, r4, r5]) + FzF zq [35, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_29 = true := by decide +kernel
  simp only [chkB35_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 30, r2, r3, r4, r5]) - hH (keyL [35, 30, r2, r3, r4, r5]) +
      hV (keyT [35, 30, r2, r3, r4, r5]) - hV (keyB [35, 30, r2, r3, r4, r5]) + FzF zq [35, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_30 :
    ∀ r2, r2 < 64 → allowed (code3 35 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 30, r2, r3, r4, r5]) - hH (keyL [35, 30, r2, r3, r4, r5]) +
      hV (keyT [35, 30, r2, r3, r4, r5]) - hV (keyB [35, 30, r2, r3, r4, r5]) + FzF zq [35, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_30 = true := by decide +kernel
  simp only [chkB35_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 31, r2, r3, r4, r5]) - hH (keyL [35, 31, r2, r3, r4, r5]) +
      hV (keyT [35, 31, r2, r3, r4, r5]) - hV (keyB [35, 31, r2, r3, r4, r5]) + FzF zq [35, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_31 :
    ∀ r2, r2 < 64 → allowed (code3 35 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 31, r2, r3, r4, r5]) - hH (keyL [35, 31, r2, r3, r4, r5]) +
      hV (keyT [35, 31, r2, r3, r4, r5]) - hV (keyB [35, 31, r2, r3, r4, r5]) + FzF zq [35, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_31 = true := by decide +kernel
  simp only [chkB35_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 32, r2, r3, r4, r5]) - hH (keyL [35, 32, r2, r3, r4, r5]) +
      hV (keyT [35, 32, r2, r3, r4, r5]) - hV (keyB [35, 32, r2, r3, r4, r5]) + FzF zq [35, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_32 :
    ∀ r2, r2 < 64 → allowed (code3 35 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 32, r2, r3, r4, r5]) - hH (keyL [35, 32, r2, r3, r4, r5]) +
      hV (keyT [35, 32, r2, r3, r4, r5]) - hV (keyB [35, 32, r2, r3, r4, r5]) + FzF zq [35, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_32 = true := by decide +kernel
  simp only [chkB35_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 33, r2, r3, r4, r5]) - hH (keyL [35, 33, r2, r3, r4, r5]) +
      hV (keyT [35, 33, r2, r3, r4, r5]) - hV (keyB [35, 33, r2, r3, r4, r5]) + FzF zq [35, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_33 :
    ∀ r2, r2 < 64 → allowed (code3 35 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 33, r2, r3, r4, r5]) - hH (keyL [35, 33, r2, r3, r4, r5]) +
      hV (keyT [35, 33, r2, r3, r4, r5]) - hV (keyB [35, 33, r2, r3, r4, r5]) + FzF zq [35, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_33 = true := by decide +kernel
  simp only [chkB35_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 34, r2, r3, r4, r5]) - hH (keyL [35, 34, r2, r3, r4, r5]) +
      hV (keyT [35, 34, r2, r3, r4, r5]) - hV (keyB [35, 34, r2, r3, r4, r5]) + FzF zq [35, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_34 :
    ∀ r2, r2 < 64 → allowed (code3 35 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 34, r2, r3, r4, r5]) - hH (keyL [35, 34, r2, r3, r4, r5]) +
      hV (keyT [35, 34, r2, r3, r4, r5]) - hV (keyB [35, 34, r2, r3, r4, r5]) + FzF zq [35, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_34 = true := by decide +kernel
  simp only [chkB35_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 35, r2, r3, r4, r5]) - hH (keyL [35, 35, r2, r3, r4, r5]) +
      hV (keyT [35, 35, r2, r3, r4, r5]) - hV (keyB [35, 35, r2, r3, r4, r5]) + FzF zq [35, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_35 :
    ∀ r2, r2 < 64 → allowed (code3 35 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 35, r2, r3, r4, r5]) - hH (keyL [35, 35, r2, r3, r4, r5]) +
      hV (keyT [35, 35, r2, r3, r4, r5]) - hV (keyB [35, 35, r2, r3, r4, r5]) + FzF zq [35, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_35 = true := by decide +kernel
  simp only [chkB35_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 36, r2, r3, r4, r5]) - hH (keyL [35, 36, r2, r3, r4, r5]) +
      hV (keyT [35, 36, r2, r3, r4, r5]) - hV (keyB [35, 36, r2, r3, r4, r5]) + FzF zq [35, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_36 :
    ∀ r2, r2 < 64 → allowed (code3 35 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 36, r2, r3, r4, r5]) - hH (keyL [35, 36, r2, r3, r4, r5]) +
      hV (keyT [35, 36, r2, r3, r4, r5]) - hV (keyB [35, 36, r2, r3, r4, r5]) + FzF zq [35, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_36 = true := by decide +kernel
  simp only [chkB35_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 37, r2, r3, r4, r5]) - hH (keyL [35, 37, r2, r3, r4, r5]) +
      hV (keyT [35, 37, r2, r3, r4, r5]) - hV (keyB [35, 37, r2, r3, r4, r5]) + FzF zq [35, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_37 :
    ∀ r2, r2 < 64 → allowed (code3 35 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 37, r2, r3, r4, r5]) - hH (keyL [35, 37, r2, r3, r4, r5]) +
      hV (keyT [35, 37, r2, r3, r4, r5]) - hV (keyB [35, 37, r2, r3, r4, r5]) + FzF zq [35, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_37 = true := by decide +kernel
  simp only [chkB35_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 38, r2, r3, r4, r5]) - hH (keyL [35, 38, r2, r3, r4, r5]) +
      hV (keyT [35, 38, r2, r3, r4, r5]) - hV (keyB [35, 38, r2, r3, r4, r5]) + FzF zq [35, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_38 :
    ∀ r2, r2 < 64 → allowed (code3 35 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 38, r2, r3, r4, r5]) - hH (keyL [35, 38, r2, r3, r4, r5]) +
      hV (keyT [35, 38, r2, r3, r4, r5]) - hV (keyB [35, 38, r2, r3, r4, r5]) + FzF zq [35, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_38 = true := by decide +kernel
  simp only [chkB35_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 39, r2, r3, r4, r5]) - hH (keyL [35, 39, r2, r3, r4, r5]) +
      hV (keyT [35, 39, r2, r3, r4, r5]) - hV (keyB [35, 39, r2, r3, r4, r5]) + FzF zq [35, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_39 :
    ∀ r2, r2 < 64 → allowed (code3 35 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 39, r2, r3, r4, r5]) - hH (keyL [35, 39, r2, r3, r4, r5]) +
      hV (keyT [35, 39, r2, r3, r4, r5]) - hV (keyB [35, 39, r2, r3, r4, r5]) + FzF zq [35, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_39 = true := by decide +kernel
  simp only [chkB35_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 40, r2, r3, r4, r5]) - hH (keyL [35, 40, r2, r3, r4, r5]) +
      hV (keyT [35, 40, r2, r3, r4, r5]) - hV (keyB [35, 40, r2, r3, r4, r5]) + FzF zq [35, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_40 :
    ∀ r2, r2 < 64 → allowed (code3 35 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 40, r2, r3, r4, r5]) - hH (keyL [35, 40, r2, r3, r4, r5]) +
      hV (keyT [35, 40, r2, r3, r4, r5]) - hV (keyB [35, 40, r2, r3, r4, r5]) + FzF zq [35, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_40 = true := by decide +kernel
  simp only [chkB35_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 41, r2, r3, r4, r5]) - hH (keyL [35, 41, r2, r3, r4, r5]) +
      hV (keyT [35, 41, r2, r3, r4, r5]) - hV (keyB [35, 41, r2, r3, r4, r5]) + FzF zq [35, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_41 :
    ∀ r2, r2 < 64 → allowed (code3 35 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 41, r2, r3, r4, r5]) - hH (keyL [35, 41, r2, r3, r4, r5]) +
      hV (keyT [35, 41, r2, r3, r4, r5]) - hV (keyB [35, 41, r2, r3, r4, r5]) + FzF zq [35, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_41 = true := by decide +kernel
  simp only [chkB35_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 42, r2, r3, r4, r5]) - hH (keyL [35, 42, r2, r3, r4, r5]) +
      hV (keyT [35, 42, r2, r3, r4, r5]) - hV (keyB [35, 42, r2, r3, r4, r5]) + FzF zq [35, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_42 :
    ∀ r2, r2 < 64 → allowed (code3 35 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 42, r2, r3, r4, r5]) - hH (keyL [35, 42, r2, r3, r4, r5]) +
      hV (keyT [35, 42, r2, r3, r4, r5]) - hV (keyB [35, 42, r2, r3, r4, r5]) + FzF zq [35, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_42 = true := by decide +kernel
  simp only [chkB35_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 43, r2, r3, r4, r5]) - hH (keyL [35, 43, r2, r3, r4, r5]) +
      hV (keyT [35, 43, r2, r3, r4, r5]) - hV (keyB [35, 43, r2, r3, r4, r5]) + FzF zq [35, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_43 :
    ∀ r2, r2 < 64 → allowed (code3 35 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 43, r2, r3, r4, r5]) - hH (keyL [35, 43, r2, r3, r4, r5]) +
      hV (keyT [35, 43, r2, r3, r4, r5]) - hV (keyB [35, 43, r2, r3, r4, r5]) + FzF zq [35, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_43 = true := by decide +kernel
  simp only [chkB35_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 44, r2, r3, r4, r5]) - hH (keyL [35, 44, r2, r3, r4, r5]) +
      hV (keyT [35, 44, r2, r3, r4, r5]) - hV (keyB [35, 44, r2, r3, r4, r5]) + FzF zq [35, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_44 :
    ∀ r2, r2 < 64 → allowed (code3 35 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 44, r2, r3, r4, r5]) - hH (keyL [35, 44, r2, r3, r4, r5]) +
      hV (keyT [35, 44, r2, r3, r4, r5]) - hV (keyB [35, 44, r2, r3, r4, r5]) + FzF zq [35, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_44 = true := by decide +kernel
  simp only [chkB35_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 45, r2, r3, r4, r5]) - hH (keyL [35, 45, r2, r3, r4, r5]) +
      hV (keyT [35, 45, r2, r3, r4, r5]) - hV (keyB [35, 45, r2, r3, r4, r5]) + FzF zq [35, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_45 :
    ∀ r2, r2 < 64 → allowed (code3 35 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 45, r2, r3, r4, r5]) - hH (keyL [35, 45, r2, r3, r4, r5]) +
      hV (keyT [35, 45, r2, r3, r4, r5]) - hV (keyB [35, 45, r2, r3, r4, r5]) + FzF zq [35, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_45 = true := by decide +kernel
  simp only [chkB35_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 46, r2, r3, r4, r5]) - hH (keyL [35, 46, r2, r3, r4, r5]) +
      hV (keyT [35, 46, r2, r3, r4, r5]) - hV (keyB [35, 46, r2, r3, r4, r5]) + FzF zq [35, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_46 :
    ∀ r2, r2 < 64 → allowed (code3 35 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 46, r2, r3, r4, r5]) - hH (keyL [35, 46, r2, r3, r4, r5]) +
      hV (keyT [35, 46, r2, r3, r4, r5]) - hV (keyB [35, 46, r2, r3, r4, r5]) + FzF zq [35, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_46 = true := by decide +kernel
  simp only [chkB35_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 47, r2, r3, r4, r5]) - hH (keyL [35, 47, r2, r3, r4, r5]) +
      hV (keyT [35, 47, r2, r3, r4, r5]) - hV (keyB [35, 47, r2, r3, r4, r5]) + FzF zq [35, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_47 :
    ∀ r2, r2 < 64 → allowed (code3 35 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 47, r2, r3, r4, r5]) - hH (keyL [35, 47, r2, r3, r4, r5]) +
      hV (keyT [35, 47, r2, r3, r4, r5]) - hV (keyB [35, 47, r2, r3, r4, r5]) + FzF zq [35, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_47 = true := by decide +kernel
  simp only [chkB35_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 48, r2, r3, r4, r5]) - hH (keyL [35, 48, r2, r3, r4, r5]) +
      hV (keyT [35, 48, r2, r3, r4, r5]) - hV (keyB [35, 48, r2, r3, r4, r5]) + FzF zq [35, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_48 :
    ∀ r2, r2 < 64 → allowed (code3 35 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 48, r2, r3, r4, r5]) - hH (keyL [35, 48, r2, r3, r4, r5]) +
      hV (keyT [35, 48, r2, r3, r4, r5]) - hV (keyB [35, 48, r2, r3, r4, r5]) + FzF zq [35, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_48 = true := by decide +kernel
  simp only [chkB35_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 49, r2, r3, r4, r5]) - hH (keyL [35, 49, r2, r3, r4, r5]) +
      hV (keyT [35, 49, r2, r3, r4, r5]) - hV (keyB [35, 49, r2, r3, r4, r5]) + FzF zq [35, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_49 :
    ∀ r2, r2 < 64 → allowed (code3 35 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 49, r2, r3, r4, r5]) - hH (keyL [35, 49, r2, r3, r4, r5]) +
      hV (keyT [35, 49, r2, r3, r4, r5]) - hV (keyB [35, 49, r2, r3, r4, r5]) + FzF zq [35, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_49 = true := by decide +kernel
  simp only [chkB35_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 50, r2, r3, r4, r5]) - hH (keyL [35, 50, r2, r3, r4, r5]) +
      hV (keyT [35, 50, r2, r3, r4, r5]) - hV (keyB [35, 50, r2, r3, r4, r5]) + FzF zq [35, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_50 :
    ∀ r2, r2 < 64 → allowed (code3 35 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 50, r2, r3, r4, r5]) - hH (keyL [35, 50, r2, r3, r4, r5]) +
      hV (keyT [35, 50, r2, r3, r4, r5]) - hV (keyB [35, 50, r2, r3, r4, r5]) + FzF zq [35, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_50 = true := by decide +kernel
  simp only [chkB35_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 51, r2, r3, r4, r5]) - hH (keyL [35, 51, r2, r3, r4, r5]) +
      hV (keyT [35, 51, r2, r3, r4, r5]) - hV (keyB [35, 51, r2, r3, r4, r5]) + FzF zq [35, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_51 :
    ∀ r2, r2 < 64 → allowed (code3 35 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 51, r2, r3, r4, r5]) - hH (keyL [35, 51, r2, r3, r4, r5]) +
      hV (keyT [35, 51, r2, r3, r4, r5]) - hV (keyB [35, 51, r2, r3, r4, r5]) + FzF zq [35, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_51 = true := by decide +kernel
  simp only [chkB35_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 52, r2, r3, r4, r5]) - hH (keyL [35, 52, r2, r3, r4, r5]) +
      hV (keyT [35, 52, r2, r3, r4, r5]) - hV (keyB [35, 52, r2, r3, r4, r5]) + FzF zq [35, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_52 :
    ∀ r2, r2 < 64 → allowed (code3 35 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 52, r2, r3, r4, r5]) - hH (keyL [35, 52, r2, r3, r4, r5]) +
      hV (keyT [35, 52, r2, r3, r4, r5]) - hV (keyB [35, 52, r2, r3, r4, r5]) + FzF zq [35, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_52 = true := by decide +kernel
  simp only [chkB35_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 53, r2, r3, r4, r5]) - hH (keyL [35, 53, r2, r3, r4, r5]) +
      hV (keyT [35, 53, r2, r3, r4, r5]) - hV (keyB [35, 53, r2, r3, r4, r5]) + FzF zq [35, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_53 :
    ∀ r2, r2 < 64 → allowed (code3 35 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 53, r2, r3, r4, r5]) - hH (keyL [35, 53, r2, r3, r4, r5]) +
      hV (keyT [35, 53, r2, r3, r4, r5]) - hV (keyB [35, 53, r2, r3, r4, r5]) + FzF zq [35, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_53 = true := by decide +kernel
  simp only [chkB35_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 54, r2, r3, r4, r5]) - hH (keyL [35, 54, r2, r3, r4, r5]) +
      hV (keyT [35, 54, r2, r3, r4, r5]) - hV (keyB [35, 54, r2, r3, r4, r5]) + FzF zq [35, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_54 :
    ∀ r2, r2 < 64 → allowed (code3 35 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 54, r2, r3, r4, r5]) - hH (keyL [35, 54, r2, r3, r4, r5]) +
      hV (keyT [35, 54, r2, r3, r4, r5]) - hV (keyB [35, 54, r2, r3, r4, r5]) + FzF zq [35, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_54 = true := by decide +kernel
  simp only [chkB35_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 55, r2, r3, r4, r5]) - hH (keyL [35, 55, r2, r3, r4, r5]) +
      hV (keyT [35, 55, r2, r3, r4, r5]) - hV (keyB [35, 55, r2, r3, r4, r5]) + FzF zq [35, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_55 :
    ∀ r2, r2 < 64 → allowed (code3 35 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 55, r2, r3, r4, r5]) - hH (keyL [35, 55, r2, r3, r4, r5]) +
      hV (keyT [35, 55, r2, r3, r4, r5]) - hV (keyB [35, 55, r2, r3, r4, r5]) + FzF zq [35, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_55 = true := by decide +kernel
  simp only [chkB35_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 56, r2, r3, r4, r5]) - hH (keyL [35, 56, r2, r3, r4, r5]) +
      hV (keyT [35, 56, r2, r3, r4, r5]) - hV (keyB [35, 56, r2, r3, r4, r5]) + FzF zq [35, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_56 :
    ∀ r2, r2 < 64 → allowed (code3 35 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 56, r2, r3, r4, r5]) - hH (keyL [35, 56, r2, r3, r4, r5]) +
      hV (keyT [35, 56, r2, r3, r4, r5]) - hV (keyB [35, 56, r2, r3, r4, r5]) + FzF zq [35, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_56 = true := by decide +kernel
  simp only [chkB35_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 57, r2, r3, r4, r5]) - hH (keyL [35, 57, r2, r3, r4, r5]) +
      hV (keyT [35, 57, r2, r3, r4, r5]) - hV (keyB [35, 57, r2, r3, r4, r5]) + FzF zq [35, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_57 :
    ∀ r2, r2 < 64 → allowed (code3 35 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 57, r2, r3, r4, r5]) - hH (keyL [35, 57, r2, r3, r4, r5]) +
      hV (keyT [35, 57, r2, r3, r4, r5]) - hV (keyB [35, 57, r2, r3, r4, r5]) + FzF zq [35, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_57 = true := by decide +kernel
  simp only [chkB35_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 58, r2, r3, r4, r5]) - hH (keyL [35, 58, r2, r3, r4, r5]) +
      hV (keyT [35, 58, r2, r3, r4, r5]) - hV (keyB [35, 58, r2, r3, r4, r5]) + FzF zq [35, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_58 :
    ∀ r2, r2 < 64 → allowed (code3 35 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 58, r2, r3, r4, r5]) - hH (keyL [35, 58, r2, r3, r4, r5]) +
      hV (keyT [35, 58, r2, r3, r4, r5]) - hV (keyB [35, 58, r2, r3, r4, r5]) + FzF zq [35, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_58 = true := by decide +kernel
  simp only [chkB35_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 59, r2, r3, r4, r5]) - hH (keyL [35, 59, r2, r3, r4, r5]) +
      hV (keyT [35, 59, r2, r3, r4, r5]) - hV (keyB [35, 59, r2, r3, r4, r5]) + FzF zq [35, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_59 :
    ∀ r2, r2 < 64 → allowed (code3 35 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 59, r2, r3, r4, r5]) - hH (keyL [35, 59, r2, r3, r4, r5]) +
      hV (keyT [35, 59, r2, r3, r4, r5]) - hV (keyB [35, 59, r2, r3, r4, r5]) + FzF zq [35, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_59 = true := by decide +kernel
  simp only [chkB35_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 60, r2, r3, r4, r5]) - hH (keyL [35, 60, r2, r3, r4, r5]) +
      hV (keyT [35, 60, r2, r3, r4, r5]) - hV (keyB [35, 60, r2, r3, r4, r5]) + FzF zq [35, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_60 :
    ∀ r2, r2 < 64 → allowed (code3 35 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 60, r2, r3, r4, r5]) - hH (keyL [35, 60, r2, r3, r4, r5]) +
      hV (keyT [35, 60, r2, r3, r4, r5]) - hV (keyB [35, 60, r2, r3, r4, r5]) + FzF zq [35, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_60 = true := by decide +kernel
  simp only [chkB35_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 61, r2, r3, r4, r5]) - hH (keyL [35, 61, r2, r3, r4, r5]) +
      hV (keyT [35, 61, r2, r3, r4, r5]) - hV (keyB [35, 61, r2, r3, r4, r5]) + FzF zq [35, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_61 :
    ∀ r2, r2 < 64 → allowed (code3 35 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 61, r2, r3, r4, r5]) - hH (keyL [35, 61, r2, r3, r4, r5]) +
      hV (keyT [35, 61, r2, r3, r4, r5]) - hV (keyB [35, 61, r2, r3, r4, r5]) + FzF zq [35, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_61 = true := by decide +kernel
  simp only [chkB35_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 62, r2, r3, r4, r5]) - hH (keyL [35, 62, r2, r3, r4, r5]) +
      hV (keyT [35, 62, r2, r3, r4, r5]) - hV (keyB [35, 62, r2, r3, r4, r5]) + FzF zq [35, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_62 :
    ∀ r2, r2 < 64 → allowed (code3 35 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 62, r2, r3, r4, r5]) - hH (keyL [35, 62, r2, r3, r4, r5]) +
      hV (keyT [35, 62, r2, r3, r4, r5]) - hV (keyB [35, 62, r2, r3, r4, r5]) + FzF zq [35, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_62 = true := by decide +kernel
  simp only [chkB35_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB35_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 35 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [35, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 63, r2, r3, r4, r5]) - hH (keyL [35, 63, r2, r3, r4, r5]) +
      hV (keyT [35, 63, r2, r3, r4, r5]) - hV (keyB [35, 63, r2, r3, r4, r5]) + FzF zq [35, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk35_63 :
    ∀ r2, r2 < 64 → allowed (code3 35 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, 63, r2, r3, r4, r5]) - hH (keyL [35, 63, r2, r3, r4, r5]) +
      hV (keyT [35, 63, r2, r3, r4, r5]) - hV (keyB [35, 63, r2, r3, r4, r5]) + FzF zq [35, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB35_63 = true := by decide +kernel
  simp only [chkB35_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 35 satisfies the certificate inequality. -/
theorem chk35 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 35 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [35, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [35, r1, r2, r3, r4, r5]) - hH (keyL [35, r1, r2, r3, r4, r5]) +
      hV (keyT [35, r1, r2, r3, r4, r5]) - hV (keyB [35, r1, r2, r3, r4, r5]) + FzF zq [35, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk35_0
  · exact chk35_1
  · exact chk35_2
  · exact chk35_3
  · exact chk35_4
  · exact chk35_5
  · exact chk35_6
  · exact chk35_7
  · exact chk35_8
  · exact chk35_9
  · exact chk35_10
  · exact chk35_11
  · exact chk35_12
  · exact chk35_13
  · exact chk35_14
  · exact chk35_15
  · exact chk35_16
  · exact chk35_17
  · exact chk35_18
  · exact chk35_19
  · exact chk35_20
  · exact chk35_21
  · exact chk35_22
  · exact chk35_23
  · exact chk35_24
  · exact chk35_25
  · exact chk35_26
  · exact chk35_27
  · exact chk35_28
  · exact chk35_29
  · exact chk35_30
  · exact chk35_31
  · exact chk35_32
  · exact chk35_33
  · exact chk35_34
  · exact chk35_35
  · exact chk35_36
  · exact chk35_37
  · exact chk35_38
  · exact chk35_39
  · exact chk35_40
  · exact chk35_41
  · exact chk35_42
  · exact chk35_43
  · exact chk35_44
  · exact chk35_45
  · exact chk35_46
  · exact chk35_47
  · exact chk35_48
  · exact chk35_49
  · exact chk35_50
  · exact chk35_51
  · exact chk35_52
  · exact chk35_53
  · exact chk35_54
  · exact chk35_55
  · exact chk35_56
  · exact chk35_57
  · exact chk35_58
  · exact chk35_59
  · exact chk35_60
  · exact chk35_61
  · exact chk35_62
  · exact chk35_63

end ThinCoupled.Proto6
