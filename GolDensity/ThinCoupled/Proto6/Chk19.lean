import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB19_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 0, r2, r3, r4, r5]) - hH (keyL [19, 0, r2, r3, r4, r5]) +
      hV (keyT [19, 0, r2, r3, r4, r5]) - hV (keyB [19, 0, r2, r3, r4, r5]) + FzF zq [19, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_0 :
    ∀ r2, r2 < 64 → allowed (code3 19 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 0, r2, r3, r4, r5]) - hH (keyL [19, 0, r2, r3, r4, r5]) +
      hV (keyT [19, 0, r2, r3, r4, r5]) - hV (keyB [19, 0, r2, r3, r4, r5]) + FzF zq [19, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_0 = true := by decide +kernel
  simp only [chkB19_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 1, r2, r3, r4, r5]) - hH (keyL [19, 1, r2, r3, r4, r5]) +
      hV (keyT [19, 1, r2, r3, r4, r5]) - hV (keyB [19, 1, r2, r3, r4, r5]) + FzF zq [19, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_1 :
    ∀ r2, r2 < 64 → allowed (code3 19 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 1, r2, r3, r4, r5]) - hH (keyL [19, 1, r2, r3, r4, r5]) +
      hV (keyT [19, 1, r2, r3, r4, r5]) - hV (keyB [19, 1, r2, r3, r4, r5]) + FzF zq [19, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_1 = true := by decide +kernel
  simp only [chkB19_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 2, r2, r3, r4, r5]) - hH (keyL [19, 2, r2, r3, r4, r5]) +
      hV (keyT [19, 2, r2, r3, r4, r5]) - hV (keyB [19, 2, r2, r3, r4, r5]) + FzF zq [19, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_2 :
    ∀ r2, r2 < 64 → allowed (code3 19 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 2, r2, r3, r4, r5]) - hH (keyL [19, 2, r2, r3, r4, r5]) +
      hV (keyT [19, 2, r2, r3, r4, r5]) - hV (keyB [19, 2, r2, r3, r4, r5]) + FzF zq [19, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_2 = true := by decide +kernel
  simp only [chkB19_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 3, r2, r3, r4, r5]) - hH (keyL [19, 3, r2, r3, r4, r5]) +
      hV (keyT [19, 3, r2, r3, r4, r5]) - hV (keyB [19, 3, r2, r3, r4, r5]) + FzF zq [19, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_3 :
    ∀ r2, r2 < 64 → allowed (code3 19 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 3, r2, r3, r4, r5]) - hH (keyL [19, 3, r2, r3, r4, r5]) +
      hV (keyT [19, 3, r2, r3, r4, r5]) - hV (keyB [19, 3, r2, r3, r4, r5]) + FzF zq [19, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_3 = true := by decide +kernel
  simp only [chkB19_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 4, r2, r3, r4, r5]) - hH (keyL [19, 4, r2, r3, r4, r5]) +
      hV (keyT [19, 4, r2, r3, r4, r5]) - hV (keyB [19, 4, r2, r3, r4, r5]) + FzF zq [19, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_4 :
    ∀ r2, r2 < 64 → allowed (code3 19 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 4, r2, r3, r4, r5]) - hH (keyL [19, 4, r2, r3, r4, r5]) +
      hV (keyT [19, 4, r2, r3, r4, r5]) - hV (keyB [19, 4, r2, r3, r4, r5]) + FzF zq [19, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_4 = true := by decide +kernel
  simp only [chkB19_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 5, r2, r3, r4, r5]) - hH (keyL [19, 5, r2, r3, r4, r5]) +
      hV (keyT [19, 5, r2, r3, r4, r5]) - hV (keyB [19, 5, r2, r3, r4, r5]) + FzF zq [19, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_5 :
    ∀ r2, r2 < 64 → allowed (code3 19 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 5, r2, r3, r4, r5]) - hH (keyL [19, 5, r2, r3, r4, r5]) +
      hV (keyT [19, 5, r2, r3, r4, r5]) - hV (keyB [19, 5, r2, r3, r4, r5]) + FzF zq [19, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_5 = true := by decide +kernel
  simp only [chkB19_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 6, r2, r3, r4, r5]) - hH (keyL [19, 6, r2, r3, r4, r5]) +
      hV (keyT [19, 6, r2, r3, r4, r5]) - hV (keyB [19, 6, r2, r3, r4, r5]) + FzF zq [19, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_6 :
    ∀ r2, r2 < 64 → allowed (code3 19 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 6, r2, r3, r4, r5]) - hH (keyL [19, 6, r2, r3, r4, r5]) +
      hV (keyT [19, 6, r2, r3, r4, r5]) - hV (keyB [19, 6, r2, r3, r4, r5]) + FzF zq [19, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_6 = true := by decide +kernel
  simp only [chkB19_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 7, r2, r3, r4, r5]) - hH (keyL [19, 7, r2, r3, r4, r5]) +
      hV (keyT [19, 7, r2, r3, r4, r5]) - hV (keyB [19, 7, r2, r3, r4, r5]) + FzF zq [19, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_7 :
    ∀ r2, r2 < 64 → allowed (code3 19 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 7, r2, r3, r4, r5]) - hH (keyL [19, 7, r2, r3, r4, r5]) +
      hV (keyT [19, 7, r2, r3, r4, r5]) - hV (keyB [19, 7, r2, r3, r4, r5]) + FzF zq [19, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_7 = true := by decide +kernel
  simp only [chkB19_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 8, r2, r3, r4, r5]) - hH (keyL [19, 8, r2, r3, r4, r5]) +
      hV (keyT [19, 8, r2, r3, r4, r5]) - hV (keyB [19, 8, r2, r3, r4, r5]) + FzF zq [19, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_8 :
    ∀ r2, r2 < 64 → allowed (code3 19 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 8, r2, r3, r4, r5]) - hH (keyL [19, 8, r2, r3, r4, r5]) +
      hV (keyT [19, 8, r2, r3, r4, r5]) - hV (keyB [19, 8, r2, r3, r4, r5]) + FzF zq [19, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_8 = true := by decide +kernel
  simp only [chkB19_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 9, r2, r3, r4, r5]) - hH (keyL [19, 9, r2, r3, r4, r5]) +
      hV (keyT [19, 9, r2, r3, r4, r5]) - hV (keyB [19, 9, r2, r3, r4, r5]) + FzF zq [19, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_9 :
    ∀ r2, r2 < 64 → allowed (code3 19 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 9, r2, r3, r4, r5]) - hH (keyL [19, 9, r2, r3, r4, r5]) +
      hV (keyT [19, 9, r2, r3, r4, r5]) - hV (keyB [19, 9, r2, r3, r4, r5]) + FzF zq [19, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_9 = true := by decide +kernel
  simp only [chkB19_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 10, r2, r3, r4, r5]) - hH (keyL [19, 10, r2, r3, r4, r5]) +
      hV (keyT [19, 10, r2, r3, r4, r5]) - hV (keyB [19, 10, r2, r3, r4, r5]) + FzF zq [19, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_10 :
    ∀ r2, r2 < 64 → allowed (code3 19 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 10, r2, r3, r4, r5]) - hH (keyL [19, 10, r2, r3, r4, r5]) +
      hV (keyT [19, 10, r2, r3, r4, r5]) - hV (keyB [19, 10, r2, r3, r4, r5]) + FzF zq [19, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_10 = true := by decide +kernel
  simp only [chkB19_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 11, r2, r3, r4, r5]) - hH (keyL [19, 11, r2, r3, r4, r5]) +
      hV (keyT [19, 11, r2, r3, r4, r5]) - hV (keyB [19, 11, r2, r3, r4, r5]) + FzF zq [19, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_11 :
    ∀ r2, r2 < 64 → allowed (code3 19 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 11, r2, r3, r4, r5]) - hH (keyL [19, 11, r2, r3, r4, r5]) +
      hV (keyT [19, 11, r2, r3, r4, r5]) - hV (keyB [19, 11, r2, r3, r4, r5]) + FzF zq [19, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_11 = true := by decide +kernel
  simp only [chkB19_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 12, r2, r3, r4, r5]) - hH (keyL [19, 12, r2, r3, r4, r5]) +
      hV (keyT [19, 12, r2, r3, r4, r5]) - hV (keyB [19, 12, r2, r3, r4, r5]) + FzF zq [19, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_12 :
    ∀ r2, r2 < 64 → allowed (code3 19 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 12, r2, r3, r4, r5]) - hH (keyL [19, 12, r2, r3, r4, r5]) +
      hV (keyT [19, 12, r2, r3, r4, r5]) - hV (keyB [19, 12, r2, r3, r4, r5]) + FzF zq [19, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_12 = true := by decide +kernel
  simp only [chkB19_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 13, r2, r3, r4, r5]) - hH (keyL [19, 13, r2, r3, r4, r5]) +
      hV (keyT [19, 13, r2, r3, r4, r5]) - hV (keyB [19, 13, r2, r3, r4, r5]) + FzF zq [19, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_13 :
    ∀ r2, r2 < 64 → allowed (code3 19 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 13, r2, r3, r4, r5]) - hH (keyL [19, 13, r2, r3, r4, r5]) +
      hV (keyT [19, 13, r2, r3, r4, r5]) - hV (keyB [19, 13, r2, r3, r4, r5]) + FzF zq [19, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_13 = true := by decide +kernel
  simp only [chkB19_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 14, r2, r3, r4, r5]) - hH (keyL [19, 14, r2, r3, r4, r5]) +
      hV (keyT [19, 14, r2, r3, r4, r5]) - hV (keyB [19, 14, r2, r3, r4, r5]) + FzF zq [19, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_14 :
    ∀ r2, r2 < 64 → allowed (code3 19 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 14, r2, r3, r4, r5]) - hH (keyL [19, 14, r2, r3, r4, r5]) +
      hV (keyT [19, 14, r2, r3, r4, r5]) - hV (keyB [19, 14, r2, r3, r4, r5]) + FzF zq [19, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_14 = true := by decide +kernel
  simp only [chkB19_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 15, r2, r3, r4, r5]) - hH (keyL [19, 15, r2, r3, r4, r5]) +
      hV (keyT [19, 15, r2, r3, r4, r5]) - hV (keyB [19, 15, r2, r3, r4, r5]) + FzF zq [19, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_15 :
    ∀ r2, r2 < 64 → allowed (code3 19 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 15, r2, r3, r4, r5]) - hH (keyL [19, 15, r2, r3, r4, r5]) +
      hV (keyT [19, 15, r2, r3, r4, r5]) - hV (keyB [19, 15, r2, r3, r4, r5]) + FzF zq [19, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_15 = true := by decide +kernel
  simp only [chkB19_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 16, r2, r3, r4, r5]) - hH (keyL [19, 16, r2, r3, r4, r5]) +
      hV (keyT [19, 16, r2, r3, r4, r5]) - hV (keyB [19, 16, r2, r3, r4, r5]) + FzF zq [19, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_16 :
    ∀ r2, r2 < 64 → allowed (code3 19 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 16, r2, r3, r4, r5]) - hH (keyL [19, 16, r2, r3, r4, r5]) +
      hV (keyT [19, 16, r2, r3, r4, r5]) - hV (keyB [19, 16, r2, r3, r4, r5]) + FzF zq [19, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_16 = true := by decide +kernel
  simp only [chkB19_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 17, r2, r3, r4, r5]) - hH (keyL [19, 17, r2, r3, r4, r5]) +
      hV (keyT [19, 17, r2, r3, r4, r5]) - hV (keyB [19, 17, r2, r3, r4, r5]) + FzF zq [19, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_17 :
    ∀ r2, r2 < 64 → allowed (code3 19 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 17, r2, r3, r4, r5]) - hH (keyL [19, 17, r2, r3, r4, r5]) +
      hV (keyT [19, 17, r2, r3, r4, r5]) - hV (keyB [19, 17, r2, r3, r4, r5]) + FzF zq [19, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_17 = true := by decide +kernel
  simp only [chkB19_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 18, r2, r3, r4, r5]) - hH (keyL [19, 18, r2, r3, r4, r5]) +
      hV (keyT [19, 18, r2, r3, r4, r5]) - hV (keyB [19, 18, r2, r3, r4, r5]) + FzF zq [19, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_18 :
    ∀ r2, r2 < 64 → allowed (code3 19 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 18, r2, r3, r4, r5]) - hH (keyL [19, 18, r2, r3, r4, r5]) +
      hV (keyT [19, 18, r2, r3, r4, r5]) - hV (keyB [19, 18, r2, r3, r4, r5]) + FzF zq [19, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_18 = true := by decide +kernel
  simp only [chkB19_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 19, r2, r3, r4, r5]) - hH (keyL [19, 19, r2, r3, r4, r5]) +
      hV (keyT [19, 19, r2, r3, r4, r5]) - hV (keyB [19, 19, r2, r3, r4, r5]) + FzF zq [19, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_19 :
    ∀ r2, r2 < 64 → allowed (code3 19 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 19, r2, r3, r4, r5]) - hH (keyL [19, 19, r2, r3, r4, r5]) +
      hV (keyT [19, 19, r2, r3, r4, r5]) - hV (keyB [19, 19, r2, r3, r4, r5]) + FzF zq [19, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_19 = true := by decide +kernel
  simp only [chkB19_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 20, r2, r3, r4, r5]) - hH (keyL [19, 20, r2, r3, r4, r5]) +
      hV (keyT [19, 20, r2, r3, r4, r5]) - hV (keyB [19, 20, r2, r3, r4, r5]) + FzF zq [19, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_20 :
    ∀ r2, r2 < 64 → allowed (code3 19 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 20, r2, r3, r4, r5]) - hH (keyL [19, 20, r2, r3, r4, r5]) +
      hV (keyT [19, 20, r2, r3, r4, r5]) - hV (keyB [19, 20, r2, r3, r4, r5]) + FzF zq [19, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_20 = true := by decide +kernel
  simp only [chkB19_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 21, r2, r3, r4, r5]) - hH (keyL [19, 21, r2, r3, r4, r5]) +
      hV (keyT [19, 21, r2, r3, r4, r5]) - hV (keyB [19, 21, r2, r3, r4, r5]) + FzF zq [19, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_21 :
    ∀ r2, r2 < 64 → allowed (code3 19 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 21, r2, r3, r4, r5]) - hH (keyL [19, 21, r2, r3, r4, r5]) +
      hV (keyT [19, 21, r2, r3, r4, r5]) - hV (keyB [19, 21, r2, r3, r4, r5]) + FzF zq [19, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_21 = true := by decide +kernel
  simp only [chkB19_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 22, r2, r3, r4, r5]) - hH (keyL [19, 22, r2, r3, r4, r5]) +
      hV (keyT [19, 22, r2, r3, r4, r5]) - hV (keyB [19, 22, r2, r3, r4, r5]) + FzF zq [19, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_22 :
    ∀ r2, r2 < 64 → allowed (code3 19 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 22, r2, r3, r4, r5]) - hH (keyL [19, 22, r2, r3, r4, r5]) +
      hV (keyT [19, 22, r2, r3, r4, r5]) - hV (keyB [19, 22, r2, r3, r4, r5]) + FzF zq [19, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_22 = true := by decide +kernel
  simp only [chkB19_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 23, r2, r3, r4, r5]) - hH (keyL [19, 23, r2, r3, r4, r5]) +
      hV (keyT [19, 23, r2, r3, r4, r5]) - hV (keyB [19, 23, r2, r3, r4, r5]) + FzF zq [19, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_23 :
    ∀ r2, r2 < 64 → allowed (code3 19 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 23, r2, r3, r4, r5]) - hH (keyL [19, 23, r2, r3, r4, r5]) +
      hV (keyT [19, 23, r2, r3, r4, r5]) - hV (keyB [19, 23, r2, r3, r4, r5]) + FzF zq [19, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_23 = true := by decide +kernel
  simp only [chkB19_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 24, r2, r3, r4, r5]) - hH (keyL [19, 24, r2, r3, r4, r5]) +
      hV (keyT [19, 24, r2, r3, r4, r5]) - hV (keyB [19, 24, r2, r3, r4, r5]) + FzF zq [19, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_24 :
    ∀ r2, r2 < 64 → allowed (code3 19 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 24, r2, r3, r4, r5]) - hH (keyL [19, 24, r2, r3, r4, r5]) +
      hV (keyT [19, 24, r2, r3, r4, r5]) - hV (keyB [19, 24, r2, r3, r4, r5]) + FzF zq [19, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_24 = true := by decide +kernel
  simp only [chkB19_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 25, r2, r3, r4, r5]) - hH (keyL [19, 25, r2, r3, r4, r5]) +
      hV (keyT [19, 25, r2, r3, r4, r5]) - hV (keyB [19, 25, r2, r3, r4, r5]) + FzF zq [19, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_25 :
    ∀ r2, r2 < 64 → allowed (code3 19 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 25, r2, r3, r4, r5]) - hH (keyL [19, 25, r2, r3, r4, r5]) +
      hV (keyT [19, 25, r2, r3, r4, r5]) - hV (keyB [19, 25, r2, r3, r4, r5]) + FzF zq [19, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_25 = true := by decide +kernel
  simp only [chkB19_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 26, r2, r3, r4, r5]) - hH (keyL [19, 26, r2, r3, r4, r5]) +
      hV (keyT [19, 26, r2, r3, r4, r5]) - hV (keyB [19, 26, r2, r3, r4, r5]) + FzF zq [19, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_26 :
    ∀ r2, r2 < 64 → allowed (code3 19 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 26, r2, r3, r4, r5]) - hH (keyL [19, 26, r2, r3, r4, r5]) +
      hV (keyT [19, 26, r2, r3, r4, r5]) - hV (keyB [19, 26, r2, r3, r4, r5]) + FzF zq [19, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_26 = true := by decide +kernel
  simp only [chkB19_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 27, r2, r3, r4, r5]) - hH (keyL [19, 27, r2, r3, r4, r5]) +
      hV (keyT [19, 27, r2, r3, r4, r5]) - hV (keyB [19, 27, r2, r3, r4, r5]) + FzF zq [19, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_27 :
    ∀ r2, r2 < 64 → allowed (code3 19 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 27, r2, r3, r4, r5]) - hH (keyL [19, 27, r2, r3, r4, r5]) +
      hV (keyT [19, 27, r2, r3, r4, r5]) - hV (keyB [19, 27, r2, r3, r4, r5]) + FzF zq [19, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_27 = true := by decide +kernel
  simp only [chkB19_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 28, r2, r3, r4, r5]) - hH (keyL [19, 28, r2, r3, r4, r5]) +
      hV (keyT [19, 28, r2, r3, r4, r5]) - hV (keyB [19, 28, r2, r3, r4, r5]) + FzF zq [19, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_28 :
    ∀ r2, r2 < 64 → allowed (code3 19 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 28, r2, r3, r4, r5]) - hH (keyL [19, 28, r2, r3, r4, r5]) +
      hV (keyT [19, 28, r2, r3, r4, r5]) - hV (keyB [19, 28, r2, r3, r4, r5]) + FzF zq [19, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_28 = true := by decide +kernel
  simp only [chkB19_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 29, r2, r3, r4, r5]) - hH (keyL [19, 29, r2, r3, r4, r5]) +
      hV (keyT [19, 29, r2, r3, r4, r5]) - hV (keyB [19, 29, r2, r3, r4, r5]) + FzF zq [19, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_29 :
    ∀ r2, r2 < 64 → allowed (code3 19 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 29, r2, r3, r4, r5]) - hH (keyL [19, 29, r2, r3, r4, r5]) +
      hV (keyT [19, 29, r2, r3, r4, r5]) - hV (keyB [19, 29, r2, r3, r4, r5]) + FzF zq [19, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_29 = true := by decide +kernel
  simp only [chkB19_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 30, r2, r3, r4, r5]) - hH (keyL [19, 30, r2, r3, r4, r5]) +
      hV (keyT [19, 30, r2, r3, r4, r5]) - hV (keyB [19, 30, r2, r3, r4, r5]) + FzF zq [19, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_30 :
    ∀ r2, r2 < 64 → allowed (code3 19 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 30, r2, r3, r4, r5]) - hH (keyL [19, 30, r2, r3, r4, r5]) +
      hV (keyT [19, 30, r2, r3, r4, r5]) - hV (keyB [19, 30, r2, r3, r4, r5]) + FzF zq [19, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_30 = true := by decide +kernel
  simp only [chkB19_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 31, r2, r3, r4, r5]) - hH (keyL [19, 31, r2, r3, r4, r5]) +
      hV (keyT [19, 31, r2, r3, r4, r5]) - hV (keyB [19, 31, r2, r3, r4, r5]) + FzF zq [19, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_31 :
    ∀ r2, r2 < 64 → allowed (code3 19 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 31, r2, r3, r4, r5]) - hH (keyL [19, 31, r2, r3, r4, r5]) +
      hV (keyT [19, 31, r2, r3, r4, r5]) - hV (keyB [19, 31, r2, r3, r4, r5]) + FzF zq [19, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_31 = true := by decide +kernel
  simp only [chkB19_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 32, r2, r3, r4, r5]) - hH (keyL [19, 32, r2, r3, r4, r5]) +
      hV (keyT [19, 32, r2, r3, r4, r5]) - hV (keyB [19, 32, r2, r3, r4, r5]) + FzF zq [19, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_32 :
    ∀ r2, r2 < 64 → allowed (code3 19 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 32, r2, r3, r4, r5]) - hH (keyL [19, 32, r2, r3, r4, r5]) +
      hV (keyT [19, 32, r2, r3, r4, r5]) - hV (keyB [19, 32, r2, r3, r4, r5]) + FzF zq [19, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_32 = true := by decide +kernel
  simp only [chkB19_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 33, r2, r3, r4, r5]) - hH (keyL [19, 33, r2, r3, r4, r5]) +
      hV (keyT [19, 33, r2, r3, r4, r5]) - hV (keyB [19, 33, r2, r3, r4, r5]) + FzF zq [19, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_33 :
    ∀ r2, r2 < 64 → allowed (code3 19 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 33, r2, r3, r4, r5]) - hH (keyL [19, 33, r2, r3, r4, r5]) +
      hV (keyT [19, 33, r2, r3, r4, r5]) - hV (keyB [19, 33, r2, r3, r4, r5]) + FzF zq [19, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_33 = true := by decide +kernel
  simp only [chkB19_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 34, r2, r3, r4, r5]) - hH (keyL [19, 34, r2, r3, r4, r5]) +
      hV (keyT [19, 34, r2, r3, r4, r5]) - hV (keyB [19, 34, r2, r3, r4, r5]) + FzF zq [19, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_34 :
    ∀ r2, r2 < 64 → allowed (code3 19 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 34, r2, r3, r4, r5]) - hH (keyL [19, 34, r2, r3, r4, r5]) +
      hV (keyT [19, 34, r2, r3, r4, r5]) - hV (keyB [19, 34, r2, r3, r4, r5]) + FzF zq [19, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_34 = true := by decide +kernel
  simp only [chkB19_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 35, r2, r3, r4, r5]) - hH (keyL [19, 35, r2, r3, r4, r5]) +
      hV (keyT [19, 35, r2, r3, r4, r5]) - hV (keyB [19, 35, r2, r3, r4, r5]) + FzF zq [19, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_35 :
    ∀ r2, r2 < 64 → allowed (code3 19 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 35, r2, r3, r4, r5]) - hH (keyL [19, 35, r2, r3, r4, r5]) +
      hV (keyT [19, 35, r2, r3, r4, r5]) - hV (keyB [19, 35, r2, r3, r4, r5]) + FzF zq [19, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_35 = true := by decide +kernel
  simp only [chkB19_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 36, r2, r3, r4, r5]) - hH (keyL [19, 36, r2, r3, r4, r5]) +
      hV (keyT [19, 36, r2, r3, r4, r5]) - hV (keyB [19, 36, r2, r3, r4, r5]) + FzF zq [19, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_36 :
    ∀ r2, r2 < 64 → allowed (code3 19 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 36, r2, r3, r4, r5]) - hH (keyL [19, 36, r2, r3, r4, r5]) +
      hV (keyT [19, 36, r2, r3, r4, r5]) - hV (keyB [19, 36, r2, r3, r4, r5]) + FzF zq [19, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_36 = true := by decide +kernel
  simp only [chkB19_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 37, r2, r3, r4, r5]) - hH (keyL [19, 37, r2, r3, r4, r5]) +
      hV (keyT [19, 37, r2, r3, r4, r5]) - hV (keyB [19, 37, r2, r3, r4, r5]) + FzF zq [19, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_37 :
    ∀ r2, r2 < 64 → allowed (code3 19 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 37, r2, r3, r4, r5]) - hH (keyL [19, 37, r2, r3, r4, r5]) +
      hV (keyT [19, 37, r2, r3, r4, r5]) - hV (keyB [19, 37, r2, r3, r4, r5]) + FzF zq [19, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_37 = true := by decide +kernel
  simp only [chkB19_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 38, r2, r3, r4, r5]) - hH (keyL [19, 38, r2, r3, r4, r5]) +
      hV (keyT [19, 38, r2, r3, r4, r5]) - hV (keyB [19, 38, r2, r3, r4, r5]) + FzF zq [19, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_38 :
    ∀ r2, r2 < 64 → allowed (code3 19 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 38, r2, r3, r4, r5]) - hH (keyL [19, 38, r2, r3, r4, r5]) +
      hV (keyT [19, 38, r2, r3, r4, r5]) - hV (keyB [19, 38, r2, r3, r4, r5]) + FzF zq [19, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_38 = true := by decide +kernel
  simp only [chkB19_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 39, r2, r3, r4, r5]) - hH (keyL [19, 39, r2, r3, r4, r5]) +
      hV (keyT [19, 39, r2, r3, r4, r5]) - hV (keyB [19, 39, r2, r3, r4, r5]) + FzF zq [19, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_39 :
    ∀ r2, r2 < 64 → allowed (code3 19 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 39, r2, r3, r4, r5]) - hH (keyL [19, 39, r2, r3, r4, r5]) +
      hV (keyT [19, 39, r2, r3, r4, r5]) - hV (keyB [19, 39, r2, r3, r4, r5]) + FzF zq [19, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_39 = true := by decide +kernel
  simp only [chkB19_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 40, r2, r3, r4, r5]) - hH (keyL [19, 40, r2, r3, r4, r5]) +
      hV (keyT [19, 40, r2, r3, r4, r5]) - hV (keyB [19, 40, r2, r3, r4, r5]) + FzF zq [19, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_40 :
    ∀ r2, r2 < 64 → allowed (code3 19 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 40, r2, r3, r4, r5]) - hH (keyL [19, 40, r2, r3, r4, r5]) +
      hV (keyT [19, 40, r2, r3, r4, r5]) - hV (keyB [19, 40, r2, r3, r4, r5]) + FzF zq [19, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_40 = true := by decide +kernel
  simp only [chkB19_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 41, r2, r3, r4, r5]) - hH (keyL [19, 41, r2, r3, r4, r5]) +
      hV (keyT [19, 41, r2, r3, r4, r5]) - hV (keyB [19, 41, r2, r3, r4, r5]) + FzF zq [19, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_41 :
    ∀ r2, r2 < 64 → allowed (code3 19 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 41, r2, r3, r4, r5]) - hH (keyL [19, 41, r2, r3, r4, r5]) +
      hV (keyT [19, 41, r2, r3, r4, r5]) - hV (keyB [19, 41, r2, r3, r4, r5]) + FzF zq [19, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_41 = true := by decide +kernel
  simp only [chkB19_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 42, r2, r3, r4, r5]) - hH (keyL [19, 42, r2, r3, r4, r5]) +
      hV (keyT [19, 42, r2, r3, r4, r5]) - hV (keyB [19, 42, r2, r3, r4, r5]) + FzF zq [19, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_42 :
    ∀ r2, r2 < 64 → allowed (code3 19 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 42, r2, r3, r4, r5]) - hH (keyL [19, 42, r2, r3, r4, r5]) +
      hV (keyT [19, 42, r2, r3, r4, r5]) - hV (keyB [19, 42, r2, r3, r4, r5]) + FzF zq [19, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_42 = true := by decide +kernel
  simp only [chkB19_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 43, r2, r3, r4, r5]) - hH (keyL [19, 43, r2, r3, r4, r5]) +
      hV (keyT [19, 43, r2, r3, r4, r5]) - hV (keyB [19, 43, r2, r3, r4, r5]) + FzF zq [19, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_43 :
    ∀ r2, r2 < 64 → allowed (code3 19 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 43, r2, r3, r4, r5]) - hH (keyL [19, 43, r2, r3, r4, r5]) +
      hV (keyT [19, 43, r2, r3, r4, r5]) - hV (keyB [19, 43, r2, r3, r4, r5]) + FzF zq [19, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_43 = true := by decide +kernel
  simp only [chkB19_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 44, r2, r3, r4, r5]) - hH (keyL [19, 44, r2, r3, r4, r5]) +
      hV (keyT [19, 44, r2, r3, r4, r5]) - hV (keyB [19, 44, r2, r3, r4, r5]) + FzF zq [19, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_44 :
    ∀ r2, r2 < 64 → allowed (code3 19 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 44, r2, r3, r4, r5]) - hH (keyL [19, 44, r2, r3, r4, r5]) +
      hV (keyT [19, 44, r2, r3, r4, r5]) - hV (keyB [19, 44, r2, r3, r4, r5]) + FzF zq [19, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_44 = true := by decide +kernel
  simp only [chkB19_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 45, r2, r3, r4, r5]) - hH (keyL [19, 45, r2, r3, r4, r5]) +
      hV (keyT [19, 45, r2, r3, r4, r5]) - hV (keyB [19, 45, r2, r3, r4, r5]) + FzF zq [19, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_45 :
    ∀ r2, r2 < 64 → allowed (code3 19 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 45, r2, r3, r4, r5]) - hH (keyL [19, 45, r2, r3, r4, r5]) +
      hV (keyT [19, 45, r2, r3, r4, r5]) - hV (keyB [19, 45, r2, r3, r4, r5]) + FzF zq [19, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_45 = true := by decide +kernel
  simp only [chkB19_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 46, r2, r3, r4, r5]) - hH (keyL [19, 46, r2, r3, r4, r5]) +
      hV (keyT [19, 46, r2, r3, r4, r5]) - hV (keyB [19, 46, r2, r3, r4, r5]) + FzF zq [19, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_46 :
    ∀ r2, r2 < 64 → allowed (code3 19 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 46, r2, r3, r4, r5]) - hH (keyL [19, 46, r2, r3, r4, r5]) +
      hV (keyT [19, 46, r2, r3, r4, r5]) - hV (keyB [19, 46, r2, r3, r4, r5]) + FzF zq [19, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_46 = true := by decide +kernel
  simp only [chkB19_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 47, r2, r3, r4, r5]) - hH (keyL [19, 47, r2, r3, r4, r5]) +
      hV (keyT [19, 47, r2, r3, r4, r5]) - hV (keyB [19, 47, r2, r3, r4, r5]) + FzF zq [19, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_47 :
    ∀ r2, r2 < 64 → allowed (code3 19 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 47, r2, r3, r4, r5]) - hH (keyL [19, 47, r2, r3, r4, r5]) +
      hV (keyT [19, 47, r2, r3, r4, r5]) - hV (keyB [19, 47, r2, r3, r4, r5]) + FzF zq [19, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_47 = true := by decide +kernel
  simp only [chkB19_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 48, r2, r3, r4, r5]) - hH (keyL [19, 48, r2, r3, r4, r5]) +
      hV (keyT [19, 48, r2, r3, r4, r5]) - hV (keyB [19, 48, r2, r3, r4, r5]) + FzF zq [19, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_48 :
    ∀ r2, r2 < 64 → allowed (code3 19 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 48, r2, r3, r4, r5]) - hH (keyL [19, 48, r2, r3, r4, r5]) +
      hV (keyT [19, 48, r2, r3, r4, r5]) - hV (keyB [19, 48, r2, r3, r4, r5]) + FzF zq [19, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_48 = true := by decide +kernel
  simp only [chkB19_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 49, r2, r3, r4, r5]) - hH (keyL [19, 49, r2, r3, r4, r5]) +
      hV (keyT [19, 49, r2, r3, r4, r5]) - hV (keyB [19, 49, r2, r3, r4, r5]) + FzF zq [19, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_49 :
    ∀ r2, r2 < 64 → allowed (code3 19 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 49, r2, r3, r4, r5]) - hH (keyL [19, 49, r2, r3, r4, r5]) +
      hV (keyT [19, 49, r2, r3, r4, r5]) - hV (keyB [19, 49, r2, r3, r4, r5]) + FzF zq [19, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_49 = true := by decide +kernel
  simp only [chkB19_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 50, r2, r3, r4, r5]) - hH (keyL [19, 50, r2, r3, r4, r5]) +
      hV (keyT [19, 50, r2, r3, r4, r5]) - hV (keyB [19, 50, r2, r3, r4, r5]) + FzF zq [19, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_50 :
    ∀ r2, r2 < 64 → allowed (code3 19 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 50, r2, r3, r4, r5]) - hH (keyL [19, 50, r2, r3, r4, r5]) +
      hV (keyT [19, 50, r2, r3, r4, r5]) - hV (keyB [19, 50, r2, r3, r4, r5]) + FzF zq [19, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_50 = true := by decide +kernel
  simp only [chkB19_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 51, r2, r3, r4, r5]) - hH (keyL [19, 51, r2, r3, r4, r5]) +
      hV (keyT [19, 51, r2, r3, r4, r5]) - hV (keyB [19, 51, r2, r3, r4, r5]) + FzF zq [19, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_51 :
    ∀ r2, r2 < 64 → allowed (code3 19 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 51, r2, r3, r4, r5]) - hH (keyL [19, 51, r2, r3, r4, r5]) +
      hV (keyT [19, 51, r2, r3, r4, r5]) - hV (keyB [19, 51, r2, r3, r4, r5]) + FzF zq [19, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_51 = true := by decide +kernel
  simp only [chkB19_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 52, r2, r3, r4, r5]) - hH (keyL [19, 52, r2, r3, r4, r5]) +
      hV (keyT [19, 52, r2, r3, r4, r5]) - hV (keyB [19, 52, r2, r3, r4, r5]) + FzF zq [19, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_52 :
    ∀ r2, r2 < 64 → allowed (code3 19 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 52, r2, r3, r4, r5]) - hH (keyL [19, 52, r2, r3, r4, r5]) +
      hV (keyT [19, 52, r2, r3, r4, r5]) - hV (keyB [19, 52, r2, r3, r4, r5]) + FzF zq [19, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_52 = true := by decide +kernel
  simp only [chkB19_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 53, r2, r3, r4, r5]) - hH (keyL [19, 53, r2, r3, r4, r5]) +
      hV (keyT [19, 53, r2, r3, r4, r5]) - hV (keyB [19, 53, r2, r3, r4, r5]) + FzF zq [19, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_53 :
    ∀ r2, r2 < 64 → allowed (code3 19 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 53, r2, r3, r4, r5]) - hH (keyL [19, 53, r2, r3, r4, r5]) +
      hV (keyT [19, 53, r2, r3, r4, r5]) - hV (keyB [19, 53, r2, r3, r4, r5]) + FzF zq [19, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_53 = true := by decide +kernel
  simp only [chkB19_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 54, r2, r3, r4, r5]) - hH (keyL [19, 54, r2, r3, r4, r5]) +
      hV (keyT [19, 54, r2, r3, r4, r5]) - hV (keyB [19, 54, r2, r3, r4, r5]) + FzF zq [19, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_54 :
    ∀ r2, r2 < 64 → allowed (code3 19 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 54, r2, r3, r4, r5]) - hH (keyL [19, 54, r2, r3, r4, r5]) +
      hV (keyT [19, 54, r2, r3, r4, r5]) - hV (keyB [19, 54, r2, r3, r4, r5]) + FzF zq [19, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_54 = true := by decide +kernel
  simp only [chkB19_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 55, r2, r3, r4, r5]) - hH (keyL [19, 55, r2, r3, r4, r5]) +
      hV (keyT [19, 55, r2, r3, r4, r5]) - hV (keyB [19, 55, r2, r3, r4, r5]) + FzF zq [19, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_55 :
    ∀ r2, r2 < 64 → allowed (code3 19 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 55, r2, r3, r4, r5]) - hH (keyL [19, 55, r2, r3, r4, r5]) +
      hV (keyT [19, 55, r2, r3, r4, r5]) - hV (keyB [19, 55, r2, r3, r4, r5]) + FzF zq [19, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_55 = true := by decide +kernel
  simp only [chkB19_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 56, r2, r3, r4, r5]) - hH (keyL [19, 56, r2, r3, r4, r5]) +
      hV (keyT [19, 56, r2, r3, r4, r5]) - hV (keyB [19, 56, r2, r3, r4, r5]) + FzF zq [19, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_56 :
    ∀ r2, r2 < 64 → allowed (code3 19 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 56, r2, r3, r4, r5]) - hH (keyL [19, 56, r2, r3, r4, r5]) +
      hV (keyT [19, 56, r2, r3, r4, r5]) - hV (keyB [19, 56, r2, r3, r4, r5]) + FzF zq [19, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_56 = true := by decide +kernel
  simp only [chkB19_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 57, r2, r3, r4, r5]) - hH (keyL [19, 57, r2, r3, r4, r5]) +
      hV (keyT [19, 57, r2, r3, r4, r5]) - hV (keyB [19, 57, r2, r3, r4, r5]) + FzF zq [19, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_57 :
    ∀ r2, r2 < 64 → allowed (code3 19 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 57, r2, r3, r4, r5]) - hH (keyL [19, 57, r2, r3, r4, r5]) +
      hV (keyT [19, 57, r2, r3, r4, r5]) - hV (keyB [19, 57, r2, r3, r4, r5]) + FzF zq [19, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_57 = true := by decide +kernel
  simp only [chkB19_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 58, r2, r3, r4, r5]) - hH (keyL [19, 58, r2, r3, r4, r5]) +
      hV (keyT [19, 58, r2, r3, r4, r5]) - hV (keyB [19, 58, r2, r3, r4, r5]) + FzF zq [19, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_58 :
    ∀ r2, r2 < 64 → allowed (code3 19 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 58, r2, r3, r4, r5]) - hH (keyL [19, 58, r2, r3, r4, r5]) +
      hV (keyT [19, 58, r2, r3, r4, r5]) - hV (keyB [19, 58, r2, r3, r4, r5]) + FzF zq [19, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_58 = true := by decide +kernel
  simp only [chkB19_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 59, r2, r3, r4, r5]) - hH (keyL [19, 59, r2, r3, r4, r5]) +
      hV (keyT [19, 59, r2, r3, r4, r5]) - hV (keyB [19, 59, r2, r3, r4, r5]) + FzF zq [19, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_59 :
    ∀ r2, r2 < 64 → allowed (code3 19 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 59, r2, r3, r4, r5]) - hH (keyL [19, 59, r2, r3, r4, r5]) +
      hV (keyT [19, 59, r2, r3, r4, r5]) - hV (keyB [19, 59, r2, r3, r4, r5]) + FzF zq [19, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_59 = true := by decide +kernel
  simp only [chkB19_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 60, r2, r3, r4, r5]) - hH (keyL [19, 60, r2, r3, r4, r5]) +
      hV (keyT [19, 60, r2, r3, r4, r5]) - hV (keyB [19, 60, r2, r3, r4, r5]) + FzF zq [19, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_60 :
    ∀ r2, r2 < 64 → allowed (code3 19 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 60, r2, r3, r4, r5]) - hH (keyL [19, 60, r2, r3, r4, r5]) +
      hV (keyT [19, 60, r2, r3, r4, r5]) - hV (keyB [19, 60, r2, r3, r4, r5]) + FzF zq [19, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_60 = true := by decide +kernel
  simp only [chkB19_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 61, r2, r3, r4, r5]) - hH (keyL [19, 61, r2, r3, r4, r5]) +
      hV (keyT [19, 61, r2, r3, r4, r5]) - hV (keyB [19, 61, r2, r3, r4, r5]) + FzF zq [19, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_61 :
    ∀ r2, r2 < 64 → allowed (code3 19 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 61, r2, r3, r4, r5]) - hH (keyL [19, 61, r2, r3, r4, r5]) +
      hV (keyT [19, 61, r2, r3, r4, r5]) - hV (keyB [19, 61, r2, r3, r4, r5]) + FzF zq [19, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_61 = true := by decide +kernel
  simp only [chkB19_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 62, r2, r3, r4, r5]) - hH (keyL [19, 62, r2, r3, r4, r5]) +
      hV (keyT [19, 62, r2, r3, r4, r5]) - hV (keyB [19, 62, r2, r3, r4, r5]) + FzF zq [19, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_62 :
    ∀ r2, r2 < 64 → allowed (code3 19 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 62, r2, r3, r4, r5]) - hH (keyL [19, 62, r2, r3, r4, r5]) +
      hV (keyT [19, 62, r2, r3, r4, r5]) - hV (keyB [19, 62, r2, r3, r4, r5]) + FzF zq [19, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_62 = true := by decide +kernel
  simp only [chkB19_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB19_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 19 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [19, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 63, r2, r3, r4, r5]) - hH (keyL [19, 63, r2, r3, r4, r5]) +
      hV (keyT [19, 63, r2, r3, r4, r5]) - hV (keyB [19, 63, r2, r3, r4, r5]) + FzF zq [19, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk19_63 :
    ∀ r2, r2 < 64 → allowed (code3 19 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, 63, r2, r3, r4, r5]) - hH (keyL [19, 63, r2, r3, r4, r5]) +
      hV (keyT [19, 63, r2, r3, r4, r5]) - hV (keyB [19, 63, r2, r3, r4, r5]) + FzF zq [19, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB19_63 = true := by decide +kernel
  simp only [chkB19_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 19 satisfies the certificate inequality. -/
theorem chk19 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 19 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [19, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [19, r1, r2, r3, r4, r5]) - hH (keyL [19, r1, r2, r3, r4, r5]) +
      hV (keyT [19, r1, r2, r3, r4, r5]) - hV (keyB [19, r1, r2, r3, r4, r5]) + FzF zq [19, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk19_0
  · exact chk19_1
  · exact chk19_2
  · exact chk19_3
  · exact chk19_4
  · exact chk19_5
  · exact chk19_6
  · exact chk19_7
  · exact chk19_8
  · exact chk19_9
  · exact chk19_10
  · exact chk19_11
  · exact chk19_12
  · exact chk19_13
  · exact chk19_14
  · exact chk19_15
  · exact chk19_16
  · exact chk19_17
  · exact chk19_18
  · exact chk19_19
  · exact chk19_20
  · exact chk19_21
  · exact chk19_22
  · exact chk19_23
  · exact chk19_24
  · exact chk19_25
  · exact chk19_26
  · exact chk19_27
  · exact chk19_28
  · exact chk19_29
  · exact chk19_30
  · exact chk19_31
  · exact chk19_32
  · exact chk19_33
  · exact chk19_34
  · exact chk19_35
  · exact chk19_36
  · exact chk19_37
  · exact chk19_38
  · exact chk19_39
  · exact chk19_40
  · exact chk19_41
  · exact chk19_42
  · exact chk19_43
  · exact chk19_44
  · exact chk19_45
  · exact chk19_46
  · exact chk19_47
  · exact chk19_48
  · exact chk19_49
  · exact chk19_50
  · exact chk19_51
  · exact chk19_52
  · exact chk19_53
  · exact chk19_54
  · exact chk19_55
  · exact chk19_56
  · exact chk19_57
  · exact chk19_58
  · exact chk19_59
  · exact chk19_60
  · exact chk19_61
  · exact chk19_62
  · exact chk19_63

end ThinCoupled.Proto6
