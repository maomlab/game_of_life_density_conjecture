import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB33_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 0, r2, r3, r4, r5]) - hH (keyL [33, 0, r2, r3, r4, r5]) +
      hV (keyT [33, 0, r2, r3, r4, r5]) - hV (keyB [33, 0, r2, r3, r4, r5]) + FzF zq [33, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_0 :
    ∀ r2, r2 < 64 → allowed (code3 33 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 0, r2, r3, r4, r5]) - hH (keyL [33, 0, r2, r3, r4, r5]) +
      hV (keyT [33, 0, r2, r3, r4, r5]) - hV (keyB [33, 0, r2, r3, r4, r5]) + FzF zq [33, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_0 = true := by decide +kernel
  simp only [chkB33_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 1, r2, r3, r4, r5]) - hH (keyL [33, 1, r2, r3, r4, r5]) +
      hV (keyT [33, 1, r2, r3, r4, r5]) - hV (keyB [33, 1, r2, r3, r4, r5]) + FzF zq [33, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_1 :
    ∀ r2, r2 < 64 → allowed (code3 33 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 1, r2, r3, r4, r5]) - hH (keyL [33, 1, r2, r3, r4, r5]) +
      hV (keyT [33, 1, r2, r3, r4, r5]) - hV (keyB [33, 1, r2, r3, r4, r5]) + FzF zq [33, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_1 = true := by decide +kernel
  simp only [chkB33_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 2, r2, r3, r4, r5]) - hH (keyL [33, 2, r2, r3, r4, r5]) +
      hV (keyT [33, 2, r2, r3, r4, r5]) - hV (keyB [33, 2, r2, r3, r4, r5]) + FzF zq [33, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_2 :
    ∀ r2, r2 < 64 → allowed (code3 33 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 2, r2, r3, r4, r5]) - hH (keyL [33, 2, r2, r3, r4, r5]) +
      hV (keyT [33, 2, r2, r3, r4, r5]) - hV (keyB [33, 2, r2, r3, r4, r5]) + FzF zq [33, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_2 = true := by decide +kernel
  simp only [chkB33_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 3, r2, r3, r4, r5]) - hH (keyL [33, 3, r2, r3, r4, r5]) +
      hV (keyT [33, 3, r2, r3, r4, r5]) - hV (keyB [33, 3, r2, r3, r4, r5]) + FzF zq [33, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_3 :
    ∀ r2, r2 < 64 → allowed (code3 33 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 3, r2, r3, r4, r5]) - hH (keyL [33, 3, r2, r3, r4, r5]) +
      hV (keyT [33, 3, r2, r3, r4, r5]) - hV (keyB [33, 3, r2, r3, r4, r5]) + FzF zq [33, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_3 = true := by decide +kernel
  simp only [chkB33_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 4, r2, r3, r4, r5]) - hH (keyL [33, 4, r2, r3, r4, r5]) +
      hV (keyT [33, 4, r2, r3, r4, r5]) - hV (keyB [33, 4, r2, r3, r4, r5]) + FzF zq [33, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_4 :
    ∀ r2, r2 < 64 → allowed (code3 33 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 4, r2, r3, r4, r5]) - hH (keyL [33, 4, r2, r3, r4, r5]) +
      hV (keyT [33, 4, r2, r3, r4, r5]) - hV (keyB [33, 4, r2, r3, r4, r5]) + FzF zq [33, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_4 = true := by decide +kernel
  simp only [chkB33_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 5, r2, r3, r4, r5]) - hH (keyL [33, 5, r2, r3, r4, r5]) +
      hV (keyT [33, 5, r2, r3, r4, r5]) - hV (keyB [33, 5, r2, r3, r4, r5]) + FzF zq [33, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_5 :
    ∀ r2, r2 < 64 → allowed (code3 33 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 5, r2, r3, r4, r5]) - hH (keyL [33, 5, r2, r3, r4, r5]) +
      hV (keyT [33, 5, r2, r3, r4, r5]) - hV (keyB [33, 5, r2, r3, r4, r5]) + FzF zq [33, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_5 = true := by decide +kernel
  simp only [chkB33_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 6, r2, r3, r4, r5]) - hH (keyL [33, 6, r2, r3, r4, r5]) +
      hV (keyT [33, 6, r2, r3, r4, r5]) - hV (keyB [33, 6, r2, r3, r4, r5]) + FzF zq [33, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_6 :
    ∀ r2, r2 < 64 → allowed (code3 33 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 6, r2, r3, r4, r5]) - hH (keyL [33, 6, r2, r3, r4, r5]) +
      hV (keyT [33, 6, r2, r3, r4, r5]) - hV (keyB [33, 6, r2, r3, r4, r5]) + FzF zq [33, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_6 = true := by decide +kernel
  simp only [chkB33_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 7, r2, r3, r4, r5]) - hH (keyL [33, 7, r2, r3, r4, r5]) +
      hV (keyT [33, 7, r2, r3, r4, r5]) - hV (keyB [33, 7, r2, r3, r4, r5]) + FzF zq [33, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_7 :
    ∀ r2, r2 < 64 → allowed (code3 33 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 7, r2, r3, r4, r5]) - hH (keyL [33, 7, r2, r3, r4, r5]) +
      hV (keyT [33, 7, r2, r3, r4, r5]) - hV (keyB [33, 7, r2, r3, r4, r5]) + FzF zq [33, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_7 = true := by decide +kernel
  simp only [chkB33_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 8, r2, r3, r4, r5]) - hH (keyL [33, 8, r2, r3, r4, r5]) +
      hV (keyT [33, 8, r2, r3, r4, r5]) - hV (keyB [33, 8, r2, r3, r4, r5]) + FzF zq [33, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_8 :
    ∀ r2, r2 < 64 → allowed (code3 33 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 8, r2, r3, r4, r5]) - hH (keyL [33, 8, r2, r3, r4, r5]) +
      hV (keyT [33, 8, r2, r3, r4, r5]) - hV (keyB [33, 8, r2, r3, r4, r5]) + FzF zq [33, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_8 = true := by decide +kernel
  simp only [chkB33_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 9, r2, r3, r4, r5]) - hH (keyL [33, 9, r2, r3, r4, r5]) +
      hV (keyT [33, 9, r2, r3, r4, r5]) - hV (keyB [33, 9, r2, r3, r4, r5]) + FzF zq [33, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_9 :
    ∀ r2, r2 < 64 → allowed (code3 33 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 9, r2, r3, r4, r5]) - hH (keyL [33, 9, r2, r3, r4, r5]) +
      hV (keyT [33, 9, r2, r3, r4, r5]) - hV (keyB [33, 9, r2, r3, r4, r5]) + FzF zq [33, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_9 = true := by decide +kernel
  simp only [chkB33_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 10, r2, r3, r4, r5]) - hH (keyL [33, 10, r2, r3, r4, r5]) +
      hV (keyT [33, 10, r2, r3, r4, r5]) - hV (keyB [33, 10, r2, r3, r4, r5]) + FzF zq [33, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_10 :
    ∀ r2, r2 < 64 → allowed (code3 33 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 10, r2, r3, r4, r5]) - hH (keyL [33, 10, r2, r3, r4, r5]) +
      hV (keyT [33, 10, r2, r3, r4, r5]) - hV (keyB [33, 10, r2, r3, r4, r5]) + FzF zq [33, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_10 = true := by decide +kernel
  simp only [chkB33_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 11, r2, r3, r4, r5]) - hH (keyL [33, 11, r2, r3, r4, r5]) +
      hV (keyT [33, 11, r2, r3, r4, r5]) - hV (keyB [33, 11, r2, r3, r4, r5]) + FzF zq [33, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_11 :
    ∀ r2, r2 < 64 → allowed (code3 33 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 11, r2, r3, r4, r5]) - hH (keyL [33, 11, r2, r3, r4, r5]) +
      hV (keyT [33, 11, r2, r3, r4, r5]) - hV (keyB [33, 11, r2, r3, r4, r5]) + FzF zq [33, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_11 = true := by decide +kernel
  simp only [chkB33_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 12, r2, r3, r4, r5]) - hH (keyL [33, 12, r2, r3, r4, r5]) +
      hV (keyT [33, 12, r2, r3, r4, r5]) - hV (keyB [33, 12, r2, r3, r4, r5]) + FzF zq [33, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_12 :
    ∀ r2, r2 < 64 → allowed (code3 33 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 12, r2, r3, r4, r5]) - hH (keyL [33, 12, r2, r3, r4, r5]) +
      hV (keyT [33, 12, r2, r3, r4, r5]) - hV (keyB [33, 12, r2, r3, r4, r5]) + FzF zq [33, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_12 = true := by decide +kernel
  simp only [chkB33_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 13, r2, r3, r4, r5]) - hH (keyL [33, 13, r2, r3, r4, r5]) +
      hV (keyT [33, 13, r2, r3, r4, r5]) - hV (keyB [33, 13, r2, r3, r4, r5]) + FzF zq [33, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_13 :
    ∀ r2, r2 < 64 → allowed (code3 33 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 13, r2, r3, r4, r5]) - hH (keyL [33, 13, r2, r3, r4, r5]) +
      hV (keyT [33, 13, r2, r3, r4, r5]) - hV (keyB [33, 13, r2, r3, r4, r5]) + FzF zq [33, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_13 = true := by decide +kernel
  simp only [chkB33_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 14, r2, r3, r4, r5]) - hH (keyL [33, 14, r2, r3, r4, r5]) +
      hV (keyT [33, 14, r2, r3, r4, r5]) - hV (keyB [33, 14, r2, r3, r4, r5]) + FzF zq [33, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_14 :
    ∀ r2, r2 < 64 → allowed (code3 33 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 14, r2, r3, r4, r5]) - hH (keyL [33, 14, r2, r3, r4, r5]) +
      hV (keyT [33, 14, r2, r3, r4, r5]) - hV (keyB [33, 14, r2, r3, r4, r5]) + FzF zq [33, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_14 = true := by decide +kernel
  simp only [chkB33_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 15, r2, r3, r4, r5]) - hH (keyL [33, 15, r2, r3, r4, r5]) +
      hV (keyT [33, 15, r2, r3, r4, r5]) - hV (keyB [33, 15, r2, r3, r4, r5]) + FzF zq [33, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_15 :
    ∀ r2, r2 < 64 → allowed (code3 33 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 15, r2, r3, r4, r5]) - hH (keyL [33, 15, r2, r3, r4, r5]) +
      hV (keyT [33, 15, r2, r3, r4, r5]) - hV (keyB [33, 15, r2, r3, r4, r5]) + FzF zq [33, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_15 = true := by decide +kernel
  simp only [chkB33_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 16, r2, r3, r4, r5]) - hH (keyL [33, 16, r2, r3, r4, r5]) +
      hV (keyT [33, 16, r2, r3, r4, r5]) - hV (keyB [33, 16, r2, r3, r4, r5]) + FzF zq [33, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_16 :
    ∀ r2, r2 < 64 → allowed (code3 33 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 16, r2, r3, r4, r5]) - hH (keyL [33, 16, r2, r3, r4, r5]) +
      hV (keyT [33, 16, r2, r3, r4, r5]) - hV (keyB [33, 16, r2, r3, r4, r5]) + FzF zq [33, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_16 = true := by decide +kernel
  simp only [chkB33_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 17, r2, r3, r4, r5]) - hH (keyL [33, 17, r2, r3, r4, r5]) +
      hV (keyT [33, 17, r2, r3, r4, r5]) - hV (keyB [33, 17, r2, r3, r4, r5]) + FzF zq [33, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_17 :
    ∀ r2, r2 < 64 → allowed (code3 33 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 17, r2, r3, r4, r5]) - hH (keyL [33, 17, r2, r3, r4, r5]) +
      hV (keyT [33, 17, r2, r3, r4, r5]) - hV (keyB [33, 17, r2, r3, r4, r5]) + FzF zq [33, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_17 = true := by decide +kernel
  simp only [chkB33_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 18, r2, r3, r4, r5]) - hH (keyL [33, 18, r2, r3, r4, r5]) +
      hV (keyT [33, 18, r2, r3, r4, r5]) - hV (keyB [33, 18, r2, r3, r4, r5]) + FzF zq [33, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_18 :
    ∀ r2, r2 < 64 → allowed (code3 33 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 18, r2, r3, r4, r5]) - hH (keyL [33, 18, r2, r3, r4, r5]) +
      hV (keyT [33, 18, r2, r3, r4, r5]) - hV (keyB [33, 18, r2, r3, r4, r5]) + FzF zq [33, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_18 = true := by decide +kernel
  simp only [chkB33_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 19, r2, r3, r4, r5]) - hH (keyL [33, 19, r2, r3, r4, r5]) +
      hV (keyT [33, 19, r2, r3, r4, r5]) - hV (keyB [33, 19, r2, r3, r4, r5]) + FzF zq [33, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_19 :
    ∀ r2, r2 < 64 → allowed (code3 33 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 19, r2, r3, r4, r5]) - hH (keyL [33, 19, r2, r3, r4, r5]) +
      hV (keyT [33, 19, r2, r3, r4, r5]) - hV (keyB [33, 19, r2, r3, r4, r5]) + FzF zq [33, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_19 = true := by decide +kernel
  simp only [chkB33_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 20, r2, r3, r4, r5]) - hH (keyL [33, 20, r2, r3, r4, r5]) +
      hV (keyT [33, 20, r2, r3, r4, r5]) - hV (keyB [33, 20, r2, r3, r4, r5]) + FzF zq [33, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_20 :
    ∀ r2, r2 < 64 → allowed (code3 33 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 20, r2, r3, r4, r5]) - hH (keyL [33, 20, r2, r3, r4, r5]) +
      hV (keyT [33, 20, r2, r3, r4, r5]) - hV (keyB [33, 20, r2, r3, r4, r5]) + FzF zq [33, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_20 = true := by decide +kernel
  simp only [chkB33_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 21, r2, r3, r4, r5]) - hH (keyL [33, 21, r2, r3, r4, r5]) +
      hV (keyT [33, 21, r2, r3, r4, r5]) - hV (keyB [33, 21, r2, r3, r4, r5]) + FzF zq [33, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_21 :
    ∀ r2, r2 < 64 → allowed (code3 33 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 21, r2, r3, r4, r5]) - hH (keyL [33, 21, r2, r3, r4, r5]) +
      hV (keyT [33, 21, r2, r3, r4, r5]) - hV (keyB [33, 21, r2, r3, r4, r5]) + FzF zq [33, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_21 = true := by decide +kernel
  simp only [chkB33_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 22, r2, r3, r4, r5]) - hH (keyL [33, 22, r2, r3, r4, r5]) +
      hV (keyT [33, 22, r2, r3, r4, r5]) - hV (keyB [33, 22, r2, r3, r4, r5]) + FzF zq [33, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_22 :
    ∀ r2, r2 < 64 → allowed (code3 33 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 22, r2, r3, r4, r5]) - hH (keyL [33, 22, r2, r3, r4, r5]) +
      hV (keyT [33, 22, r2, r3, r4, r5]) - hV (keyB [33, 22, r2, r3, r4, r5]) + FzF zq [33, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_22 = true := by decide +kernel
  simp only [chkB33_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 23, r2, r3, r4, r5]) - hH (keyL [33, 23, r2, r3, r4, r5]) +
      hV (keyT [33, 23, r2, r3, r4, r5]) - hV (keyB [33, 23, r2, r3, r4, r5]) + FzF zq [33, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_23 :
    ∀ r2, r2 < 64 → allowed (code3 33 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 23, r2, r3, r4, r5]) - hH (keyL [33, 23, r2, r3, r4, r5]) +
      hV (keyT [33, 23, r2, r3, r4, r5]) - hV (keyB [33, 23, r2, r3, r4, r5]) + FzF zq [33, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_23 = true := by decide +kernel
  simp only [chkB33_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 24, r2, r3, r4, r5]) - hH (keyL [33, 24, r2, r3, r4, r5]) +
      hV (keyT [33, 24, r2, r3, r4, r5]) - hV (keyB [33, 24, r2, r3, r4, r5]) + FzF zq [33, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_24 :
    ∀ r2, r2 < 64 → allowed (code3 33 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 24, r2, r3, r4, r5]) - hH (keyL [33, 24, r2, r3, r4, r5]) +
      hV (keyT [33, 24, r2, r3, r4, r5]) - hV (keyB [33, 24, r2, r3, r4, r5]) + FzF zq [33, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_24 = true := by decide +kernel
  simp only [chkB33_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 25, r2, r3, r4, r5]) - hH (keyL [33, 25, r2, r3, r4, r5]) +
      hV (keyT [33, 25, r2, r3, r4, r5]) - hV (keyB [33, 25, r2, r3, r4, r5]) + FzF zq [33, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_25 :
    ∀ r2, r2 < 64 → allowed (code3 33 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 25, r2, r3, r4, r5]) - hH (keyL [33, 25, r2, r3, r4, r5]) +
      hV (keyT [33, 25, r2, r3, r4, r5]) - hV (keyB [33, 25, r2, r3, r4, r5]) + FzF zq [33, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_25 = true := by decide +kernel
  simp only [chkB33_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 26, r2, r3, r4, r5]) - hH (keyL [33, 26, r2, r3, r4, r5]) +
      hV (keyT [33, 26, r2, r3, r4, r5]) - hV (keyB [33, 26, r2, r3, r4, r5]) + FzF zq [33, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_26 :
    ∀ r2, r2 < 64 → allowed (code3 33 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 26, r2, r3, r4, r5]) - hH (keyL [33, 26, r2, r3, r4, r5]) +
      hV (keyT [33, 26, r2, r3, r4, r5]) - hV (keyB [33, 26, r2, r3, r4, r5]) + FzF zq [33, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_26 = true := by decide +kernel
  simp only [chkB33_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 27, r2, r3, r4, r5]) - hH (keyL [33, 27, r2, r3, r4, r5]) +
      hV (keyT [33, 27, r2, r3, r4, r5]) - hV (keyB [33, 27, r2, r3, r4, r5]) + FzF zq [33, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_27 :
    ∀ r2, r2 < 64 → allowed (code3 33 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 27, r2, r3, r4, r5]) - hH (keyL [33, 27, r2, r3, r4, r5]) +
      hV (keyT [33, 27, r2, r3, r4, r5]) - hV (keyB [33, 27, r2, r3, r4, r5]) + FzF zq [33, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_27 = true := by decide +kernel
  simp only [chkB33_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 28, r2, r3, r4, r5]) - hH (keyL [33, 28, r2, r3, r4, r5]) +
      hV (keyT [33, 28, r2, r3, r4, r5]) - hV (keyB [33, 28, r2, r3, r4, r5]) + FzF zq [33, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_28 :
    ∀ r2, r2 < 64 → allowed (code3 33 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 28, r2, r3, r4, r5]) - hH (keyL [33, 28, r2, r3, r4, r5]) +
      hV (keyT [33, 28, r2, r3, r4, r5]) - hV (keyB [33, 28, r2, r3, r4, r5]) + FzF zq [33, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_28 = true := by decide +kernel
  simp only [chkB33_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 29, r2, r3, r4, r5]) - hH (keyL [33, 29, r2, r3, r4, r5]) +
      hV (keyT [33, 29, r2, r3, r4, r5]) - hV (keyB [33, 29, r2, r3, r4, r5]) + FzF zq [33, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_29 :
    ∀ r2, r2 < 64 → allowed (code3 33 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 29, r2, r3, r4, r5]) - hH (keyL [33, 29, r2, r3, r4, r5]) +
      hV (keyT [33, 29, r2, r3, r4, r5]) - hV (keyB [33, 29, r2, r3, r4, r5]) + FzF zq [33, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_29 = true := by decide +kernel
  simp only [chkB33_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 30, r2, r3, r4, r5]) - hH (keyL [33, 30, r2, r3, r4, r5]) +
      hV (keyT [33, 30, r2, r3, r4, r5]) - hV (keyB [33, 30, r2, r3, r4, r5]) + FzF zq [33, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_30 :
    ∀ r2, r2 < 64 → allowed (code3 33 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 30, r2, r3, r4, r5]) - hH (keyL [33, 30, r2, r3, r4, r5]) +
      hV (keyT [33, 30, r2, r3, r4, r5]) - hV (keyB [33, 30, r2, r3, r4, r5]) + FzF zq [33, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_30 = true := by decide +kernel
  simp only [chkB33_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 31, r2, r3, r4, r5]) - hH (keyL [33, 31, r2, r3, r4, r5]) +
      hV (keyT [33, 31, r2, r3, r4, r5]) - hV (keyB [33, 31, r2, r3, r4, r5]) + FzF zq [33, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_31 :
    ∀ r2, r2 < 64 → allowed (code3 33 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 31, r2, r3, r4, r5]) - hH (keyL [33, 31, r2, r3, r4, r5]) +
      hV (keyT [33, 31, r2, r3, r4, r5]) - hV (keyB [33, 31, r2, r3, r4, r5]) + FzF zq [33, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_31 = true := by decide +kernel
  simp only [chkB33_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 32, r2, r3, r4, r5]) - hH (keyL [33, 32, r2, r3, r4, r5]) +
      hV (keyT [33, 32, r2, r3, r4, r5]) - hV (keyB [33, 32, r2, r3, r4, r5]) + FzF zq [33, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_32 :
    ∀ r2, r2 < 64 → allowed (code3 33 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 32, r2, r3, r4, r5]) - hH (keyL [33, 32, r2, r3, r4, r5]) +
      hV (keyT [33, 32, r2, r3, r4, r5]) - hV (keyB [33, 32, r2, r3, r4, r5]) + FzF zq [33, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_32 = true := by decide +kernel
  simp only [chkB33_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 33, r2, r3, r4, r5]) - hH (keyL [33, 33, r2, r3, r4, r5]) +
      hV (keyT [33, 33, r2, r3, r4, r5]) - hV (keyB [33, 33, r2, r3, r4, r5]) + FzF zq [33, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_33 :
    ∀ r2, r2 < 64 → allowed (code3 33 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 33, r2, r3, r4, r5]) - hH (keyL [33, 33, r2, r3, r4, r5]) +
      hV (keyT [33, 33, r2, r3, r4, r5]) - hV (keyB [33, 33, r2, r3, r4, r5]) + FzF zq [33, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_33 = true := by decide +kernel
  simp only [chkB33_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 34, r2, r3, r4, r5]) - hH (keyL [33, 34, r2, r3, r4, r5]) +
      hV (keyT [33, 34, r2, r3, r4, r5]) - hV (keyB [33, 34, r2, r3, r4, r5]) + FzF zq [33, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_34 :
    ∀ r2, r2 < 64 → allowed (code3 33 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 34, r2, r3, r4, r5]) - hH (keyL [33, 34, r2, r3, r4, r5]) +
      hV (keyT [33, 34, r2, r3, r4, r5]) - hV (keyB [33, 34, r2, r3, r4, r5]) + FzF zq [33, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_34 = true := by decide +kernel
  simp only [chkB33_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 35, r2, r3, r4, r5]) - hH (keyL [33, 35, r2, r3, r4, r5]) +
      hV (keyT [33, 35, r2, r3, r4, r5]) - hV (keyB [33, 35, r2, r3, r4, r5]) + FzF zq [33, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_35 :
    ∀ r2, r2 < 64 → allowed (code3 33 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 35, r2, r3, r4, r5]) - hH (keyL [33, 35, r2, r3, r4, r5]) +
      hV (keyT [33, 35, r2, r3, r4, r5]) - hV (keyB [33, 35, r2, r3, r4, r5]) + FzF zq [33, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_35 = true := by decide +kernel
  simp only [chkB33_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 36, r2, r3, r4, r5]) - hH (keyL [33, 36, r2, r3, r4, r5]) +
      hV (keyT [33, 36, r2, r3, r4, r5]) - hV (keyB [33, 36, r2, r3, r4, r5]) + FzF zq [33, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_36 :
    ∀ r2, r2 < 64 → allowed (code3 33 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 36, r2, r3, r4, r5]) - hH (keyL [33, 36, r2, r3, r4, r5]) +
      hV (keyT [33, 36, r2, r3, r4, r5]) - hV (keyB [33, 36, r2, r3, r4, r5]) + FzF zq [33, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_36 = true := by decide +kernel
  simp only [chkB33_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 37, r2, r3, r4, r5]) - hH (keyL [33, 37, r2, r3, r4, r5]) +
      hV (keyT [33, 37, r2, r3, r4, r5]) - hV (keyB [33, 37, r2, r3, r4, r5]) + FzF zq [33, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_37 :
    ∀ r2, r2 < 64 → allowed (code3 33 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 37, r2, r3, r4, r5]) - hH (keyL [33, 37, r2, r3, r4, r5]) +
      hV (keyT [33, 37, r2, r3, r4, r5]) - hV (keyB [33, 37, r2, r3, r4, r5]) + FzF zq [33, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_37 = true := by decide +kernel
  simp only [chkB33_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 38, r2, r3, r4, r5]) - hH (keyL [33, 38, r2, r3, r4, r5]) +
      hV (keyT [33, 38, r2, r3, r4, r5]) - hV (keyB [33, 38, r2, r3, r4, r5]) + FzF zq [33, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_38 :
    ∀ r2, r2 < 64 → allowed (code3 33 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 38, r2, r3, r4, r5]) - hH (keyL [33, 38, r2, r3, r4, r5]) +
      hV (keyT [33, 38, r2, r3, r4, r5]) - hV (keyB [33, 38, r2, r3, r4, r5]) + FzF zq [33, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_38 = true := by decide +kernel
  simp only [chkB33_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 39, r2, r3, r4, r5]) - hH (keyL [33, 39, r2, r3, r4, r5]) +
      hV (keyT [33, 39, r2, r3, r4, r5]) - hV (keyB [33, 39, r2, r3, r4, r5]) + FzF zq [33, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_39 :
    ∀ r2, r2 < 64 → allowed (code3 33 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 39, r2, r3, r4, r5]) - hH (keyL [33, 39, r2, r3, r4, r5]) +
      hV (keyT [33, 39, r2, r3, r4, r5]) - hV (keyB [33, 39, r2, r3, r4, r5]) + FzF zq [33, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_39 = true := by decide +kernel
  simp only [chkB33_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 40, r2, r3, r4, r5]) - hH (keyL [33, 40, r2, r3, r4, r5]) +
      hV (keyT [33, 40, r2, r3, r4, r5]) - hV (keyB [33, 40, r2, r3, r4, r5]) + FzF zq [33, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_40 :
    ∀ r2, r2 < 64 → allowed (code3 33 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 40, r2, r3, r4, r5]) - hH (keyL [33, 40, r2, r3, r4, r5]) +
      hV (keyT [33, 40, r2, r3, r4, r5]) - hV (keyB [33, 40, r2, r3, r4, r5]) + FzF zq [33, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_40 = true := by decide +kernel
  simp only [chkB33_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 41, r2, r3, r4, r5]) - hH (keyL [33, 41, r2, r3, r4, r5]) +
      hV (keyT [33, 41, r2, r3, r4, r5]) - hV (keyB [33, 41, r2, r3, r4, r5]) + FzF zq [33, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_41 :
    ∀ r2, r2 < 64 → allowed (code3 33 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 41, r2, r3, r4, r5]) - hH (keyL [33, 41, r2, r3, r4, r5]) +
      hV (keyT [33, 41, r2, r3, r4, r5]) - hV (keyB [33, 41, r2, r3, r4, r5]) + FzF zq [33, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_41 = true := by decide +kernel
  simp only [chkB33_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 42, r2, r3, r4, r5]) - hH (keyL [33, 42, r2, r3, r4, r5]) +
      hV (keyT [33, 42, r2, r3, r4, r5]) - hV (keyB [33, 42, r2, r3, r4, r5]) + FzF zq [33, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_42 :
    ∀ r2, r2 < 64 → allowed (code3 33 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 42, r2, r3, r4, r5]) - hH (keyL [33, 42, r2, r3, r4, r5]) +
      hV (keyT [33, 42, r2, r3, r4, r5]) - hV (keyB [33, 42, r2, r3, r4, r5]) + FzF zq [33, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_42 = true := by decide +kernel
  simp only [chkB33_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 43, r2, r3, r4, r5]) - hH (keyL [33, 43, r2, r3, r4, r5]) +
      hV (keyT [33, 43, r2, r3, r4, r5]) - hV (keyB [33, 43, r2, r3, r4, r5]) + FzF zq [33, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_43 :
    ∀ r2, r2 < 64 → allowed (code3 33 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 43, r2, r3, r4, r5]) - hH (keyL [33, 43, r2, r3, r4, r5]) +
      hV (keyT [33, 43, r2, r3, r4, r5]) - hV (keyB [33, 43, r2, r3, r4, r5]) + FzF zq [33, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_43 = true := by decide +kernel
  simp only [chkB33_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 44, r2, r3, r4, r5]) - hH (keyL [33, 44, r2, r3, r4, r5]) +
      hV (keyT [33, 44, r2, r3, r4, r5]) - hV (keyB [33, 44, r2, r3, r4, r5]) + FzF zq [33, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_44 :
    ∀ r2, r2 < 64 → allowed (code3 33 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 44, r2, r3, r4, r5]) - hH (keyL [33, 44, r2, r3, r4, r5]) +
      hV (keyT [33, 44, r2, r3, r4, r5]) - hV (keyB [33, 44, r2, r3, r4, r5]) + FzF zq [33, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_44 = true := by decide +kernel
  simp only [chkB33_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 45, r2, r3, r4, r5]) - hH (keyL [33, 45, r2, r3, r4, r5]) +
      hV (keyT [33, 45, r2, r3, r4, r5]) - hV (keyB [33, 45, r2, r3, r4, r5]) + FzF zq [33, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_45 :
    ∀ r2, r2 < 64 → allowed (code3 33 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 45, r2, r3, r4, r5]) - hH (keyL [33, 45, r2, r3, r4, r5]) +
      hV (keyT [33, 45, r2, r3, r4, r5]) - hV (keyB [33, 45, r2, r3, r4, r5]) + FzF zq [33, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_45 = true := by decide +kernel
  simp only [chkB33_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 46, r2, r3, r4, r5]) - hH (keyL [33, 46, r2, r3, r4, r5]) +
      hV (keyT [33, 46, r2, r3, r4, r5]) - hV (keyB [33, 46, r2, r3, r4, r5]) + FzF zq [33, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_46 :
    ∀ r2, r2 < 64 → allowed (code3 33 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 46, r2, r3, r4, r5]) - hH (keyL [33, 46, r2, r3, r4, r5]) +
      hV (keyT [33, 46, r2, r3, r4, r5]) - hV (keyB [33, 46, r2, r3, r4, r5]) + FzF zq [33, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_46 = true := by decide +kernel
  simp only [chkB33_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 47, r2, r3, r4, r5]) - hH (keyL [33, 47, r2, r3, r4, r5]) +
      hV (keyT [33, 47, r2, r3, r4, r5]) - hV (keyB [33, 47, r2, r3, r4, r5]) + FzF zq [33, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_47 :
    ∀ r2, r2 < 64 → allowed (code3 33 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 47, r2, r3, r4, r5]) - hH (keyL [33, 47, r2, r3, r4, r5]) +
      hV (keyT [33, 47, r2, r3, r4, r5]) - hV (keyB [33, 47, r2, r3, r4, r5]) + FzF zq [33, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_47 = true := by decide +kernel
  simp only [chkB33_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 48, r2, r3, r4, r5]) - hH (keyL [33, 48, r2, r3, r4, r5]) +
      hV (keyT [33, 48, r2, r3, r4, r5]) - hV (keyB [33, 48, r2, r3, r4, r5]) + FzF zq [33, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_48 :
    ∀ r2, r2 < 64 → allowed (code3 33 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 48, r2, r3, r4, r5]) - hH (keyL [33, 48, r2, r3, r4, r5]) +
      hV (keyT [33, 48, r2, r3, r4, r5]) - hV (keyB [33, 48, r2, r3, r4, r5]) + FzF zq [33, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_48 = true := by decide +kernel
  simp only [chkB33_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 49, r2, r3, r4, r5]) - hH (keyL [33, 49, r2, r3, r4, r5]) +
      hV (keyT [33, 49, r2, r3, r4, r5]) - hV (keyB [33, 49, r2, r3, r4, r5]) + FzF zq [33, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_49 :
    ∀ r2, r2 < 64 → allowed (code3 33 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 49, r2, r3, r4, r5]) - hH (keyL [33, 49, r2, r3, r4, r5]) +
      hV (keyT [33, 49, r2, r3, r4, r5]) - hV (keyB [33, 49, r2, r3, r4, r5]) + FzF zq [33, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_49 = true := by decide +kernel
  simp only [chkB33_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 50, r2, r3, r4, r5]) - hH (keyL [33, 50, r2, r3, r4, r5]) +
      hV (keyT [33, 50, r2, r3, r4, r5]) - hV (keyB [33, 50, r2, r3, r4, r5]) + FzF zq [33, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_50 :
    ∀ r2, r2 < 64 → allowed (code3 33 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 50, r2, r3, r4, r5]) - hH (keyL [33, 50, r2, r3, r4, r5]) +
      hV (keyT [33, 50, r2, r3, r4, r5]) - hV (keyB [33, 50, r2, r3, r4, r5]) + FzF zq [33, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_50 = true := by decide +kernel
  simp only [chkB33_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 51, r2, r3, r4, r5]) - hH (keyL [33, 51, r2, r3, r4, r5]) +
      hV (keyT [33, 51, r2, r3, r4, r5]) - hV (keyB [33, 51, r2, r3, r4, r5]) + FzF zq [33, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_51 :
    ∀ r2, r2 < 64 → allowed (code3 33 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 51, r2, r3, r4, r5]) - hH (keyL [33, 51, r2, r3, r4, r5]) +
      hV (keyT [33, 51, r2, r3, r4, r5]) - hV (keyB [33, 51, r2, r3, r4, r5]) + FzF zq [33, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_51 = true := by decide +kernel
  simp only [chkB33_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 52, r2, r3, r4, r5]) - hH (keyL [33, 52, r2, r3, r4, r5]) +
      hV (keyT [33, 52, r2, r3, r4, r5]) - hV (keyB [33, 52, r2, r3, r4, r5]) + FzF zq [33, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_52 :
    ∀ r2, r2 < 64 → allowed (code3 33 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 52, r2, r3, r4, r5]) - hH (keyL [33, 52, r2, r3, r4, r5]) +
      hV (keyT [33, 52, r2, r3, r4, r5]) - hV (keyB [33, 52, r2, r3, r4, r5]) + FzF zq [33, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_52 = true := by decide +kernel
  simp only [chkB33_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 53, r2, r3, r4, r5]) - hH (keyL [33, 53, r2, r3, r4, r5]) +
      hV (keyT [33, 53, r2, r3, r4, r5]) - hV (keyB [33, 53, r2, r3, r4, r5]) + FzF zq [33, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_53 :
    ∀ r2, r2 < 64 → allowed (code3 33 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 53, r2, r3, r4, r5]) - hH (keyL [33, 53, r2, r3, r4, r5]) +
      hV (keyT [33, 53, r2, r3, r4, r5]) - hV (keyB [33, 53, r2, r3, r4, r5]) + FzF zq [33, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_53 = true := by decide +kernel
  simp only [chkB33_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 54, r2, r3, r4, r5]) - hH (keyL [33, 54, r2, r3, r4, r5]) +
      hV (keyT [33, 54, r2, r3, r4, r5]) - hV (keyB [33, 54, r2, r3, r4, r5]) + FzF zq [33, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_54 :
    ∀ r2, r2 < 64 → allowed (code3 33 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 54, r2, r3, r4, r5]) - hH (keyL [33, 54, r2, r3, r4, r5]) +
      hV (keyT [33, 54, r2, r3, r4, r5]) - hV (keyB [33, 54, r2, r3, r4, r5]) + FzF zq [33, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_54 = true := by decide +kernel
  simp only [chkB33_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 55, r2, r3, r4, r5]) - hH (keyL [33, 55, r2, r3, r4, r5]) +
      hV (keyT [33, 55, r2, r3, r4, r5]) - hV (keyB [33, 55, r2, r3, r4, r5]) + FzF zq [33, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_55 :
    ∀ r2, r2 < 64 → allowed (code3 33 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 55, r2, r3, r4, r5]) - hH (keyL [33, 55, r2, r3, r4, r5]) +
      hV (keyT [33, 55, r2, r3, r4, r5]) - hV (keyB [33, 55, r2, r3, r4, r5]) + FzF zq [33, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_55 = true := by decide +kernel
  simp only [chkB33_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 56, r2, r3, r4, r5]) - hH (keyL [33, 56, r2, r3, r4, r5]) +
      hV (keyT [33, 56, r2, r3, r4, r5]) - hV (keyB [33, 56, r2, r3, r4, r5]) + FzF zq [33, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_56 :
    ∀ r2, r2 < 64 → allowed (code3 33 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 56, r2, r3, r4, r5]) - hH (keyL [33, 56, r2, r3, r4, r5]) +
      hV (keyT [33, 56, r2, r3, r4, r5]) - hV (keyB [33, 56, r2, r3, r4, r5]) + FzF zq [33, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_56 = true := by decide +kernel
  simp only [chkB33_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 57, r2, r3, r4, r5]) - hH (keyL [33, 57, r2, r3, r4, r5]) +
      hV (keyT [33, 57, r2, r3, r4, r5]) - hV (keyB [33, 57, r2, r3, r4, r5]) + FzF zq [33, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_57 :
    ∀ r2, r2 < 64 → allowed (code3 33 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 57, r2, r3, r4, r5]) - hH (keyL [33, 57, r2, r3, r4, r5]) +
      hV (keyT [33, 57, r2, r3, r4, r5]) - hV (keyB [33, 57, r2, r3, r4, r5]) + FzF zq [33, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_57 = true := by decide +kernel
  simp only [chkB33_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 58, r2, r3, r4, r5]) - hH (keyL [33, 58, r2, r3, r4, r5]) +
      hV (keyT [33, 58, r2, r3, r4, r5]) - hV (keyB [33, 58, r2, r3, r4, r5]) + FzF zq [33, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_58 :
    ∀ r2, r2 < 64 → allowed (code3 33 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 58, r2, r3, r4, r5]) - hH (keyL [33, 58, r2, r3, r4, r5]) +
      hV (keyT [33, 58, r2, r3, r4, r5]) - hV (keyB [33, 58, r2, r3, r4, r5]) + FzF zq [33, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_58 = true := by decide +kernel
  simp only [chkB33_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 59, r2, r3, r4, r5]) - hH (keyL [33, 59, r2, r3, r4, r5]) +
      hV (keyT [33, 59, r2, r3, r4, r5]) - hV (keyB [33, 59, r2, r3, r4, r5]) + FzF zq [33, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_59 :
    ∀ r2, r2 < 64 → allowed (code3 33 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 59, r2, r3, r4, r5]) - hH (keyL [33, 59, r2, r3, r4, r5]) +
      hV (keyT [33, 59, r2, r3, r4, r5]) - hV (keyB [33, 59, r2, r3, r4, r5]) + FzF zq [33, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_59 = true := by decide +kernel
  simp only [chkB33_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 60, r2, r3, r4, r5]) - hH (keyL [33, 60, r2, r3, r4, r5]) +
      hV (keyT [33, 60, r2, r3, r4, r5]) - hV (keyB [33, 60, r2, r3, r4, r5]) + FzF zq [33, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_60 :
    ∀ r2, r2 < 64 → allowed (code3 33 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 60, r2, r3, r4, r5]) - hH (keyL [33, 60, r2, r3, r4, r5]) +
      hV (keyT [33, 60, r2, r3, r4, r5]) - hV (keyB [33, 60, r2, r3, r4, r5]) + FzF zq [33, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_60 = true := by decide +kernel
  simp only [chkB33_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 61, r2, r3, r4, r5]) - hH (keyL [33, 61, r2, r3, r4, r5]) +
      hV (keyT [33, 61, r2, r3, r4, r5]) - hV (keyB [33, 61, r2, r3, r4, r5]) + FzF zq [33, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_61 :
    ∀ r2, r2 < 64 → allowed (code3 33 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 61, r2, r3, r4, r5]) - hH (keyL [33, 61, r2, r3, r4, r5]) +
      hV (keyT [33, 61, r2, r3, r4, r5]) - hV (keyB [33, 61, r2, r3, r4, r5]) + FzF zq [33, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_61 = true := by decide +kernel
  simp only [chkB33_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 62, r2, r3, r4, r5]) - hH (keyL [33, 62, r2, r3, r4, r5]) +
      hV (keyT [33, 62, r2, r3, r4, r5]) - hV (keyB [33, 62, r2, r3, r4, r5]) + FzF zq [33, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_62 :
    ∀ r2, r2 < 64 → allowed (code3 33 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 62, r2, r3, r4, r5]) - hH (keyL [33, 62, r2, r3, r4, r5]) +
      hV (keyT [33, 62, r2, r3, r4, r5]) - hV (keyB [33, 62, r2, r3, r4, r5]) + FzF zq [33, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_62 = true := by decide +kernel
  simp only [chkB33_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB33_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 33 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [33, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 63, r2, r3, r4, r5]) - hH (keyL [33, 63, r2, r3, r4, r5]) +
      hV (keyT [33, 63, r2, r3, r4, r5]) - hV (keyB [33, 63, r2, r3, r4, r5]) + FzF zq [33, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk33_63 :
    ∀ r2, r2 < 64 → allowed (code3 33 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, 63, r2, r3, r4, r5]) - hH (keyL [33, 63, r2, r3, r4, r5]) +
      hV (keyT [33, 63, r2, r3, r4, r5]) - hV (keyB [33, 63, r2, r3, r4, r5]) + FzF zq [33, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB33_63 = true := by decide +kernel
  simp only [chkB33_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 33 satisfies the certificate inequality. -/
theorem chk33 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 33 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [33, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [33, r1, r2, r3, r4, r5]) - hH (keyL [33, r1, r2, r3, r4, r5]) +
      hV (keyT [33, r1, r2, r3, r4, r5]) - hV (keyB [33, r1, r2, r3, r4, r5]) + FzF zq [33, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk33_0
  · exact chk33_1
  · exact chk33_2
  · exact chk33_3
  · exact chk33_4
  · exact chk33_5
  · exact chk33_6
  · exact chk33_7
  · exact chk33_8
  · exact chk33_9
  · exact chk33_10
  · exact chk33_11
  · exact chk33_12
  · exact chk33_13
  · exact chk33_14
  · exact chk33_15
  · exact chk33_16
  · exact chk33_17
  · exact chk33_18
  · exact chk33_19
  · exact chk33_20
  · exact chk33_21
  · exact chk33_22
  · exact chk33_23
  · exact chk33_24
  · exact chk33_25
  · exact chk33_26
  · exact chk33_27
  · exact chk33_28
  · exact chk33_29
  · exact chk33_30
  · exact chk33_31
  · exact chk33_32
  · exact chk33_33
  · exact chk33_34
  · exact chk33_35
  · exact chk33_36
  · exact chk33_37
  · exact chk33_38
  · exact chk33_39
  · exact chk33_40
  · exact chk33_41
  · exact chk33_42
  · exact chk33_43
  · exact chk33_44
  · exact chk33_45
  · exact chk33_46
  · exact chk33_47
  · exact chk33_48
  · exact chk33_49
  · exact chk33_50
  · exact chk33_51
  · exact chk33_52
  · exact chk33_53
  · exact chk33_54
  · exact chk33_55
  · exact chk33_56
  · exact chk33_57
  · exact chk33_58
  · exact chk33_59
  · exact chk33_60
  · exact chk33_61
  · exact chk33_62
  · exact chk33_63

end ThinCoupled.Proto6
