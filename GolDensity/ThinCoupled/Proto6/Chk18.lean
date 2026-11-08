import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB18_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 0, r2, r3, r4, r5]) - hH (keyL [18, 0, r2, r3, r4, r5]) +
      hV (keyT [18, 0, r2, r3, r4, r5]) - hV (keyB [18, 0, r2, r3, r4, r5]) + FzF zq [18, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_0 :
    ∀ r2, r2 < 64 → allowed (code3 18 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 0, r2, r3, r4, r5]) - hH (keyL [18, 0, r2, r3, r4, r5]) +
      hV (keyT [18, 0, r2, r3, r4, r5]) - hV (keyB [18, 0, r2, r3, r4, r5]) + FzF zq [18, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_0 = true := by decide +kernel
  simp only [chkB18_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 1, r2, r3, r4, r5]) - hH (keyL [18, 1, r2, r3, r4, r5]) +
      hV (keyT [18, 1, r2, r3, r4, r5]) - hV (keyB [18, 1, r2, r3, r4, r5]) + FzF zq [18, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_1 :
    ∀ r2, r2 < 64 → allowed (code3 18 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 1, r2, r3, r4, r5]) - hH (keyL [18, 1, r2, r3, r4, r5]) +
      hV (keyT [18, 1, r2, r3, r4, r5]) - hV (keyB [18, 1, r2, r3, r4, r5]) + FzF zq [18, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_1 = true := by decide +kernel
  simp only [chkB18_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 2, r2, r3, r4, r5]) - hH (keyL [18, 2, r2, r3, r4, r5]) +
      hV (keyT [18, 2, r2, r3, r4, r5]) - hV (keyB [18, 2, r2, r3, r4, r5]) + FzF zq [18, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_2 :
    ∀ r2, r2 < 64 → allowed (code3 18 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 2, r2, r3, r4, r5]) - hH (keyL [18, 2, r2, r3, r4, r5]) +
      hV (keyT [18, 2, r2, r3, r4, r5]) - hV (keyB [18, 2, r2, r3, r4, r5]) + FzF zq [18, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_2 = true := by decide +kernel
  simp only [chkB18_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 3, r2, r3, r4, r5]) - hH (keyL [18, 3, r2, r3, r4, r5]) +
      hV (keyT [18, 3, r2, r3, r4, r5]) - hV (keyB [18, 3, r2, r3, r4, r5]) + FzF zq [18, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_3 :
    ∀ r2, r2 < 64 → allowed (code3 18 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 3, r2, r3, r4, r5]) - hH (keyL [18, 3, r2, r3, r4, r5]) +
      hV (keyT [18, 3, r2, r3, r4, r5]) - hV (keyB [18, 3, r2, r3, r4, r5]) + FzF zq [18, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_3 = true := by decide +kernel
  simp only [chkB18_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 4, r2, r3, r4, r5]) - hH (keyL [18, 4, r2, r3, r4, r5]) +
      hV (keyT [18, 4, r2, r3, r4, r5]) - hV (keyB [18, 4, r2, r3, r4, r5]) + FzF zq [18, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_4 :
    ∀ r2, r2 < 64 → allowed (code3 18 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 4, r2, r3, r4, r5]) - hH (keyL [18, 4, r2, r3, r4, r5]) +
      hV (keyT [18, 4, r2, r3, r4, r5]) - hV (keyB [18, 4, r2, r3, r4, r5]) + FzF zq [18, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_4 = true := by decide +kernel
  simp only [chkB18_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 5, r2, r3, r4, r5]) - hH (keyL [18, 5, r2, r3, r4, r5]) +
      hV (keyT [18, 5, r2, r3, r4, r5]) - hV (keyB [18, 5, r2, r3, r4, r5]) + FzF zq [18, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_5 :
    ∀ r2, r2 < 64 → allowed (code3 18 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 5, r2, r3, r4, r5]) - hH (keyL [18, 5, r2, r3, r4, r5]) +
      hV (keyT [18, 5, r2, r3, r4, r5]) - hV (keyB [18, 5, r2, r3, r4, r5]) + FzF zq [18, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_5 = true := by decide +kernel
  simp only [chkB18_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 6, r2, r3, r4, r5]) - hH (keyL [18, 6, r2, r3, r4, r5]) +
      hV (keyT [18, 6, r2, r3, r4, r5]) - hV (keyB [18, 6, r2, r3, r4, r5]) + FzF zq [18, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_6 :
    ∀ r2, r2 < 64 → allowed (code3 18 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 6, r2, r3, r4, r5]) - hH (keyL [18, 6, r2, r3, r4, r5]) +
      hV (keyT [18, 6, r2, r3, r4, r5]) - hV (keyB [18, 6, r2, r3, r4, r5]) + FzF zq [18, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_6 = true := by decide +kernel
  simp only [chkB18_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 7, r2, r3, r4, r5]) - hH (keyL [18, 7, r2, r3, r4, r5]) +
      hV (keyT [18, 7, r2, r3, r4, r5]) - hV (keyB [18, 7, r2, r3, r4, r5]) + FzF zq [18, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_7 :
    ∀ r2, r2 < 64 → allowed (code3 18 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 7, r2, r3, r4, r5]) - hH (keyL [18, 7, r2, r3, r4, r5]) +
      hV (keyT [18, 7, r2, r3, r4, r5]) - hV (keyB [18, 7, r2, r3, r4, r5]) + FzF zq [18, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_7 = true := by decide +kernel
  simp only [chkB18_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 8, r2, r3, r4, r5]) - hH (keyL [18, 8, r2, r3, r4, r5]) +
      hV (keyT [18, 8, r2, r3, r4, r5]) - hV (keyB [18, 8, r2, r3, r4, r5]) + FzF zq [18, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_8 :
    ∀ r2, r2 < 64 → allowed (code3 18 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 8, r2, r3, r4, r5]) - hH (keyL [18, 8, r2, r3, r4, r5]) +
      hV (keyT [18, 8, r2, r3, r4, r5]) - hV (keyB [18, 8, r2, r3, r4, r5]) + FzF zq [18, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_8 = true := by decide +kernel
  simp only [chkB18_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 9, r2, r3, r4, r5]) - hH (keyL [18, 9, r2, r3, r4, r5]) +
      hV (keyT [18, 9, r2, r3, r4, r5]) - hV (keyB [18, 9, r2, r3, r4, r5]) + FzF zq [18, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_9 :
    ∀ r2, r2 < 64 → allowed (code3 18 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 9, r2, r3, r4, r5]) - hH (keyL [18, 9, r2, r3, r4, r5]) +
      hV (keyT [18, 9, r2, r3, r4, r5]) - hV (keyB [18, 9, r2, r3, r4, r5]) + FzF zq [18, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_9 = true := by decide +kernel
  simp only [chkB18_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 10, r2, r3, r4, r5]) - hH (keyL [18, 10, r2, r3, r4, r5]) +
      hV (keyT [18, 10, r2, r3, r4, r5]) - hV (keyB [18, 10, r2, r3, r4, r5]) + FzF zq [18, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_10 :
    ∀ r2, r2 < 64 → allowed (code3 18 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 10, r2, r3, r4, r5]) - hH (keyL [18, 10, r2, r3, r4, r5]) +
      hV (keyT [18, 10, r2, r3, r4, r5]) - hV (keyB [18, 10, r2, r3, r4, r5]) + FzF zq [18, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_10 = true := by decide +kernel
  simp only [chkB18_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 11, r2, r3, r4, r5]) - hH (keyL [18, 11, r2, r3, r4, r5]) +
      hV (keyT [18, 11, r2, r3, r4, r5]) - hV (keyB [18, 11, r2, r3, r4, r5]) + FzF zq [18, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_11 :
    ∀ r2, r2 < 64 → allowed (code3 18 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 11, r2, r3, r4, r5]) - hH (keyL [18, 11, r2, r3, r4, r5]) +
      hV (keyT [18, 11, r2, r3, r4, r5]) - hV (keyB [18, 11, r2, r3, r4, r5]) + FzF zq [18, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_11 = true := by decide +kernel
  simp only [chkB18_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 12, r2, r3, r4, r5]) - hH (keyL [18, 12, r2, r3, r4, r5]) +
      hV (keyT [18, 12, r2, r3, r4, r5]) - hV (keyB [18, 12, r2, r3, r4, r5]) + FzF zq [18, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_12 :
    ∀ r2, r2 < 64 → allowed (code3 18 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 12, r2, r3, r4, r5]) - hH (keyL [18, 12, r2, r3, r4, r5]) +
      hV (keyT [18, 12, r2, r3, r4, r5]) - hV (keyB [18, 12, r2, r3, r4, r5]) + FzF zq [18, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_12 = true := by decide +kernel
  simp only [chkB18_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 13, r2, r3, r4, r5]) - hH (keyL [18, 13, r2, r3, r4, r5]) +
      hV (keyT [18, 13, r2, r3, r4, r5]) - hV (keyB [18, 13, r2, r3, r4, r5]) + FzF zq [18, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_13 :
    ∀ r2, r2 < 64 → allowed (code3 18 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 13, r2, r3, r4, r5]) - hH (keyL [18, 13, r2, r3, r4, r5]) +
      hV (keyT [18, 13, r2, r3, r4, r5]) - hV (keyB [18, 13, r2, r3, r4, r5]) + FzF zq [18, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_13 = true := by decide +kernel
  simp only [chkB18_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 14, r2, r3, r4, r5]) - hH (keyL [18, 14, r2, r3, r4, r5]) +
      hV (keyT [18, 14, r2, r3, r4, r5]) - hV (keyB [18, 14, r2, r3, r4, r5]) + FzF zq [18, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_14 :
    ∀ r2, r2 < 64 → allowed (code3 18 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 14, r2, r3, r4, r5]) - hH (keyL [18, 14, r2, r3, r4, r5]) +
      hV (keyT [18, 14, r2, r3, r4, r5]) - hV (keyB [18, 14, r2, r3, r4, r5]) + FzF zq [18, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_14 = true := by decide +kernel
  simp only [chkB18_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 15, r2, r3, r4, r5]) - hH (keyL [18, 15, r2, r3, r4, r5]) +
      hV (keyT [18, 15, r2, r3, r4, r5]) - hV (keyB [18, 15, r2, r3, r4, r5]) + FzF zq [18, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_15 :
    ∀ r2, r2 < 64 → allowed (code3 18 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 15, r2, r3, r4, r5]) - hH (keyL [18, 15, r2, r3, r4, r5]) +
      hV (keyT [18, 15, r2, r3, r4, r5]) - hV (keyB [18, 15, r2, r3, r4, r5]) + FzF zq [18, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_15 = true := by decide +kernel
  simp only [chkB18_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 16, r2, r3, r4, r5]) - hH (keyL [18, 16, r2, r3, r4, r5]) +
      hV (keyT [18, 16, r2, r3, r4, r5]) - hV (keyB [18, 16, r2, r3, r4, r5]) + FzF zq [18, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_16 :
    ∀ r2, r2 < 64 → allowed (code3 18 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 16, r2, r3, r4, r5]) - hH (keyL [18, 16, r2, r3, r4, r5]) +
      hV (keyT [18, 16, r2, r3, r4, r5]) - hV (keyB [18, 16, r2, r3, r4, r5]) + FzF zq [18, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_16 = true := by decide +kernel
  simp only [chkB18_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 17, r2, r3, r4, r5]) - hH (keyL [18, 17, r2, r3, r4, r5]) +
      hV (keyT [18, 17, r2, r3, r4, r5]) - hV (keyB [18, 17, r2, r3, r4, r5]) + FzF zq [18, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_17 :
    ∀ r2, r2 < 64 → allowed (code3 18 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 17, r2, r3, r4, r5]) - hH (keyL [18, 17, r2, r3, r4, r5]) +
      hV (keyT [18, 17, r2, r3, r4, r5]) - hV (keyB [18, 17, r2, r3, r4, r5]) + FzF zq [18, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_17 = true := by decide +kernel
  simp only [chkB18_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 18, r2, r3, r4, r5]) - hH (keyL [18, 18, r2, r3, r4, r5]) +
      hV (keyT [18, 18, r2, r3, r4, r5]) - hV (keyB [18, 18, r2, r3, r4, r5]) + FzF zq [18, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_18 :
    ∀ r2, r2 < 64 → allowed (code3 18 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 18, r2, r3, r4, r5]) - hH (keyL [18, 18, r2, r3, r4, r5]) +
      hV (keyT [18, 18, r2, r3, r4, r5]) - hV (keyB [18, 18, r2, r3, r4, r5]) + FzF zq [18, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_18 = true := by decide +kernel
  simp only [chkB18_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 19, r2, r3, r4, r5]) - hH (keyL [18, 19, r2, r3, r4, r5]) +
      hV (keyT [18, 19, r2, r3, r4, r5]) - hV (keyB [18, 19, r2, r3, r4, r5]) + FzF zq [18, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_19 :
    ∀ r2, r2 < 64 → allowed (code3 18 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 19, r2, r3, r4, r5]) - hH (keyL [18, 19, r2, r3, r4, r5]) +
      hV (keyT [18, 19, r2, r3, r4, r5]) - hV (keyB [18, 19, r2, r3, r4, r5]) + FzF zq [18, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_19 = true := by decide +kernel
  simp only [chkB18_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 20, r2, r3, r4, r5]) - hH (keyL [18, 20, r2, r3, r4, r5]) +
      hV (keyT [18, 20, r2, r3, r4, r5]) - hV (keyB [18, 20, r2, r3, r4, r5]) + FzF zq [18, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_20 :
    ∀ r2, r2 < 64 → allowed (code3 18 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 20, r2, r3, r4, r5]) - hH (keyL [18, 20, r2, r3, r4, r5]) +
      hV (keyT [18, 20, r2, r3, r4, r5]) - hV (keyB [18, 20, r2, r3, r4, r5]) + FzF zq [18, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_20 = true := by decide +kernel
  simp only [chkB18_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 21, r2, r3, r4, r5]) - hH (keyL [18, 21, r2, r3, r4, r5]) +
      hV (keyT [18, 21, r2, r3, r4, r5]) - hV (keyB [18, 21, r2, r3, r4, r5]) + FzF zq [18, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_21 :
    ∀ r2, r2 < 64 → allowed (code3 18 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 21, r2, r3, r4, r5]) - hH (keyL [18, 21, r2, r3, r4, r5]) +
      hV (keyT [18, 21, r2, r3, r4, r5]) - hV (keyB [18, 21, r2, r3, r4, r5]) + FzF zq [18, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_21 = true := by decide +kernel
  simp only [chkB18_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 22, r2, r3, r4, r5]) - hH (keyL [18, 22, r2, r3, r4, r5]) +
      hV (keyT [18, 22, r2, r3, r4, r5]) - hV (keyB [18, 22, r2, r3, r4, r5]) + FzF zq [18, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_22 :
    ∀ r2, r2 < 64 → allowed (code3 18 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 22, r2, r3, r4, r5]) - hH (keyL [18, 22, r2, r3, r4, r5]) +
      hV (keyT [18, 22, r2, r3, r4, r5]) - hV (keyB [18, 22, r2, r3, r4, r5]) + FzF zq [18, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_22 = true := by decide +kernel
  simp only [chkB18_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 23, r2, r3, r4, r5]) - hH (keyL [18, 23, r2, r3, r4, r5]) +
      hV (keyT [18, 23, r2, r3, r4, r5]) - hV (keyB [18, 23, r2, r3, r4, r5]) + FzF zq [18, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_23 :
    ∀ r2, r2 < 64 → allowed (code3 18 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 23, r2, r3, r4, r5]) - hH (keyL [18, 23, r2, r3, r4, r5]) +
      hV (keyT [18, 23, r2, r3, r4, r5]) - hV (keyB [18, 23, r2, r3, r4, r5]) + FzF zq [18, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_23 = true := by decide +kernel
  simp only [chkB18_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 24, r2, r3, r4, r5]) - hH (keyL [18, 24, r2, r3, r4, r5]) +
      hV (keyT [18, 24, r2, r3, r4, r5]) - hV (keyB [18, 24, r2, r3, r4, r5]) + FzF zq [18, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_24 :
    ∀ r2, r2 < 64 → allowed (code3 18 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 24, r2, r3, r4, r5]) - hH (keyL [18, 24, r2, r3, r4, r5]) +
      hV (keyT [18, 24, r2, r3, r4, r5]) - hV (keyB [18, 24, r2, r3, r4, r5]) + FzF zq [18, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_24 = true := by decide +kernel
  simp only [chkB18_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 25, r2, r3, r4, r5]) - hH (keyL [18, 25, r2, r3, r4, r5]) +
      hV (keyT [18, 25, r2, r3, r4, r5]) - hV (keyB [18, 25, r2, r3, r4, r5]) + FzF zq [18, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_25 :
    ∀ r2, r2 < 64 → allowed (code3 18 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 25, r2, r3, r4, r5]) - hH (keyL [18, 25, r2, r3, r4, r5]) +
      hV (keyT [18, 25, r2, r3, r4, r5]) - hV (keyB [18, 25, r2, r3, r4, r5]) + FzF zq [18, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_25 = true := by decide +kernel
  simp only [chkB18_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 26, r2, r3, r4, r5]) - hH (keyL [18, 26, r2, r3, r4, r5]) +
      hV (keyT [18, 26, r2, r3, r4, r5]) - hV (keyB [18, 26, r2, r3, r4, r5]) + FzF zq [18, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_26 :
    ∀ r2, r2 < 64 → allowed (code3 18 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 26, r2, r3, r4, r5]) - hH (keyL [18, 26, r2, r3, r4, r5]) +
      hV (keyT [18, 26, r2, r3, r4, r5]) - hV (keyB [18, 26, r2, r3, r4, r5]) + FzF zq [18, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_26 = true := by decide +kernel
  simp only [chkB18_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 27, r2, r3, r4, r5]) - hH (keyL [18, 27, r2, r3, r4, r5]) +
      hV (keyT [18, 27, r2, r3, r4, r5]) - hV (keyB [18, 27, r2, r3, r4, r5]) + FzF zq [18, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_27 :
    ∀ r2, r2 < 64 → allowed (code3 18 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 27, r2, r3, r4, r5]) - hH (keyL [18, 27, r2, r3, r4, r5]) +
      hV (keyT [18, 27, r2, r3, r4, r5]) - hV (keyB [18, 27, r2, r3, r4, r5]) + FzF zq [18, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_27 = true := by decide +kernel
  simp only [chkB18_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 28, r2, r3, r4, r5]) - hH (keyL [18, 28, r2, r3, r4, r5]) +
      hV (keyT [18, 28, r2, r3, r4, r5]) - hV (keyB [18, 28, r2, r3, r4, r5]) + FzF zq [18, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_28 :
    ∀ r2, r2 < 64 → allowed (code3 18 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 28, r2, r3, r4, r5]) - hH (keyL [18, 28, r2, r3, r4, r5]) +
      hV (keyT [18, 28, r2, r3, r4, r5]) - hV (keyB [18, 28, r2, r3, r4, r5]) + FzF zq [18, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_28 = true := by decide +kernel
  simp only [chkB18_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 29, r2, r3, r4, r5]) - hH (keyL [18, 29, r2, r3, r4, r5]) +
      hV (keyT [18, 29, r2, r3, r4, r5]) - hV (keyB [18, 29, r2, r3, r4, r5]) + FzF zq [18, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_29 :
    ∀ r2, r2 < 64 → allowed (code3 18 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 29, r2, r3, r4, r5]) - hH (keyL [18, 29, r2, r3, r4, r5]) +
      hV (keyT [18, 29, r2, r3, r4, r5]) - hV (keyB [18, 29, r2, r3, r4, r5]) + FzF zq [18, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_29 = true := by decide +kernel
  simp only [chkB18_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 30, r2, r3, r4, r5]) - hH (keyL [18, 30, r2, r3, r4, r5]) +
      hV (keyT [18, 30, r2, r3, r4, r5]) - hV (keyB [18, 30, r2, r3, r4, r5]) + FzF zq [18, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_30 :
    ∀ r2, r2 < 64 → allowed (code3 18 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 30, r2, r3, r4, r5]) - hH (keyL [18, 30, r2, r3, r4, r5]) +
      hV (keyT [18, 30, r2, r3, r4, r5]) - hV (keyB [18, 30, r2, r3, r4, r5]) + FzF zq [18, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_30 = true := by decide +kernel
  simp only [chkB18_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 31, r2, r3, r4, r5]) - hH (keyL [18, 31, r2, r3, r4, r5]) +
      hV (keyT [18, 31, r2, r3, r4, r5]) - hV (keyB [18, 31, r2, r3, r4, r5]) + FzF zq [18, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_31 :
    ∀ r2, r2 < 64 → allowed (code3 18 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 31, r2, r3, r4, r5]) - hH (keyL [18, 31, r2, r3, r4, r5]) +
      hV (keyT [18, 31, r2, r3, r4, r5]) - hV (keyB [18, 31, r2, r3, r4, r5]) + FzF zq [18, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_31 = true := by decide +kernel
  simp only [chkB18_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 32, r2, r3, r4, r5]) - hH (keyL [18, 32, r2, r3, r4, r5]) +
      hV (keyT [18, 32, r2, r3, r4, r5]) - hV (keyB [18, 32, r2, r3, r4, r5]) + FzF zq [18, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_32 :
    ∀ r2, r2 < 64 → allowed (code3 18 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 32, r2, r3, r4, r5]) - hH (keyL [18, 32, r2, r3, r4, r5]) +
      hV (keyT [18, 32, r2, r3, r4, r5]) - hV (keyB [18, 32, r2, r3, r4, r5]) + FzF zq [18, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_32 = true := by decide +kernel
  simp only [chkB18_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 33, r2, r3, r4, r5]) - hH (keyL [18, 33, r2, r3, r4, r5]) +
      hV (keyT [18, 33, r2, r3, r4, r5]) - hV (keyB [18, 33, r2, r3, r4, r5]) + FzF zq [18, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_33 :
    ∀ r2, r2 < 64 → allowed (code3 18 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 33, r2, r3, r4, r5]) - hH (keyL [18, 33, r2, r3, r4, r5]) +
      hV (keyT [18, 33, r2, r3, r4, r5]) - hV (keyB [18, 33, r2, r3, r4, r5]) + FzF zq [18, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_33 = true := by decide +kernel
  simp only [chkB18_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 34, r2, r3, r4, r5]) - hH (keyL [18, 34, r2, r3, r4, r5]) +
      hV (keyT [18, 34, r2, r3, r4, r5]) - hV (keyB [18, 34, r2, r3, r4, r5]) + FzF zq [18, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_34 :
    ∀ r2, r2 < 64 → allowed (code3 18 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 34, r2, r3, r4, r5]) - hH (keyL [18, 34, r2, r3, r4, r5]) +
      hV (keyT [18, 34, r2, r3, r4, r5]) - hV (keyB [18, 34, r2, r3, r4, r5]) + FzF zq [18, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_34 = true := by decide +kernel
  simp only [chkB18_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 35, r2, r3, r4, r5]) - hH (keyL [18, 35, r2, r3, r4, r5]) +
      hV (keyT [18, 35, r2, r3, r4, r5]) - hV (keyB [18, 35, r2, r3, r4, r5]) + FzF zq [18, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_35 :
    ∀ r2, r2 < 64 → allowed (code3 18 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 35, r2, r3, r4, r5]) - hH (keyL [18, 35, r2, r3, r4, r5]) +
      hV (keyT [18, 35, r2, r3, r4, r5]) - hV (keyB [18, 35, r2, r3, r4, r5]) + FzF zq [18, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_35 = true := by decide +kernel
  simp only [chkB18_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 36, r2, r3, r4, r5]) - hH (keyL [18, 36, r2, r3, r4, r5]) +
      hV (keyT [18, 36, r2, r3, r4, r5]) - hV (keyB [18, 36, r2, r3, r4, r5]) + FzF zq [18, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_36 :
    ∀ r2, r2 < 64 → allowed (code3 18 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 36, r2, r3, r4, r5]) - hH (keyL [18, 36, r2, r3, r4, r5]) +
      hV (keyT [18, 36, r2, r3, r4, r5]) - hV (keyB [18, 36, r2, r3, r4, r5]) + FzF zq [18, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_36 = true := by decide +kernel
  simp only [chkB18_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 37, r2, r3, r4, r5]) - hH (keyL [18, 37, r2, r3, r4, r5]) +
      hV (keyT [18, 37, r2, r3, r4, r5]) - hV (keyB [18, 37, r2, r3, r4, r5]) + FzF zq [18, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_37 :
    ∀ r2, r2 < 64 → allowed (code3 18 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 37, r2, r3, r4, r5]) - hH (keyL [18, 37, r2, r3, r4, r5]) +
      hV (keyT [18, 37, r2, r3, r4, r5]) - hV (keyB [18, 37, r2, r3, r4, r5]) + FzF zq [18, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_37 = true := by decide +kernel
  simp only [chkB18_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 38, r2, r3, r4, r5]) - hH (keyL [18, 38, r2, r3, r4, r5]) +
      hV (keyT [18, 38, r2, r3, r4, r5]) - hV (keyB [18, 38, r2, r3, r4, r5]) + FzF zq [18, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_38 :
    ∀ r2, r2 < 64 → allowed (code3 18 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 38, r2, r3, r4, r5]) - hH (keyL [18, 38, r2, r3, r4, r5]) +
      hV (keyT [18, 38, r2, r3, r4, r5]) - hV (keyB [18, 38, r2, r3, r4, r5]) + FzF zq [18, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_38 = true := by decide +kernel
  simp only [chkB18_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 39, r2, r3, r4, r5]) - hH (keyL [18, 39, r2, r3, r4, r5]) +
      hV (keyT [18, 39, r2, r3, r4, r5]) - hV (keyB [18, 39, r2, r3, r4, r5]) + FzF zq [18, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_39 :
    ∀ r2, r2 < 64 → allowed (code3 18 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 39, r2, r3, r4, r5]) - hH (keyL [18, 39, r2, r3, r4, r5]) +
      hV (keyT [18, 39, r2, r3, r4, r5]) - hV (keyB [18, 39, r2, r3, r4, r5]) + FzF zq [18, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_39 = true := by decide +kernel
  simp only [chkB18_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 40, r2, r3, r4, r5]) - hH (keyL [18, 40, r2, r3, r4, r5]) +
      hV (keyT [18, 40, r2, r3, r4, r5]) - hV (keyB [18, 40, r2, r3, r4, r5]) + FzF zq [18, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_40 :
    ∀ r2, r2 < 64 → allowed (code3 18 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 40, r2, r3, r4, r5]) - hH (keyL [18, 40, r2, r3, r4, r5]) +
      hV (keyT [18, 40, r2, r3, r4, r5]) - hV (keyB [18, 40, r2, r3, r4, r5]) + FzF zq [18, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_40 = true := by decide +kernel
  simp only [chkB18_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 41, r2, r3, r4, r5]) - hH (keyL [18, 41, r2, r3, r4, r5]) +
      hV (keyT [18, 41, r2, r3, r4, r5]) - hV (keyB [18, 41, r2, r3, r4, r5]) + FzF zq [18, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_41 :
    ∀ r2, r2 < 64 → allowed (code3 18 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 41, r2, r3, r4, r5]) - hH (keyL [18, 41, r2, r3, r4, r5]) +
      hV (keyT [18, 41, r2, r3, r4, r5]) - hV (keyB [18, 41, r2, r3, r4, r5]) + FzF zq [18, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_41 = true := by decide +kernel
  simp only [chkB18_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 42, r2, r3, r4, r5]) - hH (keyL [18, 42, r2, r3, r4, r5]) +
      hV (keyT [18, 42, r2, r3, r4, r5]) - hV (keyB [18, 42, r2, r3, r4, r5]) + FzF zq [18, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_42 :
    ∀ r2, r2 < 64 → allowed (code3 18 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 42, r2, r3, r4, r5]) - hH (keyL [18, 42, r2, r3, r4, r5]) +
      hV (keyT [18, 42, r2, r3, r4, r5]) - hV (keyB [18, 42, r2, r3, r4, r5]) + FzF zq [18, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_42 = true := by decide +kernel
  simp only [chkB18_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 43, r2, r3, r4, r5]) - hH (keyL [18, 43, r2, r3, r4, r5]) +
      hV (keyT [18, 43, r2, r3, r4, r5]) - hV (keyB [18, 43, r2, r3, r4, r5]) + FzF zq [18, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_43 :
    ∀ r2, r2 < 64 → allowed (code3 18 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 43, r2, r3, r4, r5]) - hH (keyL [18, 43, r2, r3, r4, r5]) +
      hV (keyT [18, 43, r2, r3, r4, r5]) - hV (keyB [18, 43, r2, r3, r4, r5]) + FzF zq [18, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_43 = true := by decide +kernel
  simp only [chkB18_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 44, r2, r3, r4, r5]) - hH (keyL [18, 44, r2, r3, r4, r5]) +
      hV (keyT [18, 44, r2, r3, r4, r5]) - hV (keyB [18, 44, r2, r3, r4, r5]) + FzF zq [18, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_44 :
    ∀ r2, r2 < 64 → allowed (code3 18 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 44, r2, r3, r4, r5]) - hH (keyL [18, 44, r2, r3, r4, r5]) +
      hV (keyT [18, 44, r2, r3, r4, r5]) - hV (keyB [18, 44, r2, r3, r4, r5]) + FzF zq [18, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_44 = true := by decide +kernel
  simp only [chkB18_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 45, r2, r3, r4, r5]) - hH (keyL [18, 45, r2, r3, r4, r5]) +
      hV (keyT [18, 45, r2, r3, r4, r5]) - hV (keyB [18, 45, r2, r3, r4, r5]) + FzF zq [18, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_45 :
    ∀ r2, r2 < 64 → allowed (code3 18 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 45, r2, r3, r4, r5]) - hH (keyL [18, 45, r2, r3, r4, r5]) +
      hV (keyT [18, 45, r2, r3, r4, r5]) - hV (keyB [18, 45, r2, r3, r4, r5]) + FzF zq [18, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_45 = true := by decide +kernel
  simp only [chkB18_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 46, r2, r3, r4, r5]) - hH (keyL [18, 46, r2, r3, r4, r5]) +
      hV (keyT [18, 46, r2, r3, r4, r5]) - hV (keyB [18, 46, r2, r3, r4, r5]) + FzF zq [18, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_46 :
    ∀ r2, r2 < 64 → allowed (code3 18 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 46, r2, r3, r4, r5]) - hH (keyL [18, 46, r2, r3, r4, r5]) +
      hV (keyT [18, 46, r2, r3, r4, r5]) - hV (keyB [18, 46, r2, r3, r4, r5]) + FzF zq [18, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_46 = true := by decide +kernel
  simp only [chkB18_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 47, r2, r3, r4, r5]) - hH (keyL [18, 47, r2, r3, r4, r5]) +
      hV (keyT [18, 47, r2, r3, r4, r5]) - hV (keyB [18, 47, r2, r3, r4, r5]) + FzF zq [18, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_47 :
    ∀ r2, r2 < 64 → allowed (code3 18 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 47, r2, r3, r4, r5]) - hH (keyL [18, 47, r2, r3, r4, r5]) +
      hV (keyT [18, 47, r2, r3, r4, r5]) - hV (keyB [18, 47, r2, r3, r4, r5]) + FzF zq [18, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_47 = true := by decide +kernel
  simp only [chkB18_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 48, r2, r3, r4, r5]) - hH (keyL [18, 48, r2, r3, r4, r5]) +
      hV (keyT [18, 48, r2, r3, r4, r5]) - hV (keyB [18, 48, r2, r3, r4, r5]) + FzF zq [18, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_48 :
    ∀ r2, r2 < 64 → allowed (code3 18 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 48, r2, r3, r4, r5]) - hH (keyL [18, 48, r2, r3, r4, r5]) +
      hV (keyT [18, 48, r2, r3, r4, r5]) - hV (keyB [18, 48, r2, r3, r4, r5]) + FzF zq [18, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_48 = true := by decide +kernel
  simp only [chkB18_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 49, r2, r3, r4, r5]) - hH (keyL [18, 49, r2, r3, r4, r5]) +
      hV (keyT [18, 49, r2, r3, r4, r5]) - hV (keyB [18, 49, r2, r3, r4, r5]) + FzF zq [18, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_49 :
    ∀ r2, r2 < 64 → allowed (code3 18 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 49, r2, r3, r4, r5]) - hH (keyL [18, 49, r2, r3, r4, r5]) +
      hV (keyT [18, 49, r2, r3, r4, r5]) - hV (keyB [18, 49, r2, r3, r4, r5]) + FzF zq [18, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_49 = true := by decide +kernel
  simp only [chkB18_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 50, r2, r3, r4, r5]) - hH (keyL [18, 50, r2, r3, r4, r5]) +
      hV (keyT [18, 50, r2, r3, r4, r5]) - hV (keyB [18, 50, r2, r3, r4, r5]) + FzF zq [18, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_50 :
    ∀ r2, r2 < 64 → allowed (code3 18 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 50, r2, r3, r4, r5]) - hH (keyL [18, 50, r2, r3, r4, r5]) +
      hV (keyT [18, 50, r2, r3, r4, r5]) - hV (keyB [18, 50, r2, r3, r4, r5]) + FzF zq [18, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_50 = true := by decide +kernel
  simp only [chkB18_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 51, r2, r3, r4, r5]) - hH (keyL [18, 51, r2, r3, r4, r5]) +
      hV (keyT [18, 51, r2, r3, r4, r5]) - hV (keyB [18, 51, r2, r3, r4, r5]) + FzF zq [18, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_51 :
    ∀ r2, r2 < 64 → allowed (code3 18 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 51, r2, r3, r4, r5]) - hH (keyL [18, 51, r2, r3, r4, r5]) +
      hV (keyT [18, 51, r2, r3, r4, r5]) - hV (keyB [18, 51, r2, r3, r4, r5]) + FzF zq [18, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_51 = true := by decide +kernel
  simp only [chkB18_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 52, r2, r3, r4, r5]) - hH (keyL [18, 52, r2, r3, r4, r5]) +
      hV (keyT [18, 52, r2, r3, r4, r5]) - hV (keyB [18, 52, r2, r3, r4, r5]) + FzF zq [18, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_52 :
    ∀ r2, r2 < 64 → allowed (code3 18 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 52, r2, r3, r4, r5]) - hH (keyL [18, 52, r2, r3, r4, r5]) +
      hV (keyT [18, 52, r2, r3, r4, r5]) - hV (keyB [18, 52, r2, r3, r4, r5]) + FzF zq [18, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_52 = true := by decide +kernel
  simp only [chkB18_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 53, r2, r3, r4, r5]) - hH (keyL [18, 53, r2, r3, r4, r5]) +
      hV (keyT [18, 53, r2, r3, r4, r5]) - hV (keyB [18, 53, r2, r3, r4, r5]) + FzF zq [18, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_53 :
    ∀ r2, r2 < 64 → allowed (code3 18 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 53, r2, r3, r4, r5]) - hH (keyL [18, 53, r2, r3, r4, r5]) +
      hV (keyT [18, 53, r2, r3, r4, r5]) - hV (keyB [18, 53, r2, r3, r4, r5]) + FzF zq [18, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_53 = true := by decide +kernel
  simp only [chkB18_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 54, r2, r3, r4, r5]) - hH (keyL [18, 54, r2, r3, r4, r5]) +
      hV (keyT [18, 54, r2, r3, r4, r5]) - hV (keyB [18, 54, r2, r3, r4, r5]) + FzF zq [18, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_54 :
    ∀ r2, r2 < 64 → allowed (code3 18 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 54, r2, r3, r4, r5]) - hH (keyL [18, 54, r2, r3, r4, r5]) +
      hV (keyT [18, 54, r2, r3, r4, r5]) - hV (keyB [18, 54, r2, r3, r4, r5]) + FzF zq [18, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_54 = true := by decide +kernel
  simp only [chkB18_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 55, r2, r3, r4, r5]) - hH (keyL [18, 55, r2, r3, r4, r5]) +
      hV (keyT [18, 55, r2, r3, r4, r5]) - hV (keyB [18, 55, r2, r3, r4, r5]) + FzF zq [18, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_55 :
    ∀ r2, r2 < 64 → allowed (code3 18 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 55, r2, r3, r4, r5]) - hH (keyL [18, 55, r2, r3, r4, r5]) +
      hV (keyT [18, 55, r2, r3, r4, r5]) - hV (keyB [18, 55, r2, r3, r4, r5]) + FzF zq [18, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_55 = true := by decide +kernel
  simp only [chkB18_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 56, r2, r3, r4, r5]) - hH (keyL [18, 56, r2, r3, r4, r5]) +
      hV (keyT [18, 56, r2, r3, r4, r5]) - hV (keyB [18, 56, r2, r3, r4, r5]) + FzF zq [18, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_56 :
    ∀ r2, r2 < 64 → allowed (code3 18 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 56, r2, r3, r4, r5]) - hH (keyL [18, 56, r2, r3, r4, r5]) +
      hV (keyT [18, 56, r2, r3, r4, r5]) - hV (keyB [18, 56, r2, r3, r4, r5]) + FzF zq [18, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_56 = true := by decide +kernel
  simp only [chkB18_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 57, r2, r3, r4, r5]) - hH (keyL [18, 57, r2, r3, r4, r5]) +
      hV (keyT [18, 57, r2, r3, r4, r5]) - hV (keyB [18, 57, r2, r3, r4, r5]) + FzF zq [18, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_57 :
    ∀ r2, r2 < 64 → allowed (code3 18 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 57, r2, r3, r4, r5]) - hH (keyL [18, 57, r2, r3, r4, r5]) +
      hV (keyT [18, 57, r2, r3, r4, r5]) - hV (keyB [18, 57, r2, r3, r4, r5]) + FzF zq [18, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_57 = true := by decide +kernel
  simp only [chkB18_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 58, r2, r3, r4, r5]) - hH (keyL [18, 58, r2, r3, r4, r5]) +
      hV (keyT [18, 58, r2, r3, r4, r5]) - hV (keyB [18, 58, r2, r3, r4, r5]) + FzF zq [18, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_58 :
    ∀ r2, r2 < 64 → allowed (code3 18 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 58, r2, r3, r4, r5]) - hH (keyL [18, 58, r2, r3, r4, r5]) +
      hV (keyT [18, 58, r2, r3, r4, r5]) - hV (keyB [18, 58, r2, r3, r4, r5]) + FzF zq [18, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_58 = true := by decide +kernel
  simp only [chkB18_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 59, r2, r3, r4, r5]) - hH (keyL [18, 59, r2, r3, r4, r5]) +
      hV (keyT [18, 59, r2, r3, r4, r5]) - hV (keyB [18, 59, r2, r3, r4, r5]) + FzF zq [18, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_59 :
    ∀ r2, r2 < 64 → allowed (code3 18 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 59, r2, r3, r4, r5]) - hH (keyL [18, 59, r2, r3, r4, r5]) +
      hV (keyT [18, 59, r2, r3, r4, r5]) - hV (keyB [18, 59, r2, r3, r4, r5]) + FzF zq [18, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_59 = true := by decide +kernel
  simp only [chkB18_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 60, r2, r3, r4, r5]) - hH (keyL [18, 60, r2, r3, r4, r5]) +
      hV (keyT [18, 60, r2, r3, r4, r5]) - hV (keyB [18, 60, r2, r3, r4, r5]) + FzF zq [18, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_60 :
    ∀ r2, r2 < 64 → allowed (code3 18 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 60, r2, r3, r4, r5]) - hH (keyL [18, 60, r2, r3, r4, r5]) +
      hV (keyT [18, 60, r2, r3, r4, r5]) - hV (keyB [18, 60, r2, r3, r4, r5]) + FzF zq [18, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_60 = true := by decide +kernel
  simp only [chkB18_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 61, r2, r3, r4, r5]) - hH (keyL [18, 61, r2, r3, r4, r5]) +
      hV (keyT [18, 61, r2, r3, r4, r5]) - hV (keyB [18, 61, r2, r3, r4, r5]) + FzF zq [18, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_61 :
    ∀ r2, r2 < 64 → allowed (code3 18 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 61, r2, r3, r4, r5]) - hH (keyL [18, 61, r2, r3, r4, r5]) +
      hV (keyT [18, 61, r2, r3, r4, r5]) - hV (keyB [18, 61, r2, r3, r4, r5]) + FzF zq [18, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_61 = true := by decide +kernel
  simp only [chkB18_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 62, r2, r3, r4, r5]) - hH (keyL [18, 62, r2, r3, r4, r5]) +
      hV (keyT [18, 62, r2, r3, r4, r5]) - hV (keyB [18, 62, r2, r3, r4, r5]) + FzF zq [18, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_62 :
    ∀ r2, r2 < 64 → allowed (code3 18 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 62, r2, r3, r4, r5]) - hH (keyL [18, 62, r2, r3, r4, r5]) +
      hV (keyT [18, 62, r2, r3, r4, r5]) - hV (keyB [18, 62, r2, r3, r4, r5]) + FzF zq [18, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_62 = true := by decide +kernel
  simp only [chkB18_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB18_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 18 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [18, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 63, r2, r3, r4, r5]) - hH (keyL [18, 63, r2, r3, r4, r5]) +
      hV (keyT [18, 63, r2, r3, r4, r5]) - hV (keyB [18, 63, r2, r3, r4, r5]) + FzF zq [18, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk18_63 :
    ∀ r2, r2 < 64 → allowed (code3 18 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, 63, r2, r3, r4, r5]) - hH (keyL [18, 63, r2, r3, r4, r5]) +
      hV (keyT [18, 63, r2, r3, r4, r5]) - hV (keyB [18, 63, r2, r3, r4, r5]) + FzF zq [18, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB18_63 = true := by decide +kernel
  simp only [chkB18_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 18 satisfies the certificate inequality. -/
theorem chk18 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 18 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [18, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [18, r1, r2, r3, r4, r5]) - hH (keyL [18, r1, r2, r3, r4, r5]) +
      hV (keyT [18, r1, r2, r3, r4, r5]) - hV (keyB [18, r1, r2, r3, r4, r5]) + FzF zq [18, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk18_0
  · exact chk18_1
  · exact chk18_2
  · exact chk18_3
  · exact chk18_4
  · exact chk18_5
  · exact chk18_6
  · exact chk18_7
  · exact chk18_8
  · exact chk18_9
  · exact chk18_10
  · exact chk18_11
  · exact chk18_12
  · exact chk18_13
  · exact chk18_14
  · exact chk18_15
  · exact chk18_16
  · exact chk18_17
  · exact chk18_18
  · exact chk18_19
  · exact chk18_20
  · exact chk18_21
  · exact chk18_22
  · exact chk18_23
  · exact chk18_24
  · exact chk18_25
  · exact chk18_26
  · exact chk18_27
  · exact chk18_28
  · exact chk18_29
  · exact chk18_30
  · exact chk18_31
  · exact chk18_32
  · exact chk18_33
  · exact chk18_34
  · exact chk18_35
  · exact chk18_36
  · exact chk18_37
  · exact chk18_38
  · exact chk18_39
  · exact chk18_40
  · exact chk18_41
  · exact chk18_42
  · exact chk18_43
  · exact chk18_44
  · exact chk18_45
  · exact chk18_46
  · exact chk18_47
  · exact chk18_48
  · exact chk18_49
  · exact chk18_50
  · exact chk18_51
  · exact chk18_52
  · exact chk18_53
  · exact chk18_54
  · exact chk18_55
  · exact chk18_56
  · exact chk18_57
  · exact chk18_58
  · exact chk18_59
  · exact chk18_60
  · exact chk18_61
  · exact chk18_62
  · exact chk18_63

end ThinCoupled.Proto6
