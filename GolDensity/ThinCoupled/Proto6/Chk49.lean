import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB49_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 0, r2, r3, r4, r5]) - hH (keyL [49, 0, r2, r3, r4, r5]) +
      hV (keyT [49, 0, r2, r3, r4, r5]) - hV (keyB [49, 0, r2, r3, r4, r5]) + FzF zq [49, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_0 :
    ∀ r2, r2 < 64 → allowed (code3 49 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 0, r2, r3, r4, r5]) - hH (keyL [49, 0, r2, r3, r4, r5]) +
      hV (keyT [49, 0, r2, r3, r4, r5]) - hV (keyB [49, 0, r2, r3, r4, r5]) + FzF zq [49, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_0 = true := by decide +kernel
  simp only [chkB49_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 1, r2, r3, r4, r5]) - hH (keyL [49, 1, r2, r3, r4, r5]) +
      hV (keyT [49, 1, r2, r3, r4, r5]) - hV (keyB [49, 1, r2, r3, r4, r5]) + FzF zq [49, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_1 :
    ∀ r2, r2 < 64 → allowed (code3 49 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 1, r2, r3, r4, r5]) - hH (keyL [49, 1, r2, r3, r4, r5]) +
      hV (keyT [49, 1, r2, r3, r4, r5]) - hV (keyB [49, 1, r2, r3, r4, r5]) + FzF zq [49, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_1 = true := by decide +kernel
  simp only [chkB49_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 2, r2, r3, r4, r5]) - hH (keyL [49, 2, r2, r3, r4, r5]) +
      hV (keyT [49, 2, r2, r3, r4, r5]) - hV (keyB [49, 2, r2, r3, r4, r5]) + FzF zq [49, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_2 :
    ∀ r2, r2 < 64 → allowed (code3 49 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 2, r2, r3, r4, r5]) - hH (keyL [49, 2, r2, r3, r4, r5]) +
      hV (keyT [49, 2, r2, r3, r4, r5]) - hV (keyB [49, 2, r2, r3, r4, r5]) + FzF zq [49, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_2 = true := by decide +kernel
  simp only [chkB49_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 3, r2, r3, r4, r5]) - hH (keyL [49, 3, r2, r3, r4, r5]) +
      hV (keyT [49, 3, r2, r3, r4, r5]) - hV (keyB [49, 3, r2, r3, r4, r5]) + FzF zq [49, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_3 :
    ∀ r2, r2 < 64 → allowed (code3 49 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 3, r2, r3, r4, r5]) - hH (keyL [49, 3, r2, r3, r4, r5]) +
      hV (keyT [49, 3, r2, r3, r4, r5]) - hV (keyB [49, 3, r2, r3, r4, r5]) + FzF zq [49, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_3 = true := by decide +kernel
  simp only [chkB49_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 4, r2, r3, r4, r5]) - hH (keyL [49, 4, r2, r3, r4, r5]) +
      hV (keyT [49, 4, r2, r3, r4, r5]) - hV (keyB [49, 4, r2, r3, r4, r5]) + FzF zq [49, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_4 :
    ∀ r2, r2 < 64 → allowed (code3 49 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 4, r2, r3, r4, r5]) - hH (keyL [49, 4, r2, r3, r4, r5]) +
      hV (keyT [49, 4, r2, r3, r4, r5]) - hV (keyB [49, 4, r2, r3, r4, r5]) + FzF zq [49, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_4 = true := by decide +kernel
  simp only [chkB49_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 5, r2, r3, r4, r5]) - hH (keyL [49, 5, r2, r3, r4, r5]) +
      hV (keyT [49, 5, r2, r3, r4, r5]) - hV (keyB [49, 5, r2, r3, r4, r5]) + FzF zq [49, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_5 :
    ∀ r2, r2 < 64 → allowed (code3 49 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 5, r2, r3, r4, r5]) - hH (keyL [49, 5, r2, r3, r4, r5]) +
      hV (keyT [49, 5, r2, r3, r4, r5]) - hV (keyB [49, 5, r2, r3, r4, r5]) + FzF zq [49, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_5 = true := by decide +kernel
  simp only [chkB49_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 6, r2, r3, r4, r5]) - hH (keyL [49, 6, r2, r3, r4, r5]) +
      hV (keyT [49, 6, r2, r3, r4, r5]) - hV (keyB [49, 6, r2, r3, r4, r5]) + FzF zq [49, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_6 :
    ∀ r2, r2 < 64 → allowed (code3 49 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 6, r2, r3, r4, r5]) - hH (keyL [49, 6, r2, r3, r4, r5]) +
      hV (keyT [49, 6, r2, r3, r4, r5]) - hV (keyB [49, 6, r2, r3, r4, r5]) + FzF zq [49, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_6 = true := by decide +kernel
  simp only [chkB49_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 7, r2, r3, r4, r5]) - hH (keyL [49, 7, r2, r3, r4, r5]) +
      hV (keyT [49, 7, r2, r3, r4, r5]) - hV (keyB [49, 7, r2, r3, r4, r5]) + FzF zq [49, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_7 :
    ∀ r2, r2 < 64 → allowed (code3 49 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 7, r2, r3, r4, r5]) - hH (keyL [49, 7, r2, r3, r4, r5]) +
      hV (keyT [49, 7, r2, r3, r4, r5]) - hV (keyB [49, 7, r2, r3, r4, r5]) + FzF zq [49, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_7 = true := by decide +kernel
  simp only [chkB49_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 8, r2, r3, r4, r5]) - hH (keyL [49, 8, r2, r3, r4, r5]) +
      hV (keyT [49, 8, r2, r3, r4, r5]) - hV (keyB [49, 8, r2, r3, r4, r5]) + FzF zq [49, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_8 :
    ∀ r2, r2 < 64 → allowed (code3 49 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 8, r2, r3, r4, r5]) - hH (keyL [49, 8, r2, r3, r4, r5]) +
      hV (keyT [49, 8, r2, r3, r4, r5]) - hV (keyB [49, 8, r2, r3, r4, r5]) + FzF zq [49, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_8 = true := by decide +kernel
  simp only [chkB49_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 9, r2, r3, r4, r5]) - hH (keyL [49, 9, r2, r3, r4, r5]) +
      hV (keyT [49, 9, r2, r3, r4, r5]) - hV (keyB [49, 9, r2, r3, r4, r5]) + FzF zq [49, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_9 :
    ∀ r2, r2 < 64 → allowed (code3 49 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 9, r2, r3, r4, r5]) - hH (keyL [49, 9, r2, r3, r4, r5]) +
      hV (keyT [49, 9, r2, r3, r4, r5]) - hV (keyB [49, 9, r2, r3, r4, r5]) + FzF zq [49, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_9 = true := by decide +kernel
  simp only [chkB49_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 10, r2, r3, r4, r5]) - hH (keyL [49, 10, r2, r3, r4, r5]) +
      hV (keyT [49, 10, r2, r3, r4, r5]) - hV (keyB [49, 10, r2, r3, r4, r5]) + FzF zq [49, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_10 :
    ∀ r2, r2 < 64 → allowed (code3 49 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 10, r2, r3, r4, r5]) - hH (keyL [49, 10, r2, r3, r4, r5]) +
      hV (keyT [49, 10, r2, r3, r4, r5]) - hV (keyB [49, 10, r2, r3, r4, r5]) + FzF zq [49, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_10 = true := by decide +kernel
  simp only [chkB49_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 11, r2, r3, r4, r5]) - hH (keyL [49, 11, r2, r3, r4, r5]) +
      hV (keyT [49, 11, r2, r3, r4, r5]) - hV (keyB [49, 11, r2, r3, r4, r5]) + FzF zq [49, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_11 :
    ∀ r2, r2 < 64 → allowed (code3 49 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 11, r2, r3, r4, r5]) - hH (keyL [49, 11, r2, r3, r4, r5]) +
      hV (keyT [49, 11, r2, r3, r4, r5]) - hV (keyB [49, 11, r2, r3, r4, r5]) + FzF zq [49, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_11 = true := by decide +kernel
  simp only [chkB49_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 12, r2, r3, r4, r5]) - hH (keyL [49, 12, r2, r3, r4, r5]) +
      hV (keyT [49, 12, r2, r3, r4, r5]) - hV (keyB [49, 12, r2, r3, r4, r5]) + FzF zq [49, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_12 :
    ∀ r2, r2 < 64 → allowed (code3 49 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 12, r2, r3, r4, r5]) - hH (keyL [49, 12, r2, r3, r4, r5]) +
      hV (keyT [49, 12, r2, r3, r4, r5]) - hV (keyB [49, 12, r2, r3, r4, r5]) + FzF zq [49, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_12 = true := by decide +kernel
  simp only [chkB49_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 13, r2, r3, r4, r5]) - hH (keyL [49, 13, r2, r3, r4, r5]) +
      hV (keyT [49, 13, r2, r3, r4, r5]) - hV (keyB [49, 13, r2, r3, r4, r5]) + FzF zq [49, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_13 :
    ∀ r2, r2 < 64 → allowed (code3 49 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 13, r2, r3, r4, r5]) - hH (keyL [49, 13, r2, r3, r4, r5]) +
      hV (keyT [49, 13, r2, r3, r4, r5]) - hV (keyB [49, 13, r2, r3, r4, r5]) + FzF zq [49, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_13 = true := by decide +kernel
  simp only [chkB49_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 14, r2, r3, r4, r5]) - hH (keyL [49, 14, r2, r3, r4, r5]) +
      hV (keyT [49, 14, r2, r3, r4, r5]) - hV (keyB [49, 14, r2, r3, r4, r5]) + FzF zq [49, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_14 :
    ∀ r2, r2 < 64 → allowed (code3 49 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 14, r2, r3, r4, r5]) - hH (keyL [49, 14, r2, r3, r4, r5]) +
      hV (keyT [49, 14, r2, r3, r4, r5]) - hV (keyB [49, 14, r2, r3, r4, r5]) + FzF zq [49, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_14 = true := by decide +kernel
  simp only [chkB49_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 15, r2, r3, r4, r5]) - hH (keyL [49, 15, r2, r3, r4, r5]) +
      hV (keyT [49, 15, r2, r3, r4, r5]) - hV (keyB [49, 15, r2, r3, r4, r5]) + FzF zq [49, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_15 :
    ∀ r2, r2 < 64 → allowed (code3 49 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 15, r2, r3, r4, r5]) - hH (keyL [49, 15, r2, r3, r4, r5]) +
      hV (keyT [49, 15, r2, r3, r4, r5]) - hV (keyB [49, 15, r2, r3, r4, r5]) + FzF zq [49, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_15 = true := by decide +kernel
  simp only [chkB49_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 16, r2, r3, r4, r5]) - hH (keyL [49, 16, r2, r3, r4, r5]) +
      hV (keyT [49, 16, r2, r3, r4, r5]) - hV (keyB [49, 16, r2, r3, r4, r5]) + FzF zq [49, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_16 :
    ∀ r2, r2 < 64 → allowed (code3 49 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 16, r2, r3, r4, r5]) - hH (keyL [49, 16, r2, r3, r4, r5]) +
      hV (keyT [49, 16, r2, r3, r4, r5]) - hV (keyB [49, 16, r2, r3, r4, r5]) + FzF zq [49, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_16 = true := by decide +kernel
  simp only [chkB49_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 17, r2, r3, r4, r5]) - hH (keyL [49, 17, r2, r3, r4, r5]) +
      hV (keyT [49, 17, r2, r3, r4, r5]) - hV (keyB [49, 17, r2, r3, r4, r5]) + FzF zq [49, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_17 :
    ∀ r2, r2 < 64 → allowed (code3 49 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 17, r2, r3, r4, r5]) - hH (keyL [49, 17, r2, r3, r4, r5]) +
      hV (keyT [49, 17, r2, r3, r4, r5]) - hV (keyB [49, 17, r2, r3, r4, r5]) + FzF zq [49, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_17 = true := by decide +kernel
  simp only [chkB49_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 18, r2, r3, r4, r5]) - hH (keyL [49, 18, r2, r3, r4, r5]) +
      hV (keyT [49, 18, r2, r3, r4, r5]) - hV (keyB [49, 18, r2, r3, r4, r5]) + FzF zq [49, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_18 :
    ∀ r2, r2 < 64 → allowed (code3 49 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 18, r2, r3, r4, r5]) - hH (keyL [49, 18, r2, r3, r4, r5]) +
      hV (keyT [49, 18, r2, r3, r4, r5]) - hV (keyB [49, 18, r2, r3, r4, r5]) + FzF zq [49, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_18 = true := by decide +kernel
  simp only [chkB49_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 19, r2, r3, r4, r5]) - hH (keyL [49, 19, r2, r3, r4, r5]) +
      hV (keyT [49, 19, r2, r3, r4, r5]) - hV (keyB [49, 19, r2, r3, r4, r5]) + FzF zq [49, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_19 :
    ∀ r2, r2 < 64 → allowed (code3 49 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 19, r2, r3, r4, r5]) - hH (keyL [49, 19, r2, r3, r4, r5]) +
      hV (keyT [49, 19, r2, r3, r4, r5]) - hV (keyB [49, 19, r2, r3, r4, r5]) + FzF zq [49, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_19 = true := by decide +kernel
  simp only [chkB49_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 20, r2, r3, r4, r5]) - hH (keyL [49, 20, r2, r3, r4, r5]) +
      hV (keyT [49, 20, r2, r3, r4, r5]) - hV (keyB [49, 20, r2, r3, r4, r5]) + FzF zq [49, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_20 :
    ∀ r2, r2 < 64 → allowed (code3 49 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 20, r2, r3, r4, r5]) - hH (keyL [49, 20, r2, r3, r4, r5]) +
      hV (keyT [49, 20, r2, r3, r4, r5]) - hV (keyB [49, 20, r2, r3, r4, r5]) + FzF zq [49, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_20 = true := by decide +kernel
  simp only [chkB49_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 21, r2, r3, r4, r5]) - hH (keyL [49, 21, r2, r3, r4, r5]) +
      hV (keyT [49, 21, r2, r3, r4, r5]) - hV (keyB [49, 21, r2, r3, r4, r5]) + FzF zq [49, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_21 :
    ∀ r2, r2 < 64 → allowed (code3 49 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 21, r2, r3, r4, r5]) - hH (keyL [49, 21, r2, r3, r4, r5]) +
      hV (keyT [49, 21, r2, r3, r4, r5]) - hV (keyB [49, 21, r2, r3, r4, r5]) + FzF zq [49, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_21 = true := by decide +kernel
  simp only [chkB49_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 22, r2, r3, r4, r5]) - hH (keyL [49, 22, r2, r3, r4, r5]) +
      hV (keyT [49, 22, r2, r3, r4, r5]) - hV (keyB [49, 22, r2, r3, r4, r5]) + FzF zq [49, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_22 :
    ∀ r2, r2 < 64 → allowed (code3 49 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 22, r2, r3, r4, r5]) - hH (keyL [49, 22, r2, r3, r4, r5]) +
      hV (keyT [49, 22, r2, r3, r4, r5]) - hV (keyB [49, 22, r2, r3, r4, r5]) + FzF zq [49, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_22 = true := by decide +kernel
  simp only [chkB49_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 23, r2, r3, r4, r5]) - hH (keyL [49, 23, r2, r3, r4, r5]) +
      hV (keyT [49, 23, r2, r3, r4, r5]) - hV (keyB [49, 23, r2, r3, r4, r5]) + FzF zq [49, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_23 :
    ∀ r2, r2 < 64 → allowed (code3 49 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 23, r2, r3, r4, r5]) - hH (keyL [49, 23, r2, r3, r4, r5]) +
      hV (keyT [49, 23, r2, r3, r4, r5]) - hV (keyB [49, 23, r2, r3, r4, r5]) + FzF zq [49, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_23 = true := by decide +kernel
  simp only [chkB49_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 24, r2, r3, r4, r5]) - hH (keyL [49, 24, r2, r3, r4, r5]) +
      hV (keyT [49, 24, r2, r3, r4, r5]) - hV (keyB [49, 24, r2, r3, r4, r5]) + FzF zq [49, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_24 :
    ∀ r2, r2 < 64 → allowed (code3 49 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 24, r2, r3, r4, r5]) - hH (keyL [49, 24, r2, r3, r4, r5]) +
      hV (keyT [49, 24, r2, r3, r4, r5]) - hV (keyB [49, 24, r2, r3, r4, r5]) + FzF zq [49, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_24 = true := by decide +kernel
  simp only [chkB49_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 25, r2, r3, r4, r5]) - hH (keyL [49, 25, r2, r3, r4, r5]) +
      hV (keyT [49, 25, r2, r3, r4, r5]) - hV (keyB [49, 25, r2, r3, r4, r5]) + FzF zq [49, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_25 :
    ∀ r2, r2 < 64 → allowed (code3 49 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 25, r2, r3, r4, r5]) - hH (keyL [49, 25, r2, r3, r4, r5]) +
      hV (keyT [49, 25, r2, r3, r4, r5]) - hV (keyB [49, 25, r2, r3, r4, r5]) + FzF zq [49, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_25 = true := by decide +kernel
  simp only [chkB49_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 26, r2, r3, r4, r5]) - hH (keyL [49, 26, r2, r3, r4, r5]) +
      hV (keyT [49, 26, r2, r3, r4, r5]) - hV (keyB [49, 26, r2, r3, r4, r5]) + FzF zq [49, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_26 :
    ∀ r2, r2 < 64 → allowed (code3 49 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 26, r2, r3, r4, r5]) - hH (keyL [49, 26, r2, r3, r4, r5]) +
      hV (keyT [49, 26, r2, r3, r4, r5]) - hV (keyB [49, 26, r2, r3, r4, r5]) + FzF zq [49, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_26 = true := by decide +kernel
  simp only [chkB49_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 27, r2, r3, r4, r5]) - hH (keyL [49, 27, r2, r3, r4, r5]) +
      hV (keyT [49, 27, r2, r3, r4, r5]) - hV (keyB [49, 27, r2, r3, r4, r5]) + FzF zq [49, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_27 :
    ∀ r2, r2 < 64 → allowed (code3 49 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 27, r2, r3, r4, r5]) - hH (keyL [49, 27, r2, r3, r4, r5]) +
      hV (keyT [49, 27, r2, r3, r4, r5]) - hV (keyB [49, 27, r2, r3, r4, r5]) + FzF zq [49, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_27 = true := by decide +kernel
  simp only [chkB49_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 28, r2, r3, r4, r5]) - hH (keyL [49, 28, r2, r3, r4, r5]) +
      hV (keyT [49, 28, r2, r3, r4, r5]) - hV (keyB [49, 28, r2, r3, r4, r5]) + FzF zq [49, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_28 :
    ∀ r2, r2 < 64 → allowed (code3 49 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 28, r2, r3, r4, r5]) - hH (keyL [49, 28, r2, r3, r4, r5]) +
      hV (keyT [49, 28, r2, r3, r4, r5]) - hV (keyB [49, 28, r2, r3, r4, r5]) + FzF zq [49, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_28 = true := by decide +kernel
  simp only [chkB49_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 29, r2, r3, r4, r5]) - hH (keyL [49, 29, r2, r3, r4, r5]) +
      hV (keyT [49, 29, r2, r3, r4, r5]) - hV (keyB [49, 29, r2, r3, r4, r5]) + FzF zq [49, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_29 :
    ∀ r2, r2 < 64 → allowed (code3 49 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 29, r2, r3, r4, r5]) - hH (keyL [49, 29, r2, r3, r4, r5]) +
      hV (keyT [49, 29, r2, r3, r4, r5]) - hV (keyB [49, 29, r2, r3, r4, r5]) + FzF zq [49, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_29 = true := by decide +kernel
  simp only [chkB49_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 30, r2, r3, r4, r5]) - hH (keyL [49, 30, r2, r3, r4, r5]) +
      hV (keyT [49, 30, r2, r3, r4, r5]) - hV (keyB [49, 30, r2, r3, r4, r5]) + FzF zq [49, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_30 :
    ∀ r2, r2 < 64 → allowed (code3 49 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 30, r2, r3, r4, r5]) - hH (keyL [49, 30, r2, r3, r4, r5]) +
      hV (keyT [49, 30, r2, r3, r4, r5]) - hV (keyB [49, 30, r2, r3, r4, r5]) + FzF zq [49, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_30 = true := by decide +kernel
  simp only [chkB49_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 31, r2, r3, r4, r5]) - hH (keyL [49, 31, r2, r3, r4, r5]) +
      hV (keyT [49, 31, r2, r3, r4, r5]) - hV (keyB [49, 31, r2, r3, r4, r5]) + FzF zq [49, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_31 :
    ∀ r2, r2 < 64 → allowed (code3 49 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 31, r2, r3, r4, r5]) - hH (keyL [49, 31, r2, r3, r4, r5]) +
      hV (keyT [49, 31, r2, r3, r4, r5]) - hV (keyB [49, 31, r2, r3, r4, r5]) + FzF zq [49, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_31 = true := by decide +kernel
  simp only [chkB49_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 32, r2, r3, r4, r5]) - hH (keyL [49, 32, r2, r3, r4, r5]) +
      hV (keyT [49, 32, r2, r3, r4, r5]) - hV (keyB [49, 32, r2, r3, r4, r5]) + FzF zq [49, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_32 :
    ∀ r2, r2 < 64 → allowed (code3 49 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 32, r2, r3, r4, r5]) - hH (keyL [49, 32, r2, r3, r4, r5]) +
      hV (keyT [49, 32, r2, r3, r4, r5]) - hV (keyB [49, 32, r2, r3, r4, r5]) + FzF zq [49, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_32 = true := by decide +kernel
  simp only [chkB49_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 33, r2, r3, r4, r5]) - hH (keyL [49, 33, r2, r3, r4, r5]) +
      hV (keyT [49, 33, r2, r3, r4, r5]) - hV (keyB [49, 33, r2, r3, r4, r5]) + FzF zq [49, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_33 :
    ∀ r2, r2 < 64 → allowed (code3 49 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 33, r2, r3, r4, r5]) - hH (keyL [49, 33, r2, r3, r4, r5]) +
      hV (keyT [49, 33, r2, r3, r4, r5]) - hV (keyB [49, 33, r2, r3, r4, r5]) + FzF zq [49, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_33 = true := by decide +kernel
  simp only [chkB49_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 34, r2, r3, r4, r5]) - hH (keyL [49, 34, r2, r3, r4, r5]) +
      hV (keyT [49, 34, r2, r3, r4, r5]) - hV (keyB [49, 34, r2, r3, r4, r5]) + FzF zq [49, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_34 :
    ∀ r2, r2 < 64 → allowed (code3 49 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 34, r2, r3, r4, r5]) - hH (keyL [49, 34, r2, r3, r4, r5]) +
      hV (keyT [49, 34, r2, r3, r4, r5]) - hV (keyB [49, 34, r2, r3, r4, r5]) + FzF zq [49, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_34 = true := by decide +kernel
  simp only [chkB49_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 35, r2, r3, r4, r5]) - hH (keyL [49, 35, r2, r3, r4, r5]) +
      hV (keyT [49, 35, r2, r3, r4, r5]) - hV (keyB [49, 35, r2, r3, r4, r5]) + FzF zq [49, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_35 :
    ∀ r2, r2 < 64 → allowed (code3 49 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 35, r2, r3, r4, r5]) - hH (keyL [49, 35, r2, r3, r4, r5]) +
      hV (keyT [49, 35, r2, r3, r4, r5]) - hV (keyB [49, 35, r2, r3, r4, r5]) + FzF zq [49, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_35 = true := by decide +kernel
  simp only [chkB49_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 36, r2, r3, r4, r5]) - hH (keyL [49, 36, r2, r3, r4, r5]) +
      hV (keyT [49, 36, r2, r3, r4, r5]) - hV (keyB [49, 36, r2, r3, r4, r5]) + FzF zq [49, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_36 :
    ∀ r2, r2 < 64 → allowed (code3 49 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 36, r2, r3, r4, r5]) - hH (keyL [49, 36, r2, r3, r4, r5]) +
      hV (keyT [49, 36, r2, r3, r4, r5]) - hV (keyB [49, 36, r2, r3, r4, r5]) + FzF zq [49, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_36 = true := by decide +kernel
  simp only [chkB49_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 37, r2, r3, r4, r5]) - hH (keyL [49, 37, r2, r3, r4, r5]) +
      hV (keyT [49, 37, r2, r3, r4, r5]) - hV (keyB [49, 37, r2, r3, r4, r5]) + FzF zq [49, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_37 :
    ∀ r2, r2 < 64 → allowed (code3 49 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 37, r2, r3, r4, r5]) - hH (keyL [49, 37, r2, r3, r4, r5]) +
      hV (keyT [49, 37, r2, r3, r4, r5]) - hV (keyB [49, 37, r2, r3, r4, r5]) + FzF zq [49, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_37 = true := by decide +kernel
  simp only [chkB49_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 38, r2, r3, r4, r5]) - hH (keyL [49, 38, r2, r3, r4, r5]) +
      hV (keyT [49, 38, r2, r3, r4, r5]) - hV (keyB [49, 38, r2, r3, r4, r5]) + FzF zq [49, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_38 :
    ∀ r2, r2 < 64 → allowed (code3 49 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 38, r2, r3, r4, r5]) - hH (keyL [49, 38, r2, r3, r4, r5]) +
      hV (keyT [49, 38, r2, r3, r4, r5]) - hV (keyB [49, 38, r2, r3, r4, r5]) + FzF zq [49, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_38 = true := by decide +kernel
  simp only [chkB49_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 39, r2, r3, r4, r5]) - hH (keyL [49, 39, r2, r3, r4, r5]) +
      hV (keyT [49, 39, r2, r3, r4, r5]) - hV (keyB [49, 39, r2, r3, r4, r5]) + FzF zq [49, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_39 :
    ∀ r2, r2 < 64 → allowed (code3 49 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 39, r2, r3, r4, r5]) - hH (keyL [49, 39, r2, r3, r4, r5]) +
      hV (keyT [49, 39, r2, r3, r4, r5]) - hV (keyB [49, 39, r2, r3, r4, r5]) + FzF zq [49, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_39 = true := by decide +kernel
  simp only [chkB49_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 40, r2, r3, r4, r5]) - hH (keyL [49, 40, r2, r3, r4, r5]) +
      hV (keyT [49, 40, r2, r3, r4, r5]) - hV (keyB [49, 40, r2, r3, r4, r5]) + FzF zq [49, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_40 :
    ∀ r2, r2 < 64 → allowed (code3 49 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 40, r2, r3, r4, r5]) - hH (keyL [49, 40, r2, r3, r4, r5]) +
      hV (keyT [49, 40, r2, r3, r4, r5]) - hV (keyB [49, 40, r2, r3, r4, r5]) + FzF zq [49, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_40 = true := by decide +kernel
  simp only [chkB49_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 41, r2, r3, r4, r5]) - hH (keyL [49, 41, r2, r3, r4, r5]) +
      hV (keyT [49, 41, r2, r3, r4, r5]) - hV (keyB [49, 41, r2, r3, r4, r5]) + FzF zq [49, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_41 :
    ∀ r2, r2 < 64 → allowed (code3 49 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 41, r2, r3, r4, r5]) - hH (keyL [49, 41, r2, r3, r4, r5]) +
      hV (keyT [49, 41, r2, r3, r4, r5]) - hV (keyB [49, 41, r2, r3, r4, r5]) + FzF zq [49, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_41 = true := by decide +kernel
  simp only [chkB49_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 42, r2, r3, r4, r5]) - hH (keyL [49, 42, r2, r3, r4, r5]) +
      hV (keyT [49, 42, r2, r3, r4, r5]) - hV (keyB [49, 42, r2, r3, r4, r5]) + FzF zq [49, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_42 :
    ∀ r2, r2 < 64 → allowed (code3 49 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 42, r2, r3, r4, r5]) - hH (keyL [49, 42, r2, r3, r4, r5]) +
      hV (keyT [49, 42, r2, r3, r4, r5]) - hV (keyB [49, 42, r2, r3, r4, r5]) + FzF zq [49, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_42 = true := by decide +kernel
  simp only [chkB49_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 43, r2, r3, r4, r5]) - hH (keyL [49, 43, r2, r3, r4, r5]) +
      hV (keyT [49, 43, r2, r3, r4, r5]) - hV (keyB [49, 43, r2, r3, r4, r5]) + FzF zq [49, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_43 :
    ∀ r2, r2 < 64 → allowed (code3 49 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 43, r2, r3, r4, r5]) - hH (keyL [49, 43, r2, r3, r4, r5]) +
      hV (keyT [49, 43, r2, r3, r4, r5]) - hV (keyB [49, 43, r2, r3, r4, r5]) + FzF zq [49, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_43 = true := by decide +kernel
  simp only [chkB49_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 44, r2, r3, r4, r5]) - hH (keyL [49, 44, r2, r3, r4, r5]) +
      hV (keyT [49, 44, r2, r3, r4, r5]) - hV (keyB [49, 44, r2, r3, r4, r5]) + FzF zq [49, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_44 :
    ∀ r2, r2 < 64 → allowed (code3 49 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 44, r2, r3, r4, r5]) - hH (keyL [49, 44, r2, r3, r4, r5]) +
      hV (keyT [49, 44, r2, r3, r4, r5]) - hV (keyB [49, 44, r2, r3, r4, r5]) + FzF zq [49, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_44 = true := by decide +kernel
  simp only [chkB49_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 45, r2, r3, r4, r5]) - hH (keyL [49, 45, r2, r3, r4, r5]) +
      hV (keyT [49, 45, r2, r3, r4, r5]) - hV (keyB [49, 45, r2, r3, r4, r5]) + FzF zq [49, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_45 :
    ∀ r2, r2 < 64 → allowed (code3 49 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 45, r2, r3, r4, r5]) - hH (keyL [49, 45, r2, r3, r4, r5]) +
      hV (keyT [49, 45, r2, r3, r4, r5]) - hV (keyB [49, 45, r2, r3, r4, r5]) + FzF zq [49, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_45 = true := by decide +kernel
  simp only [chkB49_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 46, r2, r3, r4, r5]) - hH (keyL [49, 46, r2, r3, r4, r5]) +
      hV (keyT [49, 46, r2, r3, r4, r5]) - hV (keyB [49, 46, r2, r3, r4, r5]) + FzF zq [49, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_46 :
    ∀ r2, r2 < 64 → allowed (code3 49 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 46, r2, r3, r4, r5]) - hH (keyL [49, 46, r2, r3, r4, r5]) +
      hV (keyT [49, 46, r2, r3, r4, r5]) - hV (keyB [49, 46, r2, r3, r4, r5]) + FzF zq [49, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_46 = true := by decide +kernel
  simp only [chkB49_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 47, r2, r3, r4, r5]) - hH (keyL [49, 47, r2, r3, r4, r5]) +
      hV (keyT [49, 47, r2, r3, r4, r5]) - hV (keyB [49, 47, r2, r3, r4, r5]) + FzF zq [49, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_47 :
    ∀ r2, r2 < 64 → allowed (code3 49 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 47, r2, r3, r4, r5]) - hH (keyL [49, 47, r2, r3, r4, r5]) +
      hV (keyT [49, 47, r2, r3, r4, r5]) - hV (keyB [49, 47, r2, r3, r4, r5]) + FzF zq [49, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_47 = true := by decide +kernel
  simp only [chkB49_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 48, r2, r3, r4, r5]) - hH (keyL [49, 48, r2, r3, r4, r5]) +
      hV (keyT [49, 48, r2, r3, r4, r5]) - hV (keyB [49, 48, r2, r3, r4, r5]) + FzF zq [49, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_48 :
    ∀ r2, r2 < 64 → allowed (code3 49 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 48, r2, r3, r4, r5]) - hH (keyL [49, 48, r2, r3, r4, r5]) +
      hV (keyT [49, 48, r2, r3, r4, r5]) - hV (keyB [49, 48, r2, r3, r4, r5]) + FzF zq [49, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_48 = true := by decide +kernel
  simp only [chkB49_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 49, r2, r3, r4, r5]) - hH (keyL [49, 49, r2, r3, r4, r5]) +
      hV (keyT [49, 49, r2, r3, r4, r5]) - hV (keyB [49, 49, r2, r3, r4, r5]) + FzF zq [49, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_49 :
    ∀ r2, r2 < 64 → allowed (code3 49 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 49, r2, r3, r4, r5]) - hH (keyL [49, 49, r2, r3, r4, r5]) +
      hV (keyT [49, 49, r2, r3, r4, r5]) - hV (keyB [49, 49, r2, r3, r4, r5]) + FzF zq [49, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_49 = true := by decide +kernel
  simp only [chkB49_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 50, r2, r3, r4, r5]) - hH (keyL [49, 50, r2, r3, r4, r5]) +
      hV (keyT [49, 50, r2, r3, r4, r5]) - hV (keyB [49, 50, r2, r3, r4, r5]) + FzF zq [49, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_50 :
    ∀ r2, r2 < 64 → allowed (code3 49 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 50, r2, r3, r4, r5]) - hH (keyL [49, 50, r2, r3, r4, r5]) +
      hV (keyT [49, 50, r2, r3, r4, r5]) - hV (keyB [49, 50, r2, r3, r4, r5]) + FzF zq [49, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_50 = true := by decide +kernel
  simp only [chkB49_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 51, r2, r3, r4, r5]) - hH (keyL [49, 51, r2, r3, r4, r5]) +
      hV (keyT [49, 51, r2, r3, r4, r5]) - hV (keyB [49, 51, r2, r3, r4, r5]) + FzF zq [49, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_51 :
    ∀ r2, r2 < 64 → allowed (code3 49 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 51, r2, r3, r4, r5]) - hH (keyL [49, 51, r2, r3, r4, r5]) +
      hV (keyT [49, 51, r2, r3, r4, r5]) - hV (keyB [49, 51, r2, r3, r4, r5]) + FzF zq [49, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_51 = true := by decide +kernel
  simp only [chkB49_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 52, r2, r3, r4, r5]) - hH (keyL [49, 52, r2, r3, r4, r5]) +
      hV (keyT [49, 52, r2, r3, r4, r5]) - hV (keyB [49, 52, r2, r3, r4, r5]) + FzF zq [49, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_52 :
    ∀ r2, r2 < 64 → allowed (code3 49 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 52, r2, r3, r4, r5]) - hH (keyL [49, 52, r2, r3, r4, r5]) +
      hV (keyT [49, 52, r2, r3, r4, r5]) - hV (keyB [49, 52, r2, r3, r4, r5]) + FzF zq [49, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_52 = true := by decide +kernel
  simp only [chkB49_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 53, r2, r3, r4, r5]) - hH (keyL [49, 53, r2, r3, r4, r5]) +
      hV (keyT [49, 53, r2, r3, r4, r5]) - hV (keyB [49, 53, r2, r3, r4, r5]) + FzF zq [49, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_53 :
    ∀ r2, r2 < 64 → allowed (code3 49 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 53, r2, r3, r4, r5]) - hH (keyL [49, 53, r2, r3, r4, r5]) +
      hV (keyT [49, 53, r2, r3, r4, r5]) - hV (keyB [49, 53, r2, r3, r4, r5]) + FzF zq [49, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_53 = true := by decide +kernel
  simp only [chkB49_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 54, r2, r3, r4, r5]) - hH (keyL [49, 54, r2, r3, r4, r5]) +
      hV (keyT [49, 54, r2, r3, r4, r5]) - hV (keyB [49, 54, r2, r3, r4, r5]) + FzF zq [49, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_54 :
    ∀ r2, r2 < 64 → allowed (code3 49 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 54, r2, r3, r4, r5]) - hH (keyL [49, 54, r2, r3, r4, r5]) +
      hV (keyT [49, 54, r2, r3, r4, r5]) - hV (keyB [49, 54, r2, r3, r4, r5]) + FzF zq [49, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_54 = true := by decide +kernel
  simp only [chkB49_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 55, r2, r3, r4, r5]) - hH (keyL [49, 55, r2, r3, r4, r5]) +
      hV (keyT [49, 55, r2, r3, r4, r5]) - hV (keyB [49, 55, r2, r3, r4, r5]) + FzF zq [49, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_55 :
    ∀ r2, r2 < 64 → allowed (code3 49 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 55, r2, r3, r4, r5]) - hH (keyL [49, 55, r2, r3, r4, r5]) +
      hV (keyT [49, 55, r2, r3, r4, r5]) - hV (keyB [49, 55, r2, r3, r4, r5]) + FzF zq [49, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_55 = true := by decide +kernel
  simp only [chkB49_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 56, r2, r3, r4, r5]) - hH (keyL [49, 56, r2, r3, r4, r5]) +
      hV (keyT [49, 56, r2, r3, r4, r5]) - hV (keyB [49, 56, r2, r3, r4, r5]) + FzF zq [49, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_56 :
    ∀ r2, r2 < 64 → allowed (code3 49 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 56, r2, r3, r4, r5]) - hH (keyL [49, 56, r2, r3, r4, r5]) +
      hV (keyT [49, 56, r2, r3, r4, r5]) - hV (keyB [49, 56, r2, r3, r4, r5]) + FzF zq [49, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_56 = true := by decide +kernel
  simp only [chkB49_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 57, r2, r3, r4, r5]) - hH (keyL [49, 57, r2, r3, r4, r5]) +
      hV (keyT [49, 57, r2, r3, r4, r5]) - hV (keyB [49, 57, r2, r3, r4, r5]) + FzF zq [49, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_57 :
    ∀ r2, r2 < 64 → allowed (code3 49 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 57, r2, r3, r4, r5]) - hH (keyL [49, 57, r2, r3, r4, r5]) +
      hV (keyT [49, 57, r2, r3, r4, r5]) - hV (keyB [49, 57, r2, r3, r4, r5]) + FzF zq [49, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_57 = true := by decide +kernel
  simp only [chkB49_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 58, r2, r3, r4, r5]) - hH (keyL [49, 58, r2, r3, r4, r5]) +
      hV (keyT [49, 58, r2, r3, r4, r5]) - hV (keyB [49, 58, r2, r3, r4, r5]) + FzF zq [49, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_58 :
    ∀ r2, r2 < 64 → allowed (code3 49 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 58, r2, r3, r4, r5]) - hH (keyL [49, 58, r2, r3, r4, r5]) +
      hV (keyT [49, 58, r2, r3, r4, r5]) - hV (keyB [49, 58, r2, r3, r4, r5]) + FzF zq [49, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_58 = true := by decide +kernel
  simp only [chkB49_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 59, r2, r3, r4, r5]) - hH (keyL [49, 59, r2, r3, r4, r5]) +
      hV (keyT [49, 59, r2, r3, r4, r5]) - hV (keyB [49, 59, r2, r3, r4, r5]) + FzF zq [49, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_59 :
    ∀ r2, r2 < 64 → allowed (code3 49 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 59, r2, r3, r4, r5]) - hH (keyL [49, 59, r2, r3, r4, r5]) +
      hV (keyT [49, 59, r2, r3, r4, r5]) - hV (keyB [49, 59, r2, r3, r4, r5]) + FzF zq [49, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_59 = true := by decide +kernel
  simp only [chkB49_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 60, r2, r3, r4, r5]) - hH (keyL [49, 60, r2, r3, r4, r5]) +
      hV (keyT [49, 60, r2, r3, r4, r5]) - hV (keyB [49, 60, r2, r3, r4, r5]) + FzF zq [49, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_60 :
    ∀ r2, r2 < 64 → allowed (code3 49 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 60, r2, r3, r4, r5]) - hH (keyL [49, 60, r2, r3, r4, r5]) +
      hV (keyT [49, 60, r2, r3, r4, r5]) - hV (keyB [49, 60, r2, r3, r4, r5]) + FzF zq [49, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_60 = true := by decide +kernel
  simp only [chkB49_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 61, r2, r3, r4, r5]) - hH (keyL [49, 61, r2, r3, r4, r5]) +
      hV (keyT [49, 61, r2, r3, r4, r5]) - hV (keyB [49, 61, r2, r3, r4, r5]) + FzF zq [49, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_61 :
    ∀ r2, r2 < 64 → allowed (code3 49 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 61, r2, r3, r4, r5]) - hH (keyL [49, 61, r2, r3, r4, r5]) +
      hV (keyT [49, 61, r2, r3, r4, r5]) - hV (keyB [49, 61, r2, r3, r4, r5]) + FzF zq [49, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_61 = true := by decide +kernel
  simp only [chkB49_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 62, r2, r3, r4, r5]) - hH (keyL [49, 62, r2, r3, r4, r5]) +
      hV (keyT [49, 62, r2, r3, r4, r5]) - hV (keyB [49, 62, r2, r3, r4, r5]) + FzF zq [49, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_62 :
    ∀ r2, r2 < 64 → allowed (code3 49 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 62, r2, r3, r4, r5]) - hH (keyL [49, 62, r2, r3, r4, r5]) +
      hV (keyT [49, 62, r2, r3, r4, r5]) - hV (keyB [49, 62, r2, r3, r4, r5]) + FzF zq [49, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_62 = true := by decide +kernel
  simp only [chkB49_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB49_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 49 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [49, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 63, r2, r3, r4, r5]) - hH (keyL [49, 63, r2, r3, r4, r5]) +
      hV (keyT [49, 63, r2, r3, r4, r5]) - hV (keyB [49, 63, r2, r3, r4, r5]) + FzF zq [49, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk49_63 :
    ∀ r2, r2 < 64 → allowed (code3 49 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, 63, r2, r3, r4, r5]) - hH (keyL [49, 63, r2, r3, r4, r5]) +
      hV (keyT [49, 63, r2, r3, r4, r5]) - hV (keyB [49, 63, r2, r3, r4, r5]) + FzF zq [49, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB49_63 = true := by decide +kernel
  simp only [chkB49_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 49 satisfies the certificate inequality. -/
theorem chk49 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 49 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [49, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [49, r1, r2, r3, r4, r5]) - hH (keyL [49, r1, r2, r3, r4, r5]) +
      hV (keyT [49, r1, r2, r3, r4, r5]) - hV (keyB [49, r1, r2, r3, r4, r5]) + FzF zq [49, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk49_0
  · exact chk49_1
  · exact chk49_2
  · exact chk49_3
  · exact chk49_4
  · exact chk49_5
  · exact chk49_6
  · exact chk49_7
  · exact chk49_8
  · exact chk49_9
  · exact chk49_10
  · exact chk49_11
  · exact chk49_12
  · exact chk49_13
  · exact chk49_14
  · exact chk49_15
  · exact chk49_16
  · exact chk49_17
  · exact chk49_18
  · exact chk49_19
  · exact chk49_20
  · exact chk49_21
  · exact chk49_22
  · exact chk49_23
  · exact chk49_24
  · exact chk49_25
  · exact chk49_26
  · exact chk49_27
  · exact chk49_28
  · exact chk49_29
  · exact chk49_30
  · exact chk49_31
  · exact chk49_32
  · exact chk49_33
  · exact chk49_34
  · exact chk49_35
  · exact chk49_36
  · exact chk49_37
  · exact chk49_38
  · exact chk49_39
  · exact chk49_40
  · exact chk49_41
  · exact chk49_42
  · exact chk49_43
  · exact chk49_44
  · exact chk49_45
  · exact chk49_46
  · exact chk49_47
  · exact chk49_48
  · exact chk49_49
  · exact chk49_50
  · exact chk49_51
  · exact chk49_52
  · exact chk49_53
  · exact chk49_54
  · exact chk49_55
  · exact chk49_56
  · exact chk49_57
  · exact chk49_58
  · exact chk49_59
  · exact chk49_60
  · exact chk49_61
  · exact chk49_62
  · exact chk49_63

end ThinCoupled.Proto6
