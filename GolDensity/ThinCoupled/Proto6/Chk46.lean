import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB46_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 0, r2, r3, r4, r5]) - hH (keyL [46, 0, r2, r3, r4, r5]) +
      hV (keyT [46, 0, r2, r3, r4, r5]) - hV (keyB [46, 0, r2, r3, r4, r5]) + FzF zq [46, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_0 :
    ∀ r2, r2 < 64 → allowed (code3 46 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 0, r2, r3, r4, r5]) - hH (keyL [46, 0, r2, r3, r4, r5]) +
      hV (keyT [46, 0, r2, r3, r4, r5]) - hV (keyB [46, 0, r2, r3, r4, r5]) + FzF zq [46, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_0 = true := by decide +kernel
  simp only [chkB46_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 1, r2, r3, r4, r5]) - hH (keyL [46, 1, r2, r3, r4, r5]) +
      hV (keyT [46, 1, r2, r3, r4, r5]) - hV (keyB [46, 1, r2, r3, r4, r5]) + FzF zq [46, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_1 :
    ∀ r2, r2 < 64 → allowed (code3 46 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 1, r2, r3, r4, r5]) - hH (keyL [46, 1, r2, r3, r4, r5]) +
      hV (keyT [46, 1, r2, r3, r4, r5]) - hV (keyB [46, 1, r2, r3, r4, r5]) + FzF zq [46, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_1 = true := by decide +kernel
  simp only [chkB46_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 2, r2, r3, r4, r5]) - hH (keyL [46, 2, r2, r3, r4, r5]) +
      hV (keyT [46, 2, r2, r3, r4, r5]) - hV (keyB [46, 2, r2, r3, r4, r5]) + FzF zq [46, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_2 :
    ∀ r2, r2 < 64 → allowed (code3 46 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 2, r2, r3, r4, r5]) - hH (keyL [46, 2, r2, r3, r4, r5]) +
      hV (keyT [46, 2, r2, r3, r4, r5]) - hV (keyB [46, 2, r2, r3, r4, r5]) + FzF zq [46, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_2 = true := by decide +kernel
  simp only [chkB46_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 3, r2, r3, r4, r5]) - hH (keyL [46, 3, r2, r3, r4, r5]) +
      hV (keyT [46, 3, r2, r3, r4, r5]) - hV (keyB [46, 3, r2, r3, r4, r5]) + FzF zq [46, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_3 :
    ∀ r2, r2 < 64 → allowed (code3 46 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 3, r2, r3, r4, r5]) - hH (keyL [46, 3, r2, r3, r4, r5]) +
      hV (keyT [46, 3, r2, r3, r4, r5]) - hV (keyB [46, 3, r2, r3, r4, r5]) + FzF zq [46, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_3 = true := by decide +kernel
  simp only [chkB46_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 4, r2, r3, r4, r5]) - hH (keyL [46, 4, r2, r3, r4, r5]) +
      hV (keyT [46, 4, r2, r3, r4, r5]) - hV (keyB [46, 4, r2, r3, r4, r5]) + FzF zq [46, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_4 :
    ∀ r2, r2 < 64 → allowed (code3 46 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 4, r2, r3, r4, r5]) - hH (keyL [46, 4, r2, r3, r4, r5]) +
      hV (keyT [46, 4, r2, r3, r4, r5]) - hV (keyB [46, 4, r2, r3, r4, r5]) + FzF zq [46, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_4 = true := by decide +kernel
  simp only [chkB46_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 5, r2, r3, r4, r5]) - hH (keyL [46, 5, r2, r3, r4, r5]) +
      hV (keyT [46, 5, r2, r3, r4, r5]) - hV (keyB [46, 5, r2, r3, r4, r5]) + FzF zq [46, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_5 :
    ∀ r2, r2 < 64 → allowed (code3 46 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 5, r2, r3, r4, r5]) - hH (keyL [46, 5, r2, r3, r4, r5]) +
      hV (keyT [46, 5, r2, r3, r4, r5]) - hV (keyB [46, 5, r2, r3, r4, r5]) + FzF zq [46, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_5 = true := by decide +kernel
  simp only [chkB46_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 6, r2, r3, r4, r5]) - hH (keyL [46, 6, r2, r3, r4, r5]) +
      hV (keyT [46, 6, r2, r3, r4, r5]) - hV (keyB [46, 6, r2, r3, r4, r5]) + FzF zq [46, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_6 :
    ∀ r2, r2 < 64 → allowed (code3 46 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 6, r2, r3, r4, r5]) - hH (keyL [46, 6, r2, r3, r4, r5]) +
      hV (keyT [46, 6, r2, r3, r4, r5]) - hV (keyB [46, 6, r2, r3, r4, r5]) + FzF zq [46, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_6 = true := by decide +kernel
  simp only [chkB46_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 7, r2, r3, r4, r5]) - hH (keyL [46, 7, r2, r3, r4, r5]) +
      hV (keyT [46, 7, r2, r3, r4, r5]) - hV (keyB [46, 7, r2, r3, r4, r5]) + FzF zq [46, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_7 :
    ∀ r2, r2 < 64 → allowed (code3 46 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 7, r2, r3, r4, r5]) - hH (keyL [46, 7, r2, r3, r4, r5]) +
      hV (keyT [46, 7, r2, r3, r4, r5]) - hV (keyB [46, 7, r2, r3, r4, r5]) + FzF zq [46, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_7 = true := by decide +kernel
  simp only [chkB46_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 8, r2, r3, r4, r5]) - hH (keyL [46, 8, r2, r3, r4, r5]) +
      hV (keyT [46, 8, r2, r3, r4, r5]) - hV (keyB [46, 8, r2, r3, r4, r5]) + FzF zq [46, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_8 :
    ∀ r2, r2 < 64 → allowed (code3 46 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 8, r2, r3, r4, r5]) - hH (keyL [46, 8, r2, r3, r4, r5]) +
      hV (keyT [46, 8, r2, r3, r4, r5]) - hV (keyB [46, 8, r2, r3, r4, r5]) + FzF zq [46, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_8 = true := by decide +kernel
  simp only [chkB46_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 9, r2, r3, r4, r5]) - hH (keyL [46, 9, r2, r3, r4, r5]) +
      hV (keyT [46, 9, r2, r3, r4, r5]) - hV (keyB [46, 9, r2, r3, r4, r5]) + FzF zq [46, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_9 :
    ∀ r2, r2 < 64 → allowed (code3 46 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 9, r2, r3, r4, r5]) - hH (keyL [46, 9, r2, r3, r4, r5]) +
      hV (keyT [46, 9, r2, r3, r4, r5]) - hV (keyB [46, 9, r2, r3, r4, r5]) + FzF zq [46, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_9 = true := by decide +kernel
  simp only [chkB46_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 10, r2, r3, r4, r5]) - hH (keyL [46, 10, r2, r3, r4, r5]) +
      hV (keyT [46, 10, r2, r3, r4, r5]) - hV (keyB [46, 10, r2, r3, r4, r5]) + FzF zq [46, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_10 :
    ∀ r2, r2 < 64 → allowed (code3 46 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 10, r2, r3, r4, r5]) - hH (keyL [46, 10, r2, r3, r4, r5]) +
      hV (keyT [46, 10, r2, r3, r4, r5]) - hV (keyB [46, 10, r2, r3, r4, r5]) + FzF zq [46, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_10 = true := by decide +kernel
  simp only [chkB46_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 11, r2, r3, r4, r5]) - hH (keyL [46, 11, r2, r3, r4, r5]) +
      hV (keyT [46, 11, r2, r3, r4, r5]) - hV (keyB [46, 11, r2, r3, r4, r5]) + FzF zq [46, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_11 :
    ∀ r2, r2 < 64 → allowed (code3 46 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 11, r2, r3, r4, r5]) - hH (keyL [46, 11, r2, r3, r4, r5]) +
      hV (keyT [46, 11, r2, r3, r4, r5]) - hV (keyB [46, 11, r2, r3, r4, r5]) + FzF zq [46, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_11 = true := by decide +kernel
  simp only [chkB46_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 12, r2, r3, r4, r5]) - hH (keyL [46, 12, r2, r3, r4, r5]) +
      hV (keyT [46, 12, r2, r3, r4, r5]) - hV (keyB [46, 12, r2, r3, r4, r5]) + FzF zq [46, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_12 :
    ∀ r2, r2 < 64 → allowed (code3 46 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 12, r2, r3, r4, r5]) - hH (keyL [46, 12, r2, r3, r4, r5]) +
      hV (keyT [46, 12, r2, r3, r4, r5]) - hV (keyB [46, 12, r2, r3, r4, r5]) + FzF zq [46, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_12 = true := by decide +kernel
  simp only [chkB46_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 13, r2, r3, r4, r5]) - hH (keyL [46, 13, r2, r3, r4, r5]) +
      hV (keyT [46, 13, r2, r3, r4, r5]) - hV (keyB [46, 13, r2, r3, r4, r5]) + FzF zq [46, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_13 :
    ∀ r2, r2 < 64 → allowed (code3 46 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 13, r2, r3, r4, r5]) - hH (keyL [46, 13, r2, r3, r4, r5]) +
      hV (keyT [46, 13, r2, r3, r4, r5]) - hV (keyB [46, 13, r2, r3, r4, r5]) + FzF zq [46, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_13 = true := by decide +kernel
  simp only [chkB46_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 14, r2, r3, r4, r5]) - hH (keyL [46, 14, r2, r3, r4, r5]) +
      hV (keyT [46, 14, r2, r3, r4, r5]) - hV (keyB [46, 14, r2, r3, r4, r5]) + FzF zq [46, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_14 :
    ∀ r2, r2 < 64 → allowed (code3 46 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 14, r2, r3, r4, r5]) - hH (keyL [46, 14, r2, r3, r4, r5]) +
      hV (keyT [46, 14, r2, r3, r4, r5]) - hV (keyB [46, 14, r2, r3, r4, r5]) + FzF zq [46, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_14 = true := by decide +kernel
  simp only [chkB46_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 15, r2, r3, r4, r5]) - hH (keyL [46, 15, r2, r3, r4, r5]) +
      hV (keyT [46, 15, r2, r3, r4, r5]) - hV (keyB [46, 15, r2, r3, r4, r5]) + FzF zq [46, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_15 :
    ∀ r2, r2 < 64 → allowed (code3 46 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 15, r2, r3, r4, r5]) - hH (keyL [46, 15, r2, r3, r4, r5]) +
      hV (keyT [46, 15, r2, r3, r4, r5]) - hV (keyB [46, 15, r2, r3, r4, r5]) + FzF zq [46, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_15 = true := by decide +kernel
  simp only [chkB46_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 16, r2, r3, r4, r5]) - hH (keyL [46, 16, r2, r3, r4, r5]) +
      hV (keyT [46, 16, r2, r3, r4, r5]) - hV (keyB [46, 16, r2, r3, r4, r5]) + FzF zq [46, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_16 :
    ∀ r2, r2 < 64 → allowed (code3 46 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 16, r2, r3, r4, r5]) - hH (keyL [46, 16, r2, r3, r4, r5]) +
      hV (keyT [46, 16, r2, r3, r4, r5]) - hV (keyB [46, 16, r2, r3, r4, r5]) + FzF zq [46, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_16 = true := by decide +kernel
  simp only [chkB46_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 17, r2, r3, r4, r5]) - hH (keyL [46, 17, r2, r3, r4, r5]) +
      hV (keyT [46, 17, r2, r3, r4, r5]) - hV (keyB [46, 17, r2, r3, r4, r5]) + FzF zq [46, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_17 :
    ∀ r2, r2 < 64 → allowed (code3 46 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 17, r2, r3, r4, r5]) - hH (keyL [46, 17, r2, r3, r4, r5]) +
      hV (keyT [46, 17, r2, r3, r4, r5]) - hV (keyB [46, 17, r2, r3, r4, r5]) + FzF zq [46, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_17 = true := by decide +kernel
  simp only [chkB46_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 18, r2, r3, r4, r5]) - hH (keyL [46, 18, r2, r3, r4, r5]) +
      hV (keyT [46, 18, r2, r3, r4, r5]) - hV (keyB [46, 18, r2, r3, r4, r5]) + FzF zq [46, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_18 :
    ∀ r2, r2 < 64 → allowed (code3 46 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 18, r2, r3, r4, r5]) - hH (keyL [46, 18, r2, r3, r4, r5]) +
      hV (keyT [46, 18, r2, r3, r4, r5]) - hV (keyB [46, 18, r2, r3, r4, r5]) + FzF zq [46, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_18 = true := by decide +kernel
  simp only [chkB46_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 19, r2, r3, r4, r5]) - hH (keyL [46, 19, r2, r3, r4, r5]) +
      hV (keyT [46, 19, r2, r3, r4, r5]) - hV (keyB [46, 19, r2, r3, r4, r5]) + FzF zq [46, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_19 :
    ∀ r2, r2 < 64 → allowed (code3 46 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 19, r2, r3, r4, r5]) - hH (keyL [46, 19, r2, r3, r4, r5]) +
      hV (keyT [46, 19, r2, r3, r4, r5]) - hV (keyB [46, 19, r2, r3, r4, r5]) + FzF zq [46, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_19 = true := by decide +kernel
  simp only [chkB46_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 20, r2, r3, r4, r5]) - hH (keyL [46, 20, r2, r3, r4, r5]) +
      hV (keyT [46, 20, r2, r3, r4, r5]) - hV (keyB [46, 20, r2, r3, r4, r5]) + FzF zq [46, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_20 :
    ∀ r2, r2 < 64 → allowed (code3 46 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 20, r2, r3, r4, r5]) - hH (keyL [46, 20, r2, r3, r4, r5]) +
      hV (keyT [46, 20, r2, r3, r4, r5]) - hV (keyB [46, 20, r2, r3, r4, r5]) + FzF zq [46, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_20 = true := by decide +kernel
  simp only [chkB46_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 21, r2, r3, r4, r5]) - hH (keyL [46, 21, r2, r3, r4, r5]) +
      hV (keyT [46, 21, r2, r3, r4, r5]) - hV (keyB [46, 21, r2, r3, r4, r5]) + FzF zq [46, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_21 :
    ∀ r2, r2 < 64 → allowed (code3 46 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 21, r2, r3, r4, r5]) - hH (keyL [46, 21, r2, r3, r4, r5]) +
      hV (keyT [46, 21, r2, r3, r4, r5]) - hV (keyB [46, 21, r2, r3, r4, r5]) + FzF zq [46, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_21 = true := by decide +kernel
  simp only [chkB46_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 22, r2, r3, r4, r5]) - hH (keyL [46, 22, r2, r3, r4, r5]) +
      hV (keyT [46, 22, r2, r3, r4, r5]) - hV (keyB [46, 22, r2, r3, r4, r5]) + FzF zq [46, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_22 :
    ∀ r2, r2 < 64 → allowed (code3 46 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 22, r2, r3, r4, r5]) - hH (keyL [46, 22, r2, r3, r4, r5]) +
      hV (keyT [46, 22, r2, r3, r4, r5]) - hV (keyB [46, 22, r2, r3, r4, r5]) + FzF zq [46, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_22 = true := by decide +kernel
  simp only [chkB46_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 23, r2, r3, r4, r5]) - hH (keyL [46, 23, r2, r3, r4, r5]) +
      hV (keyT [46, 23, r2, r3, r4, r5]) - hV (keyB [46, 23, r2, r3, r4, r5]) + FzF zq [46, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_23 :
    ∀ r2, r2 < 64 → allowed (code3 46 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 23, r2, r3, r4, r5]) - hH (keyL [46, 23, r2, r3, r4, r5]) +
      hV (keyT [46, 23, r2, r3, r4, r5]) - hV (keyB [46, 23, r2, r3, r4, r5]) + FzF zq [46, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_23 = true := by decide +kernel
  simp only [chkB46_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 24, r2, r3, r4, r5]) - hH (keyL [46, 24, r2, r3, r4, r5]) +
      hV (keyT [46, 24, r2, r3, r4, r5]) - hV (keyB [46, 24, r2, r3, r4, r5]) + FzF zq [46, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_24 :
    ∀ r2, r2 < 64 → allowed (code3 46 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 24, r2, r3, r4, r5]) - hH (keyL [46, 24, r2, r3, r4, r5]) +
      hV (keyT [46, 24, r2, r3, r4, r5]) - hV (keyB [46, 24, r2, r3, r4, r5]) + FzF zq [46, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_24 = true := by decide +kernel
  simp only [chkB46_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 25, r2, r3, r4, r5]) - hH (keyL [46, 25, r2, r3, r4, r5]) +
      hV (keyT [46, 25, r2, r3, r4, r5]) - hV (keyB [46, 25, r2, r3, r4, r5]) + FzF zq [46, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_25 :
    ∀ r2, r2 < 64 → allowed (code3 46 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 25, r2, r3, r4, r5]) - hH (keyL [46, 25, r2, r3, r4, r5]) +
      hV (keyT [46, 25, r2, r3, r4, r5]) - hV (keyB [46, 25, r2, r3, r4, r5]) + FzF zq [46, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_25 = true := by decide +kernel
  simp only [chkB46_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 26, r2, r3, r4, r5]) - hH (keyL [46, 26, r2, r3, r4, r5]) +
      hV (keyT [46, 26, r2, r3, r4, r5]) - hV (keyB [46, 26, r2, r3, r4, r5]) + FzF zq [46, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_26 :
    ∀ r2, r2 < 64 → allowed (code3 46 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 26, r2, r3, r4, r5]) - hH (keyL [46, 26, r2, r3, r4, r5]) +
      hV (keyT [46, 26, r2, r3, r4, r5]) - hV (keyB [46, 26, r2, r3, r4, r5]) + FzF zq [46, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_26 = true := by decide +kernel
  simp only [chkB46_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 27, r2, r3, r4, r5]) - hH (keyL [46, 27, r2, r3, r4, r5]) +
      hV (keyT [46, 27, r2, r3, r4, r5]) - hV (keyB [46, 27, r2, r3, r4, r5]) + FzF zq [46, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_27 :
    ∀ r2, r2 < 64 → allowed (code3 46 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 27, r2, r3, r4, r5]) - hH (keyL [46, 27, r2, r3, r4, r5]) +
      hV (keyT [46, 27, r2, r3, r4, r5]) - hV (keyB [46, 27, r2, r3, r4, r5]) + FzF zq [46, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_27 = true := by decide +kernel
  simp only [chkB46_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 28, r2, r3, r4, r5]) - hH (keyL [46, 28, r2, r3, r4, r5]) +
      hV (keyT [46, 28, r2, r3, r4, r5]) - hV (keyB [46, 28, r2, r3, r4, r5]) + FzF zq [46, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_28 :
    ∀ r2, r2 < 64 → allowed (code3 46 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 28, r2, r3, r4, r5]) - hH (keyL [46, 28, r2, r3, r4, r5]) +
      hV (keyT [46, 28, r2, r3, r4, r5]) - hV (keyB [46, 28, r2, r3, r4, r5]) + FzF zq [46, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_28 = true := by decide +kernel
  simp only [chkB46_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 29, r2, r3, r4, r5]) - hH (keyL [46, 29, r2, r3, r4, r5]) +
      hV (keyT [46, 29, r2, r3, r4, r5]) - hV (keyB [46, 29, r2, r3, r4, r5]) + FzF zq [46, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_29 :
    ∀ r2, r2 < 64 → allowed (code3 46 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 29, r2, r3, r4, r5]) - hH (keyL [46, 29, r2, r3, r4, r5]) +
      hV (keyT [46, 29, r2, r3, r4, r5]) - hV (keyB [46, 29, r2, r3, r4, r5]) + FzF zq [46, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_29 = true := by decide +kernel
  simp only [chkB46_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 30, r2, r3, r4, r5]) - hH (keyL [46, 30, r2, r3, r4, r5]) +
      hV (keyT [46, 30, r2, r3, r4, r5]) - hV (keyB [46, 30, r2, r3, r4, r5]) + FzF zq [46, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_30 :
    ∀ r2, r2 < 64 → allowed (code3 46 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 30, r2, r3, r4, r5]) - hH (keyL [46, 30, r2, r3, r4, r5]) +
      hV (keyT [46, 30, r2, r3, r4, r5]) - hV (keyB [46, 30, r2, r3, r4, r5]) + FzF zq [46, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_30 = true := by decide +kernel
  simp only [chkB46_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 31, r2, r3, r4, r5]) - hH (keyL [46, 31, r2, r3, r4, r5]) +
      hV (keyT [46, 31, r2, r3, r4, r5]) - hV (keyB [46, 31, r2, r3, r4, r5]) + FzF zq [46, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_31 :
    ∀ r2, r2 < 64 → allowed (code3 46 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 31, r2, r3, r4, r5]) - hH (keyL [46, 31, r2, r3, r4, r5]) +
      hV (keyT [46, 31, r2, r3, r4, r5]) - hV (keyB [46, 31, r2, r3, r4, r5]) + FzF zq [46, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_31 = true := by decide +kernel
  simp only [chkB46_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 32, r2, r3, r4, r5]) - hH (keyL [46, 32, r2, r3, r4, r5]) +
      hV (keyT [46, 32, r2, r3, r4, r5]) - hV (keyB [46, 32, r2, r3, r4, r5]) + FzF zq [46, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_32 :
    ∀ r2, r2 < 64 → allowed (code3 46 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 32, r2, r3, r4, r5]) - hH (keyL [46, 32, r2, r3, r4, r5]) +
      hV (keyT [46, 32, r2, r3, r4, r5]) - hV (keyB [46, 32, r2, r3, r4, r5]) + FzF zq [46, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_32 = true := by decide +kernel
  simp only [chkB46_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 33, r2, r3, r4, r5]) - hH (keyL [46, 33, r2, r3, r4, r5]) +
      hV (keyT [46, 33, r2, r3, r4, r5]) - hV (keyB [46, 33, r2, r3, r4, r5]) + FzF zq [46, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_33 :
    ∀ r2, r2 < 64 → allowed (code3 46 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 33, r2, r3, r4, r5]) - hH (keyL [46, 33, r2, r3, r4, r5]) +
      hV (keyT [46, 33, r2, r3, r4, r5]) - hV (keyB [46, 33, r2, r3, r4, r5]) + FzF zq [46, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_33 = true := by decide +kernel
  simp only [chkB46_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 34, r2, r3, r4, r5]) - hH (keyL [46, 34, r2, r3, r4, r5]) +
      hV (keyT [46, 34, r2, r3, r4, r5]) - hV (keyB [46, 34, r2, r3, r4, r5]) + FzF zq [46, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_34 :
    ∀ r2, r2 < 64 → allowed (code3 46 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 34, r2, r3, r4, r5]) - hH (keyL [46, 34, r2, r3, r4, r5]) +
      hV (keyT [46, 34, r2, r3, r4, r5]) - hV (keyB [46, 34, r2, r3, r4, r5]) + FzF zq [46, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_34 = true := by decide +kernel
  simp only [chkB46_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 35, r2, r3, r4, r5]) - hH (keyL [46, 35, r2, r3, r4, r5]) +
      hV (keyT [46, 35, r2, r3, r4, r5]) - hV (keyB [46, 35, r2, r3, r4, r5]) + FzF zq [46, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_35 :
    ∀ r2, r2 < 64 → allowed (code3 46 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 35, r2, r3, r4, r5]) - hH (keyL [46, 35, r2, r3, r4, r5]) +
      hV (keyT [46, 35, r2, r3, r4, r5]) - hV (keyB [46, 35, r2, r3, r4, r5]) + FzF zq [46, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_35 = true := by decide +kernel
  simp only [chkB46_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 36, r2, r3, r4, r5]) - hH (keyL [46, 36, r2, r3, r4, r5]) +
      hV (keyT [46, 36, r2, r3, r4, r5]) - hV (keyB [46, 36, r2, r3, r4, r5]) + FzF zq [46, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_36 :
    ∀ r2, r2 < 64 → allowed (code3 46 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 36, r2, r3, r4, r5]) - hH (keyL [46, 36, r2, r3, r4, r5]) +
      hV (keyT [46, 36, r2, r3, r4, r5]) - hV (keyB [46, 36, r2, r3, r4, r5]) + FzF zq [46, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_36 = true := by decide +kernel
  simp only [chkB46_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 37, r2, r3, r4, r5]) - hH (keyL [46, 37, r2, r3, r4, r5]) +
      hV (keyT [46, 37, r2, r3, r4, r5]) - hV (keyB [46, 37, r2, r3, r4, r5]) + FzF zq [46, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_37 :
    ∀ r2, r2 < 64 → allowed (code3 46 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 37, r2, r3, r4, r5]) - hH (keyL [46, 37, r2, r3, r4, r5]) +
      hV (keyT [46, 37, r2, r3, r4, r5]) - hV (keyB [46, 37, r2, r3, r4, r5]) + FzF zq [46, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_37 = true := by decide +kernel
  simp only [chkB46_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 38, r2, r3, r4, r5]) - hH (keyL [46, 38, r2, r3, r4, r5]) +
      hV (keyT [46, 38, r2, r3, r4, r5]) - hV (keyB [46, 38, r2, r3, r4, r5]) + FzF zq [46, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_38 :
    ∀ r2, r2 < 64 → allowed (code3 46 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 38, r2, r3, r4, r5]) - hH (keyL [46, 38, r2, r3, r4, r5]) +
      hV (keyT [46, 38, r2, r3, r4, r5]) - hV (keyB [46, 38, r2, r3, r4, r5]) + FzF zq [46, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_38 = true := by decide +kernel
  simp only [chkB46_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 39, r2, r3, r4, r5]) - hH (keyL [46, 39, r2, r3, r4, r5]) +
      hV (keyT [46, 39, r2, r3, r4, r5]) - hV (keyB [46, 39, r2, r3, r4, r5]) + FzF zq [46, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_39 :
    ∀ r2, r2 < 64 → allowed (code3 46 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 39, r2, r3, r4, r5]) - hH (keyL [46, 39, r2, r3, r4, r5]) +
      hV (keyT [46, 39, r2, r3, r4, r5]) - hV (keyB [46, 39, r2, r3, r4, r5]) + FzF zq [46, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_39 = true := by decide +kernel
  simp only [chkB46_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 40, r2, r3, r4, r5]) - hH (keyL [46, 40, r2, r3, r4, r5]) +
      hV (keyT [46, 40, r2, r3, r4, r5]) - hV (keyB [46, 40, r2, r3, r4, r5]) + FzF zq [46, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_40 :
    ∀ r2, r2 < 64 → allowed (code3 46 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 40, r2, r3, r4, r5]) - hH (keyL [46, 40, r2, r3, r4, r5]) +
      hV (keyT [46, 40, r2, r3, r4, r5]) - hV (keyB [46, 40, r2, r3, r4, r5]) + FzF zq [46, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_40 = true := by decide +kernel
  simp only [chkB46_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 41, r2, r3, r4, r5]) - hH (keyL [46, 41, r2, r3, r4, r5]) +
      hV (keyT [46, 41, r2, r3, r4, r5]) - hV (keyB [46, 41, r2, r3, r4, r5]) + FzF zq [46, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_41 :
    ∀ r2, r2 < 64 → allowed (code3 46 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 41, r2, r3, r4, r5]) - hH (keyL [46, 41, r2, r3, r4, r5]) +
      hV (keyT [46, 41, r2, r3, r4, r5]) - hV (keyB [46, 41, r2, r3, r4, r5]) + FzF zq [46, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_41 = true := by decide +kernel
  simp only [chkB46_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 42, r2, r3, r4, r5]) - hH (keyL [46, 42, r2, r3, r4, r5]) +
      hV (keyT [46, 42, r2, r3, r4, r5]) - hV (keyB [46, 42, r2, r3, r4, r5]) + FzF zq [46, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_42 :
    ∀ r2, r2 < 64 → allowed (code3 46 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 42, r2, r3, r4, r5]) - hH (keyL [46, 42, r2, r3, r4, r5]) +
      hV (keyT [46, 42, r2, r3, r4, r5]) - hV (keyB [46, 42, r2, r3, r4, r5]) + FzF zq [46, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_42 = true := by decide +kernel
  simp only [chkB46_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 43, r2, r3, r4, r5]) - hH (keyL [46, 43, r2, r3, r4, r5]) +
      hV (keyT [46, 43, r2, r3, r4, r5]) - hV (keyB [46, 43, r2, r3, r4, r5]) + FzF zq [46, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_43 :
    ∀ r2, r2 < 64 → allowed (code3 46 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 43, r2, r3, r4, r5]) - hH (keyL [46, 43, r2, r3, r4, r5]) +
      hV (keyT [46, 43, r2, r3, r4, r5]) - hV (keyB [46, 43, r2, r3, r4, r5]) + FzF zq [46, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_43 = true := by decide +kernel
  simp only [chkB46_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 44, r2, r3, r4, r5]) - hH (keyL [46, 44, r2, r3, r4, r5]) +
      hV (keyT [46, 44, r2, r3, r4, r5]) - hV (keyB [46, 44, r2, r3, r4, r5]) + FzF zq [46, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_44 :
    ∀ r2, r2 < 64 → allowed (code3 46 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 44, r2, r3, r4, r5]) - hH (keyL [46, 44, r2, r3, r4, r5]) +
      hV (keyT [46, 44, r2, r3, r4, r5]) - hV (keyB [46, 44, r2, r3, r4, r5]) + FzF zq [46, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_44 = true := by decide +kernel
  simp only [chkB46_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 45, r2, r3, r4, r5]) - hH (keyL [46, 45, r2, r3, r4, r5]) +
      hV (keyT [46, 45, r2, r3, r4, r5]) - hV (keyB [46, 45, r2, r3, r4, r5]) + FzF zq [46, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_45 :
    ∀ r2, r2 < 64 → allowed (code3 46 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 45, r2, r3, r4, r5]) - hH (keyL [46, 45, r2, r3, r4, r5]) +
      hV (keyT [46, 45, r2, r3, r4, r5]) - hV (keyB [46, 45, r2, r3, r4, r5]) + FzF zq [46, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_45 = true := by decide +kernel
  simp only [chkB46_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 46, r2, r3, r4, r5]) - hH (keyL [46, 46, r2, r3, r4, r5]) +
      hV (keyT [46, 46, r2, r3, r4, r5]) - hV (keyB [46, 46, r2, r3, r4, r5]) + FzF zq [46, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_46 :
    ∀ r2, r2 < 64 → allowed (code3 46 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 46, r2, r3, r4, r5]) - hH (keyL [46, 46, r2, r3, r4, r5]) +
      hV (keyT [46, 46, r2, r3, r4, r5]) - hV (keyB [46, 46, r2, r3, r4, r5]) + FzF zq [46, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_46 = true := by decide +kernel
  simp only [chkB46_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 47, r2, r3, r4, r5]) - hH (keyL [46, 47, r2, r3, r4, r5]) +
      hV (keyT [46, 47, r2, r3, r4, r5]) - hV (keyB [46, 47, r2, r3, r4, r5]) + FzF zq [46, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_47 :
    ∀ r2, r2 < 64 → allowed (code3 46 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 47, r2, r3, r4, r5]) - hH (keyL [46, 47, r2, r3, r4, r5]) +
      hV (keyT [46, 47, r2, r3, r4, r5]) - hV (keyB [46, 47, r2, r3, r4, r5]) + FzF zq [46, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_47 = true := by decide +kernel
  simp only [chkB46_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 48, r2, r3, r4, r5]) - hH (keyL [46, 48, r2, r3, r4, r5]) +
      hV (keyT [46, 48, r2, r3, r4, r5]) - hV (keyB [46, 48, r2, r3, r4, r5]) + FzF zq [46, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_48 :
    ∀ r2, r2 < 64 → allowed (code3 46 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 48, r2, r3, r4, r5]) - hH (keyL [46, 48, r2, r3, r4, r5]) +
      hV (keyT [46, 48, r2, r3, r4, r5]) - hV (keyB [46, 48, r2, r3, r4, r5]) + FzF zq [46, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_48 = true := by decide +kernel
  simp only [chkB46_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 49, r2, r3, r4, r5]) - hH (keyL [46, 49, r2, r3, r4, r5]) +
      hV (keyT [46, 49, r2, r3, r4, r5]) - hV (keyB [46, 49, r2, r3, r4, r5]) + FzF zq [46, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_49 :
    ∀ r2, r2 < 64 → allowed (code3 46 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 49, r2, r3, r4, r5]) - hH (keyL [46, 49, r2, r3, r4, r5]) +
      hV (keyT [46, 49, r2, r3, r4, r5]) - hV (keyB [46, 49, r2, r3, r4, r5]) + FzF zq [46, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_49 = true := by decide +kernel
  simp only [chkB46_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 50, r2, r3, r4, r5]) - hH (keyL [46, 50, r2, r3, r4, r5]) +
      hV (keyT [46, 50, r2, r3, r4, r5]) - hV (keyB [46, 50, r2, r3, r4, r5]) + FzF zq [46, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_50 :
    ∀ r2, r2 < 64 → allowed (code3 46 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 50, r2, r3, r4, r5]) - hH (keyL [46, 50, r2, r3, r4, r5]) +
      hV (keyT [46, 50, r2, r3, r4, r5]) - hV (keyB [46, 50, r2, r3, r4, r5]) + FzF zq [46, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_50 = true := by decide +kernel
  simp only [chkB46_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 51, r2, r3, r4, r5]) - hH (keyL [46, 51, r2, r3, r4, r5]) +
      hV (keyT [46, 51, r2, r3, r4, r5]) - hV (keyB [46, 51, r2, r3, r4, r5]) + FzF zq [46, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_51 :
    ∀ r2, r2 < 64 → allowed (code3 46 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 51, r2, r3, r4, r5]) - hH (keyL [46, 51, r2, r3, r4, r5]) +
      hV (keyT [46, 51, r2, r3, r4, r5]) - hV (keyB [46, 51, r2, r3, r4, r5]) + FzF zq [46, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_51 = true := by decide +kernel
  simp only [chkB46_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 52, r2, r3, r4, r5]) - hH (keyL [46, 52, r2, r3, r4, r5]) +
      hV (keyT [46, 52, r2, r3, r4, r5]) - hV (keyB [46, 52, r2, r3, r4, r5]) + FzF zq [46, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_52 :
    ∀ r2, r2 < 64 → allowed (code3 46 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 52, r2, r3, r4, r5]) - hH (keyL [46, 52, r2, r3, r4, r5]) +
      hV (keyT [46, 52, r2, r3, r4, r5]) - hV (keyB [46, 52, r2, r3, r4, r5]) + FzF zq [46, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_52 = true := by decide +kernel
  simp only [chkB46_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 53, r2, r3, r4, r5]) - hH (keyL [46, 53, r2, r3, r4, r5]) +
      hV (keyT [46, 53, r2, r3, r4, r5]) - hV (keyB [46, 53, r2, r3, r4, r5]) + FzF zq [46, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_53 :
    ∀ r2, r2 < 64 → allowed (code3 46 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 53, r2, r3, r4, r5]) - hH (keyL [46, 53, r2, r3, r4, r5]) +
      hV (keyT [46, 53, r2, r3, r4, r5]) - hV (keyB [46, 53, r2, r3, r4, r5]) + FzF zq [46, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_53 = true := by decide +kernel
  simp only [chkB46_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 54, r2, r3, r4, r5]) - hH (keyL [46, 54, r2, r3, r4, r5]) +
      hV (keyT [46, 54, r2, r3, r4, r5]) - hV (keyB [46, 54, r2, r3, r4, r5]) + FzF zq [46, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_54 :
    ∀ r2, r2 < 64 → allowed (code3 46 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 54, r2, r3, r4, r5]) - hH (keyL [46, 54, r2, r3, r4, r5]) +
      hV (keyT [46, 54, r2, r3, r4, r5]) - hV (keyB [46, 54, r2, r3, r4, r5]) + FzF zq [46, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_54 = true := by decide +kernel
  simp only [chkB46_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 55, r2, r3, r4, r5]) - hH (keyL [46, 55, r2, r3, r4, r5]) +
      hV (keyT [46, 55, r2, r3, r4, r5]) - hV (keyB [46, 55, r2, r3, r4, r5]) + FzF zq [46, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_55 :
    ∀ r2, r2 < 64 → allowed (code3 46 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 55, r2, r3, r4, r5]) - hH (keyL [46, 55, r2, r3, r4, r5]) +
      hV (keyT [46, 55, r2, r3, r4, r5]) - hV (keyB [46, 55, r2, r3, r4, r5]) + FzF zq [46, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_55 = true := by decide +kernel
  simp only [chkB46_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 56, r2, r3, r4, r5]) - hH (keyL [46, 56, r2, r3, r4, r5]) +
      hV (keyT [46, 56, r2, r3, r4, r5]) - hV (keyB [46, 56, r2, r3, r4, r5]) + FzF zq [46, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_56 :
    ∀ r2, r2 < 64 → allowed (code3 46 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 56, r2, r3, r4, r5]) - hH (keyL [46, 56, r2, r3, r4, r5]) +
      hV (keyT [46, 56, r2, r3, r4, r5]) - hV (keyB [46, 56, r2, r3, r4, r5]) + FzF zq [46, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_56 = true := by decide +kernel
  simp only [chkB46_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 57, r2, r3, r4, r5]) - hH (keyL [46, 57, r2, r3, r4, r5]) +
      hV (keyT [46, 57, r2, r3, r4, r5]) - hV (keyB [46, 57, r2, r3, r4, r5]) + FzF zq [46, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_57 :
    ∀ r2, r2 < 64 → allowed (code3 46 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 57, r2, r3, r4, r5]) - hH (keyL [46, 57, r2, r3, r4, r5]) +
      hV (keyT [46, 57, r2, r3, r4, r5]) - hV (keyB [46, 57, r2, r3, r4, r5]) + FzF zq [46, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_57 = true := by decide +kernel
  simp only [chkB46_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 58, r2, r3, r4, r5]) - hH (keyL [46, 58, r2, r3, r4, r5]) +
      hV (keyT [46, 58, r2, r3, r4, r5]) - hV (keyB [46, 58, r2, r3, r4, r5]) + FzF zq [46, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_58 :
    ∀ r2, r2 < 64 → allowed (code3 46 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 58, r2, r3, r4, r5]) - hH (keyL [46, 58, r2, r3, r4, r5]) +
      hV (keyT [46, 58, r2, r3, r4, r5]) - hV (keyB [46, 58, r2, r3, r4, r5]) + FzF zq [46, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_58 = true := by decide +kernel
  simp only [chkB46_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 59, r2, r3, r4, r5]) - hH (keyL [46, 59, r2, r3, r4, r5]) +
      hV (keyT [46, 59, r2, r3, r4, r5]) - hV (keyB [46, 59, r2, r3, r4, r5]) + FzF zq [46, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_59 :
    ∀ r2, r2 < 64 → allowed (code3 46 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 59, r2, r3, r4, r5]) - hH (keyL [46, 59, r2, r3, r4, r5]) +
      hV (keyT [46, 59, r2, r3, r4, r5]) - hV (keyB [46, 59, r2, r3, r4, r5]) + FzF zq [46, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_59 = true := by decide +kernel
  simp only [chkB46_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 60, r2, r3, r4, r5]) - hH (keyL [46, 60, r2, r3, r4, r5]) +
      hV (keyT [46, 60, r2, r3, r4, r5]) - hV (keyB [46, 60, r2, r3, r4, r5]) + FzF zq [46, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_60 :
    ∀ r2, r2 < 64 → allowed (code3 46 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 60, r2, r3, r4, r5]) - hH (keyL [46, 60, r2, r3, r4, r5]) +
      hV (keyT [46, 60, r2, r3, r4, r5]) - hV (keyB [46, 60, r2, r3, r4, r5]) + FzF zq [46, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_60 = true := by decide +kernel
  simp only [chkB46_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 61, r2, r3, r4, r5]) - hH (keyL [46, 61, r2, r3, r4, r5]) +
      hV (keyT [46, 61, r2, r3, r4, r5]) - hV (keyB [46, 61, r2, r3, r4, r5]) + FzF zq [46, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_61 :
    ∀ r2, r2 < 64 → allowed (code3 46 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 61, r2, r3, r4, r5]) - hH (keyL [46, 61, r2, r3, r4, r5]) +
      hV (keyT [46, 61, r2, r3, r4, r5]) - hV (keyB [46, 61, r2, r3, r4, r5]) + FzF zq [46, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_61 = true := by decide +kernel
  simp only [chkB46_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 62, r2, r3, r4, r5]) - hH (keyL [46, 62, r2, r3, r4, r5]) +
      hV (keyT [46, 62, r2, r3, r4, r5]) - hV (keyB [46, 62, r2, r3, r4, r5]) + FzF zq [46, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_62 :
    ∀ r2, r2 < 64 → allowed (code3 46 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 62, r2, r3, r4, r5]) - hH (keyL [46, 62, r2, r3, r4, r5]) +
      hV (keyT [46, 62, r2, r3, r4, r5]) - hV (keyB [46, 62, r2, r3, r4, r5]) + FzF zq [46, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_62 = true := by decide +kernel
  simp only [chkB46_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB46_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 46 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [46, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 63, r2, r3, r4, r5]) - hH (keyL [46, 63, r2, r3, r4, r5]) +
      hV (keyT [46, 63, r2, r3, r4, r5]) - hV (keyB [46, 63, r2, r3, r4, r5]) + FzF zq [46, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk46_63 :
    ∀ r2, r2 < 64 → allowed (code3 46 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, 63, r2, r3, r4, r5]) - hH (keyL [46, 63, r2, r3, r4, r5]) +
      hV (keyT [46, 63, r2, r3, r4, r5]) - hV (keyB [46, 63, r2, r3, r4, r5]) + FzF zq [46, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB46_63 = true := by decide +kernel
  simp only [chkB46_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 46 satisfies the certificate inequality. -/
theorem chk46 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 46 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [46, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [46, r1, r2, r3, r4, r5]) - hH (keyL [46, r1, r2, r3, r4, r5]) +
      hV (keyT [46, r1, r2, r3, r4, r5]) - hV (keyB [46, r1, r2, r3, r4, r5]) + FzF zq [46, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk46_0
  · exact chk46_1
  · exact chk46_2
  · exact chk46_3
  · exact chk46_4
  · exact chk46_5
  · exact chk46_6
  · exact chk46_7
  · exact chk46_8
  · exact chk46_9
  · exact chk46_10
  · exact chk46_11
  · exact chk46_12
  · exact chk46_13
  · exact chk46_14
  · exact chk46_15
  · exact chk46_16
  · exact chk46_17
  · exact chk46_18
  · exact chk46_19
  · exact chk46_20
  · exact chk46_21
  · exact chk46_22
  · exact chk46_23
  · exact chk46_24
  · exact chk46_25
  · exact chk46_26
  · exact chk46_27
  · exact chk46_28
  · exact chk46_29
  · exact chk46_30
  · exact chk46_31
  · exact chk46_32
  · exact chk46_33
  · exact chk46_34
  · exact chk46_35
  · exact chk46_36
  · exact chk46_37
  · exact chk46_38
  · exact chk46_39
  · exact chk46_40
  · exact chk46_41
  · exact chk46_42
  · exact chk46_43
  · exact chk46_44
  · exact chk46_45
  · exact chk46_46
  · exact chk46_47
  · exact chk46_48
  · exact chk46_49
  · exact chk46_50
  · exact chk46_51
  · exact chk46_52
  · exact chk46_53
  · exact chk46_54
  · exact chk46_55
  · exact chk46_56
  · exact chk46_57
  · exact chk46_58
  · exact chk46_59
  · exact chk46_60
  · exact chk46_61
  · exact chk46_62
  · exact chk46_63

end ThinCoupled.Proto6
