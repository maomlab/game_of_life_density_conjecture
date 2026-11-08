import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB61_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 0, r2, r3, r4, r5]) - hH (keyL [61, 0, r2, r3, r4, r5]) +
      hV (keyT [61, 0, r2, r3, r4, r5]) - hV (keyB [61, 0, r2, r3, r4, r5]) + FzF zq [61, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_0 :
    ∀ r2, r2 < 64 → allowed (code3 61 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 0, r2, r3, r4, r5]) - hH (keyL [61, 0, r2, r3, r4, r5]) +
      hV (keyT [61, 0, r2, r3, r4, r5]) - hV (keyB [61, 0, r2, r3, r4, r5]) + FzF zq [61, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_0 = true := by decide +kernel
  simp only [chkB61_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 1, r2, r3, r4, r5]) - hH (keyL [61, 1, r2, r3, r4, r5]) +
      hV (keyT [61, 1, r2, r3, r4, r5]) - hV (keyB [61, 1, r2, r3, r4, r5]) + FzF zq [61, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_1 :
    ∀ r2, r2 < 64 → allowed (code3 61 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 1, r2, r3, r4, r5]) - hH (keyL [61, 1, r2, r3, r4, r5]) +
      hV (keyT [61, 1, r2, r3, r4, r5]) - hV (keyB [61, 1, r2, r3, r4, r5]) + FzF zq [61, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_1 = true := by decide +kernel
  simp only [chkB61_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 2, r2, r3, r4, r5]) - hH (keyL [61, 2, r2, r3, r4, r5]) +
      hV (keyT [61, 2, r2, r3, r4, r5]) - hV (keyB [61, 2, r2, r3, r4, r5]) + FzF zq [61, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_2 :
    ∀ r2, r2 < 64 → allowed (code3 61 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 2, r2, r3, r4, r5]) - hH (keyL [61, 2, r2, r3, r4, r5]) +
      hV (keyT [61, 2, r2, r3, r4, r5]) - hV (keyB [61, 2, r2, r3, r4, r5]) + FzF zq [61, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_2 = true := by decide +kernel
  simp only [chkB61_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 3, r2, r3, r4, r5]) - hH (keyL [61, 3, r2, r3, r4, r5]) +
      hV (keyT [61, 3, r2, r3, r4, r5]) - hV (keyB [61, 3, r2, r3, r4, r5]) + FzF zq [61, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_3 :
    ∀ r2, r2 < 64 → allowed (code3 61 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 3, r2, r3, r4, r5]) - hH (keyL [61, 3, r2, r3, r4, r5]) +
      hV (keyT [61, 3, r2, r3, r4, r5]) - hV (keyB [61, 3, r2, r3, r4, r5]) + FzF zq [61, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_3 = true := by decide +kernel
  simp only [chkB61_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 4, r2, r3, r4, r5]) - hH (keyL [61, 4, r2, r3, r4, r5]) +
      hV (keyT [61, 4, r2, r3, r4, r5]) - hV (keyB [61, 4, r2, r3, r4, r5]) + FzF zq [61, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_4 :
    ∀ r2, r2 < 64 → allowed (code3 61 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 4, r2, r3, r4, r5]) - hH (keyL [61, 4, r2, r3, r4, r5]) +
      hV (keyT [61, 4, r2, r3, r4, r5]) - hV (keyB [61, 4, r2, r3, r4, r5]) + FzF zq [61, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_4 = true := by decide +kernel
  simp only [chkB61_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 5, r2, r3, r4, r5]) - hH (keyL [61, 5, r2, r3, r4, r5]) +
      hV (keyT [61, 5, r2, r3, r4, r5]) - hV (keyB [61, 5, r2, r3, r4, r5]) + FzF zq [61, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_5 :
    ∀ r2, r2 < 64 → allowed (code3 61 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 5, r2, r3, r4, r5]) - hH (keyL [61, 5, r2, r3, r4, r5]) +
      hV (keyT [61, 5, r2, r3, r4, r5]) - hV (keyB [61, 5, r2, r3, r4, r5]) + FzF zq [61, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_5 = true := by decide +kernel
  simp only [chkB61_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 6, r2, r3, r4, r5]) - hH (keyL [61, 6, r2, r3, r4, r5]) +
      hV (keyT [61, 6, r2, r3, r4, r5]) - hV (keyB [61, 6, r2, r3, r4, r5]) + FzF zq [61, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_6 :
    ∀ r2, r2 < 64 → allowed (code3 61 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 6, r2, r3, r4, r5]) - hH (keyL [61, 6, r2, r3, r4, r5]) +
      hV (keyT [61, 6, r2, r3, r4, r5]) - hV (keyB [61, 6, r2, r3, r4, r5]) + FzF zq [61, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_6 = true := by decide +kernel
  simp only [chkB61_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 7, r2, r3, r4, r5]) - hH (keyL [61, 7, r2, r3, r4, r5]) +
      hV (keyT [61, 7, r2, r3, r4, r5]) - hV (keyB [61, 7, r2, r3, r4, r5]) + FzF zq [61, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_7 :
    ∀ r2, r2 < 64 → allowed (code3 61 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 7, r2, r3, r4, r5]) - hH (keyL [61, 7, r2, r3, r4, r5]) +
      hV (keyT [61, 7, r2, r3, r4, r5]) - hV (keyB [61, 7, r2, r3, r4, r5]) + FzF zq [61, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_7 = true := by decide +kernel
  simp only [chkB61_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 8, r2, r3, r4, r5]) - hH (keyL [61, 8, r2, r3, r4, r5]) +
      hV (keyT [61, 8, r2, r3, r4, r5]) - hV (keyB [61, 8, r2, r3, r4, r5]) + FzF zq [61, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_8 :
    ∀ r2, r2 < 64 → allowed (code3 61 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 8, r2, r3, r4, r5]) - hH (keyL [61, 8, r2, r3, r4, r5]) +
      hV (keyT [61, 8, r2, r3, r4, r5]) - hV (keyB [61, 8, r2, r3, r4, r5]) + FzF zq [61, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_8 = true := by decide +kernel
  simp only [chkB61_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 9, r2, r3, r4, r5]) - hH (keyL [61, 9, r2, r3, r4, r5]) +
      hV (keyT [61, 9, r2, r3, r4, r5]) - hV (keyB [61, 9, r2, r3, r4, r5]) + FzF zq [61, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_9 :
    ∀ r2, r2 < 64 → allowed (code3 61 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 9, r2, r3, r4, r5]) - hH (keyL [61, 9, r2, r3, r4, r5]) +
      hV (keyT [61, 9, r2, r3, r4, r5]) - hV (keyB [61, 9, r2, r3, r4, r5]) + FzF zq [61, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_9 = true := by decide +kernel
  simp only [chkB61_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 10, r2, r3, r4, r5]) - hH (keyL [61, 10, r2, r3, r4, r5]) +
      hV (keyT [61, 10, r2, r3, r4, r5]) - hV (keyB [61, 10, r2, r3, r4, r5]) + FzF zq [61, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_10 :
    ∀ r2, r2 < 64 → allowed (code3 61 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 10, r2, r3, r4, r5]) - hH (keyL [61, 10, r2, r3, r4, r5]) +
      hV (keyT [61, 10, r2, r3, r4, r5]) - hV (keyB [61, 10, r2, r3, r4, r5]) + FzF zq [61, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_10 = true := by decide +kernel
  simp only [chkB61_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 11, r2, r3, r4, r5]) - hH (keyL [61, 11, r2, r3, r4, r5]) +
      hV (keyT [61, 11, r2, r3, r4, r5]) - hV (keyB [61, 11, r2, r3, r4, r5]) + FzF zq [61, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_11 :
    ∀ r2, r2 < 64 → allowed (code3 61 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 11, r2, r3, r4, r5]) - hH (keyL [61, 11, r2, r3, r4, r5]) +
      hV (keyT [61, 11, r2, r3, r4, r5]) - hV (keyB [61, 11, r2, r3, r4, r5]) + FzF zq [61, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_11 = true := by decide +kernel
  simp only [chkB61_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 12, r2, r3, r4, r5]) - hH (keyL [61, 12, r2, r3, r4, r5]) +
      hV (keyT [61, 12, r2, r3, r4, r5]) - hV (keyB [61, 12, r2, r3, r4, r5]) + FzF zq [61, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_12 :
    ∀ r2, r2 < 64 → allowed (code3 61 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 12, r2, r3, r4, r5]) - hH (keyL [61, 12, r2, r3, r4, r5]) +
      hV (keyT [61, 12, r2, r3, r4, r5]) - hV (keyB [61, 12, r2, r3, r4, r5]) + FzF zq [61, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_12 = true := by decide +kernel
  simp only [chkB61_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 13, r2, r3, r4, r5]) - hH (keyL [61, 13, r2, r3, r4, r5]) +
      hV (keyT [61, 13, r2, r3, r4, r5]) - hV (keyB [61, 13, r2, r3, r4, r5]) + FzF zq [61, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_13 :
    ∀ r2, r2 < 64 → allowed (code3 61 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 13, r2, r3, r4, r5]) - hH (keyL [61, 13, r2, r3, r4, r5]) +
      hV (keyT [61, 13, r2, r3, r4, r5]) - hV (keyB [61, 13, r2, r3, r4, r5]) + FzF zq [61, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_13 = true := by decide +kernel
  simp only [chkB61_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 14, r2, r3, r4, r5]) - hH (keyL [61, 14, r2, r3, r4, r5]) +
      hV (keyT [61, 14, r2, r3, r4, r5]) - hV (keyB [61, 14, r2, r3, r4, r5]) + FzF zq [61, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_14 :
    ∀ r2, r2 < 64 → allowed (code3 61 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 14, r2, r3, r4, r5]) - hH (keyL [61, 14, r2, r3, r4, r5]) +
      hV (keyT [61, 14, r2, r3, r4, r5]) - hV (keyB [61, 14, r2, r3, r4, r5]) + FzF zq [61, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_14 = true := by decide +kernel
  simp only [chkB61_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 15, r2, r3, r4, r5]) - hH (keyL [61, 15, r2, r3, r4, r5]) +
      hV (keyT [61, 15, r2, r3, r4, r5]) - hV (keyB [61, 15, r2, r3, r4, r5]) + FzF zq [61, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_15 :
    ∀ r2, r2 < 64 → allowed (code3 61 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 15, r2, r3, r4, r5]) - hH (keyL [61, 15, r2, r3, r4, r5]) +
      hV (keyT [61, 15, r2, r3, r4, r5]) - hV (keyB [61, 15, r2, r3, r4, r5]) + FzF zq [61, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_15 = true := by decide +kernel
  simp only [chkB61_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 16, r2, r3, r4, r5]) - hH (keyL [61, 16, r2, r3, r4, r5]) +
      hV (keyT [61, 16, r2, r3, r4, r5]) - hV (keyB [61, 16, r2, r3, r4, r5]) + FzF zq [61, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_16 :
    ∀ r2, r2 < 64 → allowed (code3 61 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 16, r2, r3, r4, r5]) - hH (keyL [61, 16, r2, r3, r4, r5]) +
      hV (keyT [61, 16, r2, r3, r4, r5]) - hV (keyB [61, 16, r2, r3, r4, r5]) + FzF zq [61, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_16 = true := by decide +kernel
  simp only [chkB61_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 17, r2, r3, r4, r5]) - hH (keyL [61, 17, r2, r3, r4, r5]) +
      hV (keyT [61, 17, r2, r3, r4, r5]) - hV (keyB [61, 17, r2, r3, r4, r5]) + FzF zq [61, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_17 :
    ∀ r2, r2 < 64 → allowed (code3 61 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 17, r2, r3, r4, r5]) - hH (keyL [61, 17, r2, r3, r4, r5]) +
      hV (keyT [61, 17, r2, r3, r4, r5]) - hV (keyB [61, 17, r2, r3, r4, r5]) + FzF zq [61, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_17 = true := by decide +kernel
  simp only [chkB61_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 18, r2, r3, r4, r5]) - hH (keyL [61, 18, r2, r3, r4, r5]) +
      hV (keyT [61, 18, r2, r3, r4, r5]) - hV (keyB [61, 18, r2, r3, r4, r5]) + FzF zq [61, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_18 :
    ∀ r2, r2 < 64 → allowed (code3 61 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 18, r2, r3, r4, r5]) - hH (keyL [61, 18, r2, r3, r4, r5]) +
      hV (keyT [61, 18, r2, r3, r4, r5]) - hV (keyB [61, 18, r2, r3, r4, r5]) + FzF zq [61, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_18 = true := by decide +kernel
  simp only [chkB61_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 19, r2, r3, r4, r5]) - hH (keyL [61, 19, r2, r3, r4, r5]) +
      hV (keyT [61, 19, r2, r3, r4, r5]) - hV (keyB [61, 19, r2, r3, r4, r5]) + FzF zq [61, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_19 :
    ∀ r2, r2 < 64 → allowed (code3 61 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 19, r2, r3, r4, r5]) - hH (keyL [61, 19, r2, r3, r4, r5]) +
      hV (keyT [61, 19, r2, r3, r4, r5]) - hV (keyB [61, 19, r2, r3, r4, r5]) + FzF zq [61, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_19 = true := by decide +kernel
  simp only [chkB61_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 20, r2, r3, r4, r5]) - hH (keyL [61, 20, r2, r3, r4, r5]) +
      hV (keyT [61, 20, r2, r3, r4, r5]) - hV (keyB [61, 20, r2, r3, r4, r5]) + FzF zq [61, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_20 :
    ∀ r2, r2 < 64 → allowed (code3 61 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 20, r2, r3, r4, r5]) - hH (keyL [61, 20, r2, r3, r4, r5]) +
      hV (keyT [61, 20, r2, r3, r4, r5]) - hV (keyB [61, 20, r2, r3, r4, r5]) + FzF zq [61, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_20 = true := by decide +kernel
  simp only [chkB61_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 21, r2, r3, r4, r5]) - hH (keyL [61, 21, r2, r3, r4, r5]) +
      hV (keyT [61, 21, r2, r3, r4, r5]) - hV (keyB [61, 21, r2, r3, r4, r5]) + FzF zq [61, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_21 :
    ∀ r2, r2 < 64 → allowed (code3 61 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 21, r2, r3, r4, r5]) - hH (keyL [61, 21, r2, r3, r4, r5]) +
      hV (keyT [61, 21, r2, r3, r4, r5]) - hV (keyB [61, 21, r2, r3, r4, r5]) + FzF zq [61, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_21 = true := by decide +kernel
  simp only [chkB61_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 22, r2, r3, r4, r5]) - hH (keyL [61, 22, r2, r3, r4, r5]) +
      hV (keyT [61, 22, r2, r3, r4, r5]) - hV (keyB [61, 22, r2, r3, r4, r5]) + FzF zq [61, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_22 :
    ∀ r2, r2 < 64 → allowed (code3 61 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 22, r2, r3, r4, r5]) - hH (keyL [61, 22, r2, r3, r4, r5]) +
      hV (keyT [61, 22, r2, r3, r4, r5]) - hV (keyB [61, 22, r2, r3, r4, r5]) + FzF zq [61, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_22 = true := by decide +kernel
  simp only [chkB61_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 23, r2, r3, r4, r5]) - hH (keyL [61, 23, r2, r3, r4, r5]) +
      hV (keyT [61, 23, r2, r3, r4, r5]) - hV (keyB [61, 23, r2, r3, r4, r5]) + FzF zq [61, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_23 :
    ∀ r2, r2 < 64 → allowed (code3 61 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 23, r2, r3, r4, r5]) - hH (keyL [61, 23, r2, r3, r4, r5]) +
      hV (keyT [61, 23, r2, r3, r4, r5]) - hV (keyB [61, 23, r2, r3, r4, r5]) + FzF zq [61, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_23 = true := by decide +kernel
  simp only [chkB61_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 24, r2, r3, r4, r5]) - hH (keyL [61, 24, r2, r3, r4, r5]) +
      hV (keyT [61, 24, r2, r3, r4, r5]) - hV (keyB [61, 24, r2, r3, r4, r5]) + FzF zq [61, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_24 :
    ∀ r2, r2 < 64 → allowed (code3 61 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 24, r2, r3, r4, r5]) - hH (keyL [61, 24, r2, r3, r4, r5]) +
      hV (keyT [61, 24, r2, r3, r4, r5]) - hV (keyB [61, 24, r2, r3, r4, r5]) + FzF zq [61, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_24 = true := by decide +kernel
  simp only [chkB61_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 25, r2, r3, r4, r5]) - hH (keyL [61, 25, r2, r3, r4, r5]) +
      hV (keyT [61, 25, r2, r3, r4, r5]) - hV (keyB [61, 25, r2, r3, r4, r5]) + FzF zq [61, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_25 :
    ∀ r2, r2 < 64 → allowed (code3 61 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 25, r2, r3, r4, r5]) - hH (keyL [61, 25, r2, r3, r4, r5]) +
      hV (keyT [61, 25, r2, r3, r4, r5]) - hV (keyB [61, 25, r2, r3, r4, r5]) + FzF zq [61, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_25 = true := by decide +kernel
  simp only [chkB61_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 26, r2, r3, r4, r5]) - hH (keyL [61, 26, r2, r3, r4, r5]) +
      hV (keyT [61, 26, r2, r3, r4, r5]) - hV (keyB [61, 26, r2, r3, r4, r5]) + FzF zq [61, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_26 :
    ∀ r2, r2 < 64 → allowed (code3 61 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 26, r2, r3, r4, r5]) - hH (keyL [61, 26, r2, r3, r4, r5]) +
      hV (keyT [61, 26, r2, r3, r4, r5]) - hV (keyB [61, 26, r2, r3, r4, r5]) + FzF zq [61, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_26 = true := by decide +kernel
  simp only [chkB61_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 27, r2, r3, r4, r5]) - hH (keyL [61, 27, r2, r3, r4, r5]) +
      hV (keyT [61, 27, r2, r3, r4, r5]) - hV (keyB [61, 27, r2, r3, r4, r5]) + FzF zq [61, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_27 :
    ∀ r2, r2 < 64 → allowed (code3 61 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 27, r2, r3, r4, r5]) - hH (keyL [61, 27, r2, r3, r4, r5]) +
      hV (keyT [61, 27, r2, r3, r4, r5]) - hV (keyB [61, 27, r2, r3, r4, r5]) + FzF zq [61, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_27 = true := by decide +kernel
  simp only [chkB61_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 28, r2, r3, r4, r5]) - hH (keyL [61, 28, r2, r3, r4, r5]) +
      hV (keyT [61, 28, r2, r3, r4, r5]) - hV (keyB [61, 28, r2, r3, r4, r5]) + FzF zq [61, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_28 :
    ∀ r2, r2 < 64 → allowed (code3 61 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 28, r2, r3, r4, r5]) - hH (keyL [61, 28, r2, r3, r4, r5]) +
      hV (keyT [61, 28, r2, r3, r4, r5]) - hV (keyB [61, 28, r2, r3, r4, r5]) + FzF zq [61, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_28 = true := by decide +kernel
  simp only [chkB61_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 29, r2, r3, r4, r5]) - hH (keyL [61, 29, r2, r3, r4, r5]) +
      hV (keyT [61, 29, r2, r3, r4, r5]) - hV (keyB [61, 29, r2, r3, r4, r5]) + FzF zq [61, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_29 :
    ∀ r2, r2 < 64 → allowed (code3 61 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 29, r2, r3, r4, r5]) - hH (keyL [61, 29, r2, r3, r4, r5]) +
      hV (keyT [61, 29, r2, r3, r4, r5]) - hV (keyB [61, 29, r2, r3, r4, r5]) + FzF zq [61, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_29 = true := by decide +kernel
  simp only [chkB61_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 30, r2, r3, r4, r5]) - hH (keyL [61, 30, r2, r3, r4, r5]) +
      hV (keyT [61, 30, r2, r3, r4, r5]) - hV (keyB [61, 30, r2, r3, r4, r5]) + FzF zq [61, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_30 :
    ∀ r2, r2 < 64 → allowed (code3 61 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 30, r2, r3, r4, r5]) - hH (keyL [61, 30, r2, r3, r4, r5]) +
      hV (keyT [61, 30, r2, r3, r4, r5]) - hV (keyB [61, 30, r2, r3, r4, r5]) + FzF zq [61, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_30 = true := by decide +kernel
  simp only [chkB61_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 31, r2, r3, r4, r5]) - hH (keyL [61, 31, r2, r3, r4, r5]) +
      hV (keyT [61, 31, r2, r3, r4, r5]) - hV (keyB [61, 31, r2, r3, r4, r5]) + FzF zq [61, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_31 :
    ∀ r2, r2 < 64 → allowed (code3 61 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 31, r2, r3, r4, r5]) - hH (keyL [61, 31, r2, r3, r4, r5]) +
      hV (keyT [61, 31, r2, r3, r4, r5]) - hV (keyB [61, 31, r2, r3, r4, r5]) + FzF zq [61, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_31 = true := by decide +kernel
  simp only [chkB61_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 32, r2, r3, r4, r5]) - hH (keyL [61, 32, r2, r3, r4, r5]) +
      hV (keyT [61, 32, r2, r3, r4, r5]) - hV (keyB [61, 32, r2, r3, r4, r5]) + FzF zq [61, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_32 :
    ∀ r2, r2 < 64 → allowed (code3 61 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 32, r2, r3, r4, r5]) - hH (keyL [61, 32, r2, r3, r4, r5]) +
      hV (keyT [61, 32, r2, r3, r4, r5]) - hV (keyB [61, 32, r2, r3, r4, r5]) + FzF zq [61, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_32 = true := by decide +kernel
  simp only [chkB61_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 33, r2, r3, r4, r5]) - hH (keyL [61, 33, r2, r3, r4, r5]) +
      hV (keyT [61, 33, r2, r3, r4, r5]) - hV (keyB [61, 33, r2, r3, r4, r5]) + FzF zq [61, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_33 :
    ∀ r2, r2 < 64 → allowed (code3 61 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 33, r2, r3, r4, r5]) - hH (keyL [61, 33, r2, r3, r4, r5]) +
      hV (keyT [61, 33, r2, r3, r4, r5]) - hV (keyB [61, 33, r2, r3, r4, r5]) + FzF zq [61, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_33 = true := by decide +kernel
  simp only [chkB61_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 34, r2, r3, r4, r5]) - hH (keyL [61, 34, r2, r3, r4, r5]) +
      hV (keyT [61, 34, r2, r3, r4, r5]) - hV (keyB [61, 34, r2, r3, r4, r5]) + FzF zq [61, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_34 :
    ∀ r2, r2 < 64 → allowed (code3 61 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 34, r2, r3, r4, r5]) - hH (keyL [61, 34, r2, r3, r4, r5]) +
      hV (keyT [61, 34, r2, r3, r4, r5]) - hV (keyB [61, 34, r2, r3, r4, r5]) + FzF zq [61, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_34 = true := by decide +kernel
  simp only [chkB61_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 35, r2, r3, r4, r5]) - hH (keyL [61, 35, r2, r3, r4, r5]) +
      hV (keyT [61, 35, r2, r3, r4, r5]) - hV (keyB [61, 35, r2, r3, r4, r5]) + FzF zq [61, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_35 :
    ∀ r2, r2 < 64 → allowed (code3 61 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 35, r2, r3, r4, r5]) - hH (keyL [61, 35, r2, r3, r4, r5]) +
      hV (keyT [61, 35, r2, r3, r4, r5]) - hV (keyB [61, 35, r2, r3, r4, r5]) + FzF zq [61, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_35 = true := by decide +kernel
  simp only [chkB61_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 36, r2, r3, r4, r5]) - hH (keyL [61, 36, r2, r3, r4, r5]) +
      hV (keyT [61, 36, r2, r3, r4, r5]) - hV (keyB [61, 36, r2, r3, r4, r5]) + FzF zq [61, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_36 :
    ∀ r2, r2 < 64 → allowed (code3 61 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 36, r2, r3, r4, r5]) - hH (keyL [61, 36, r2, r3, r4, r5]) +
      hV (keyT [61, 36, r2, r3, r4, r5]) - hV (keyB [61, 36, r2, r3, r4, r5]) + FzF zq [61, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_36 = true := by decide +kernel
  simp only [chkB61_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 37, r2, r3, r4, r5]) - hH (keyL [61, 37, r2, r3, r4, r5]) +
      hV (keyT [61, 37, r2, r3, r4, r5]) - hV (keyB [61, 37, r2, r3, r4, r5]) + FzF zq [61, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_37 :
    ∀ r2, r2 < 64 → allowed (code3 61 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 37, r2, r3, r4, r5]) - hH (keyL [61, 37, r2, r3, r4, r5]) +
      hV (keyT [61, 37, r2, r3, r4, r5]) - hV (keyB [61, 37, r2, r3, r4, r5]) + FzF zq [61, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_37 = true := by decide +kernel
  simp only [chkB61_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 38, r2, r3, r4, r5]) - hH (keyL [61, 38, r2, r3, r4, r5]) +
      hV (keyT [61, 38, r2, r3, r4, r5]) - hV (keyB [61, 38, r2, r3, r4, r5]) + FzF zq [61, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_38 :
    ∀ r2, r2 < 64 → allowed (code3 61 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 38, r2, r3, r4, r5]) - hH (keyL [61, 38, r2, r3, r4, r5]) +
      hV (keyT [61, 38, r2, r3, r4, r5]) - hV (keyB [61, 38, r2, r3, r4, r5]) + FzF zq [61, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_38 = true := by decide +kernel
  simp only [chkB61_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 39, r2, r3, r4, r5]) - hH (keyL [61, 39, r2, r3, r4, r5]) +
      hV (keyT [61, 39, r2, r3, r4, r5]) - hV (keyB [61, 39, r2, r3, r4, r5]) + FzF zq [61, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_39 :
    ∀ r2, r2 < 64 → allowed (code3 61 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 39, r2, r3, r4, r5]) - hH (keyL [61, 39, r2, r3, r4, r5]) +
      hV (keyT [61, 39, r2, r3, r4, r5]) - hV (keyB [61, 39, r2, r3, r4, r5]) + FzF zq [61, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_39 = true := by decide +kernel
  simp only [chkB61_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 40, r2, r3, r4, r5]) - hH (keyL [61, 40, r2, r3, r4, r5]) +
      hV (keyT [61, 40, r2, r3, r4, r5]) - hV (keyB [61, 40, r2, r3, r4, r5]) + FzF zq [61, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_40 :
    ∀ r2, r2 < 64 → allowed (code3 61 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 40, r2, r3, r4, r5]) - hH (keyL [61, 40, r2, r3, r4, r5]) +
      hV (keyT [61, 40, r2, r3, r4, r5]) - hV (keyB [61, 40, r2, r3, r4, r5]) + FzF zq [61, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_40 = true := by decide +kernel
  simp only [chkB61_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 41, r2, r3, r4, r5]) - hH (keyL [61, 41, r2, r3, r4, r5]) +
      hV (keyT [61, 41, r2, r3, r4, r5]) - hV (keyB [61, 41, r2, r3, r4, r5]) + FzF zq [61, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_41 :
    ∀ r2, r2 < 64 → allowed (code3 61 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 41, r2, r3, r4, r5]) - hH (keyL [61, 41, r2, r3, r4, r5]) +
      hV (keyT [61, 41, r2, r3, r4, r5]) - hV (keyB [61, 41, r2, r3, r4, r5]) + FzF zq [61, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_41 = true := by decide +kernel
  simp only [chkB61_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 42, r2, r3, r4, r5]) - hH (keyL [61, 42, r2, r3, r4, r5]) +
      hV (keyT [61, 42, r2, r3, r4, r5]) - hV (keyB [61, 42, r2, r3, r4, r5]) + FzF zq [61, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_42 :
    ∀ r2, r2 < 64 → allowed (code3 61 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 42, r2, r3, r4, r5]) - hH (keyL [61, 42, r2, r3, r4, r5]) +
      hV (keyT [61, 42, r2, r3, r4, r5]) - hV (keyB [61, 42, r2, r3, r4, r5]) + FzF zq [61, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_42 = true := by decide +kernel
  simp only [chkB61_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 43, r2, r3, r4, r5]) - hH (keyL [61, 43, r2, r3, r4, r5]) +
      hV (keyT [61, 43, r2, r3, r4, r5]) - hV (keyB [61, 43, r2, r3, r4, r5]) + FzF zq [61, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_43 :
    ∀ r2, r2 < 64 → allowed (code3 61 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 43, r2, r3, r4, r5]) - hH (keyL [61, 43, r2, r3, r4, r5]) +
      hV (keyT [61, 43, r2, r3, r4, r5]) - hV (keyB [61, 43, r2, r3, r4, r5]) + FzF zq [61, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_43 = true := by decide +kernel
  simp only [chkB61_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 44, r2, r3, r4, r5]) - hH (keyL [61, 44, r2, r3, r4, r5]) +
      hV (keyT [61, 44, r2, r3, r4, r5]) - hV (keyB [61, 44, r2, r3, r4, r5]) + FzF zq [61, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_44 :
    ∀ r2, r2 < 64 → allowed (code3 61 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 44, r2, r3, r4, r5]) - hH (keyL [61, 44, r2, r3, r4, r5]) +
      hV (keyT [61, 44, r2, r3, r4, r5]) - hV (keyB [61, 44, r2, r3, r4, r5]) + FzF zq [61, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_44 = true := by decide +kernel
  simp only [chkB61_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 45, r2, r3, r4, r5]) - hH (keyL [61, 45, r2, r3, r4, r5]) +
      hV (keyT [61, 45, r2, r3, r4, r5]) - hV (keyB [61, 45, r2, r3, r4, r5]) + FzF zq [61, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_45 :
    ∀ r2, r2 < 64 → allowed (code3 61 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 45, r2, r3, r4, r5]) - hH (keyL [61, 45, r2, r3, r4, r5]) +
      hV (keyT [61, 45, r2, r3, r4, r5]) - hV (keyB [61, 45, r2, r3, r4, r5]) + FzF zq [61, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_45 = true := by decide +kernel
  simp only [chkB61_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 46, r2, r3, r4, r5]) - hH (keyL [61, 46, r2, r3, r4, r5]) +
      hV (keyT [61, 46, r2, r3, r4, r5]) - hV (keyB [61, 46, r2, r3, r4, r5]) + FzF zq [61, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_46 :
    ∀ r2, r2 < 64 → allowed (code3 61 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 46, r2, r3, r4, r5]) - hH (keyL [61, 46, r2, r3, r4, r5]) +
      hV (keyT [61, 46, r2, r3, r4, r5]) - hV (keyB [61, 46, r2, r3, r4, r5]) + FzF zq [61, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_46 = true := by decide +kernel
  simp only [chkB61_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 47, r2, r3, r4, r5]) - hH (keyL [61, 47, r2, r3, r4, r5]) +
      hV (keyT [61, 47, r2, r3, r4, r5]) - hV (keyB [61, 47, r2, r3, r4, r5]) + FzF zq [61, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_47 :
    ∀ r2, r2 < 64 → allowed (code3 61 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 47, r2, r3, r4, r5]) - hH (keyL [61, 47, r2, r3, r4, r5]) +
      hV (keyT [61, 47, r2, r3, r4, r5]) - hV (keyB [61, 47, r2, r3, r4, r5]) + FzF zq [61, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_47 = true := by decide +kernel
  simp only [chkB61_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 48, r2, r3, r4, r5]) - hH (keyL [61, 48, r2, r3, r4, r5]) +
      hV (keyT [61, 48, r2, r3, r4, r5]) - hV (keyB [61, 48, r2, r3, r4, r5]) + FzF zq [61, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_48 :
    ∀ r2, r2 < 64 → allowed (code3 61 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 48, r2, r3, r4, r5]) - hH (keyL [61, 48, r2, r3, r4, r5]) +
      hV (keyT [61, 48, r2, r3, r4, r5]) - hV (keyB [61, 48, r2, r3, r4, r5]) + FzF zq [61, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_48 = true := by decide +kernel
  simp only [chkB61_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 49, r2, r3, r4, r5]) - hH (keyL [61, 49, r2, r3, r4, r5]) +
      hV (keyT [61, 49, r2, r3, r4, r5]) - hV (keyB [61, 49, r2, r3, r4, r5]) + FzF zq [61, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_49 :
    ∀ r2, r2 < 64 → allowed (code3 61 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 49, r2, r3, r4, r5]) - hH (keyL [61, 49, r2, r3, r4, r5]) +
      hV (keyT [61, 49, r2, r3, r4, r5]) - hV (keyB [61, 49, r2, r3, r4, r5]) + FzF zq [61, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_49 = true := by decide +kernel
  simp only [chkB61_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 50, r2, r3, r4, r5]) - hH (keyL [61, 50, r2, r3, r4, r5]) +
      hV (keyT [61, 50, r2, r3, r4, r5]) - hV (keyB [61, 50, r2, r3, r4, r5]) + FzF zq [61, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_50 :
    ∀ r2, r2 < 64 → allowed (code3 61 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 50, r2, r3, r4, r5]) - hH (keyL [61, 50, r2, r3, r4, r5]) +
      hV (keyT [61, 50, r2, r3, r4, r5]) - hV (keyB [61, 50, r2, r3, r4, r5]) + FzF zq [61, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_50 = true := by decide +kernel
  simp only [chkB61_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 51, r2, r3, r4, r5]) - hH (keyL [61, 51, r2, r3, r4, r5]) +
      hV (keyT [61, 51, r2, r3, r4, r5]) - hV (keyB [61, 51, r2, r3, r4, r5]) + FzF zq [61, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_51 :
    ∀ r2, r2 < 64 → allowed (code3 61 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 51, r2, r3, r4, r5]) - hH (keyL [61, 51, r2, r3, r4, r5]) +
      hV (keyT [61, 51, r2, r3, r4, r5]) - hV (keyB [61, 51, r2, r3, r4, r5]) + FzF zq [61, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_51 = true := by decide +kernel
  simp only [chkB61_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 52, r2, r3, r4, r5]) - hH (keyL [61, 52, r2, r3, r4, r5]) +
      hV (keyT [61, 52, r2, r3, r4, r5]) - hV (keyB [61, 52, r2, r3, r4, r5]) + FzF zq [61, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_52 :
    ∀ r2, r2 < 64 → allowed (code3 61 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 52, r2, r3, r4, r5]) - hH (keyL [61, 52, r2, r3, r4, r5]) +
      hV (keyT [61, 52, r2, r3, r4, r5]) - hV (keyB [61, 52, r2, r3, r4, r5]) + FzF zq [61, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_52 = true := by decide +kernel
  simp only [chkB61_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 53, r2, r3, r4, r5]) - hH (keyL [61, 53, r2, r3, r4, r5]) +
      hV (keyT [61, 53, r2, r3, r4, r5]) - hV (keyB [61, 53, r2, r3, r4, r5]) + FzF zq [61, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_53 :
    ∀ r2, r2 < 64 → allowed (code3 61 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 53, r2, r3, r4, r5]) - hH (keyL [61, 53, r2, r3, r4, r5]) +
      hV (keyT [61, 53, r2, r3, r4, r5]) - hV (keyB [61, 53, r2, r3, r4, r5]) + FzF zq [61, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_53 = true := by decide +kernel
  simp only [chkB61_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 54, r2, r3, r4, r5]) - hH (keyL [61, 54, r2, r3, r4, r5]) +
      hV (keyT [61, 54, r2, r3, r4, r5]) - hV (keyB [61, 54, r2, r3, r4, r5]) + FzF zq [61, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_54 :
    ∀ r2, r2 < 64 → allowed (code3 61 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 54, r2, r3, r4, r5]) - hH (keyL [61, 54, r2, r3, r4, r5]) +
      hV (keyT [61, 54, r2, r3, r4, r5]) - hV (keyB [61, 54, r2, r3, r4, r5]) + FzF zq [61, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_54 = true := by decide +kernel
  simp only [chkB61_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 55, r2, r3, r4, r5]) - hH (keyL [61, 55, r2, r3, r4, r5]) +
      hV (keyT [61, 55, r2, r3, r4, r5]) - hV (keyB [61, 55, r2, r3, r4, r5]) + FzF zq [61, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_55 :
    ∀ r2, r2 < 64 → allowed (code3 61 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 55, r2, r3, r4, r5]) - hH (keyL [61, 55, r2, r3, r4, r5]) +
      hV (keyT [61, 55, r2, r3, r4, r5]) - hV (keyB [61, 55, r2, r3, r4, r5]) + FzF zq [61, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_55 = true := by decide +kernel
  simp only [chkB61_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 56, r2, r3, r4, r5]) - hH (keyL [61, 56, r2, r3, r4, r5]) +
      hV (keyT [61, 56, r2, r3, r4, r5]) - hV (keyB [61, 56, r2, r3, r4, r5]) + FzF zq [61, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_56 :
    ∀ r2, r2 < 64 → allowed (code3 61 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 56, r2, r3, r4, r5]) - hH (keyL [61, 56, r2, r3, r4, r5]) +
      hV (keyT [61, 56, r2, r3, r4, r5]) - hV (keyB [61, 56, r2, r3, r4, r5]) + FzF zq [61, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_56 = true := by decide +kernel
  simp only [chkB61_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 57, r2, r3, r4, r5]) - hH (keyL [61, 57, r2, r3, r4, r5]) +
      hV (keyT [61, 57, r2, r3, r4, r5]) - hV (keyB [61, 57, r2, r3, r4, r5]) + FzF zq [61, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_57 :
    ∀ r2, r2 < 64 → allowed (code3 61 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 57, r2, r3, r4, r5]) - hH (keyL [61, 57, r2, r3, r4, r5]) +
      hV (keyT [61, 57, r2, r3, r4, r5]) - hV (keyB [61, 57, r2, r3, r4, r5]) + FzF zq [61, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_57 = true := by decide +kernel
  simp only [chkB61_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 58, r2, r3, r4, r5]) - hH (keyL [61, 58, r2, r3, r4, r5]) +
      hV (keyT [61, 58, r2, r3, r4, r5]) - hV (keyB [61, 58, r2, r3, r4, r5]) + FzF zq [61, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_58 :
    ∀ r2, r2 < 64 → allowed (code3 61 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 58, r2, r3, r4, r5]) - hH (keyL [61, 58, r2, r3, r4, r5]) +
      hV (keyT [61, 58, r2, r3, r4, r5]) - hV (keyB [61, 58, r2, r3, r4, r5]) + FzF zq [61, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_58 = true := by decide +kernel
  simp only [chkB61_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 59, r2, r3, r4, r5]) - hH (keyL [61, 59, r2, r3, r4, r5]) +
      hV (keyT [61, 59, r2, r3, r4, r5]) - hV (keyB [61, 59, r2, r3, r4, r5]) + FzF zq [61, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_59 :
    ∀ r2, r2 < 64 → allowed (code3 61 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 59, r2, r3, r4, r5]) - hH (keyL [61, 59, r2, r3, r4, r5]) +
      hV (keyT [61, 59, r2, r3, r4, r5]) - hV (keyB [61, 59, r2, r3, r4, r5]) + FzF zq [61, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_59 = true := by decide +kernel
  simp only [chkB61_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 60, r2, r3, r4, r5]) - hH (keyL [61, 60, r2, r3, r4, r5]) +
      hV (keyT [61, 60, r2, r3, r4, r5]) - hV (keyB [61, 60, r2, r3, r4, r5]) + FzF zq [61, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_60 :
    ∀ r2, r2 < 64 → allowed (code3 61 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 60, r2, r3, r4, r5]) - hH (keyL [61, 60, r2, r3, r4, r5]) +
      hV (keyT [61, 60, r2, r3, r4, r5]) - hV (keyB [61, 60, r2, r3, r4, r5]) + FzF zq [61, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_60 = true := by decide +kernel
  simp only [chkB61_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 61, r2, r3, r4, r5]) - hH (keyL [61, 61, r2, r3, r4, r5]) +
      hV (keyT [61, 61, r2, r3, r4, r5]) - hV (keyB [61, 61, r2, r3, r4, r5]) + FzF zq [61, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_61 :
    ∀ r2, r2 < 64 → allowed (code3 61 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 61, r2, r3, r4, r5]) - hH (keyL [61, 61, r2, r3, r4, r5]) +
      hV (keyT [61, 61, r2, r3, r4, r5]) - hV (keyB [61, 61, r2, r3, r4, r5]) + FzF zq [61, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_61 = true := by decide +kernel
  simp only [chkB61_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 62, r2, r3, r4, r5]) - hH (keyL [61, 62, r2, r3, r4, r5]) +
      hV (keyT [61, 62, r2, r3, r4, r5]) - hV (keyB [61, 62, r2, r3, r4, r5]) + FzF zq [61, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_62 :
    ∀ r2, r2 < 64 → allowed (code3 61 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 62, r2, r3, r4, r5]) - hH (keyL [61, 62, r2, r3, r4, r5]) +
      hV (keyT [61, 62, r2, r3, r4, r5]) - hV (keyB [61, 62, r2, r3, r4, r5]) + FzF zq [61, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_62 = true := by decide +kernel
  simp only [chkB61_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB61_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 61 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [61, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 63, r2, r3, r4, r5]) - hH (keyL [61, 63, r2, r3, r4, r5]) +
      hV (keyT [61, 63, r2, r3, r4, r5]) - hV (keyB [61, 63, r2, r3, r4, r5]) + FzF zq [61, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk61_63 :
    ∀ r2, r2 < 64 → allowed (code3 61 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, 63, r2, r3, r4, r5]) - hH (keyL [61, 63, r2, r3, r4, r5]) +
      hV (keyT [61, 63, r2, r3, r4, r5]) - hV (keyB [61, 63, r2, r3, r4, r5]) + FzF zq [61, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB61_63 = true := by decide +kernel
  simp only [chkB61_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 61 satisfies the certificate inequality. -/
theorem chk61 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 61 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [61, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [61, r1, r2, r3, r4, r5]) - hH (keyL [61, r1, r2, r3, r4, r5]) +
      hV (keyT [61, r1, r2, r3, r4, r5]) - hV (keyB [61, r1, r2, r3, r4, r5]) + FzF zq [61, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk61_0
  · exact chk61_1
  · exact chk61_2
  · exact chk61_3
  · exact chk61_4
  · exact chk61_5
  · exact chk61_6
  · exact chk61_7
  · exact chk61_8
  · exact chk61_9
  · exact chk61_10
  · exact chk61_11
  · exact chk61_12
  · exact chk61_13
  · exact chk61_14
  · exact chk61_15
  · exact chk61_16
  · exact chk61_17
  · exact chk61_18
  · exact chk61_19
  · exact chk61_20
  · exact chk61_21
  · exact chk61_22
  · exact chk61_23
  · exact chk61_24
  · exact chk61_25
  · exact chk61_26
  · exact chk61_27
  · exact chk61_28
  · exact chk61_29
  · exact chk61_30
  · exact chk61_31
  · exact chk61_32
  · exact chk61_33
  · exact chk61_34
  · exact chk61_35
  · exact chk61_36
  · exact chk61_37
  · exact chk61_38
  · exact chk61_39
  · exact chk61_40
  · exact chk61_41
  · exact chk61_42
  · exact chk61_43
  · exact chk61_44
  · exact chk61_45
  · exact chk61_46
  · exact chk61_47
  · exact chk61_48
  · exact chk61_49
  · exact chk61_50
  · exact chk61_51
  · exact chk61_52
  · exact chk61_53
  · exact chk61_54
  · exact chk61_55
  · exact chk61_56
  · exact chk61_57
  · exact chk61_58
  · exact chk61_59
  · exact chk61_60
  · exact chk61_61
  · exact chk61_62
  · exact chk61_63

end ThinCoupled.Proto6
