import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB20_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 0, r2, r3, r4, r5]) - hH (keyL [20, 0, r2, r3, r4, r5]) +
      hV (keyT [20, 0, r2, r3, r4, r5]) - hV (keyB [20, 0, r2, r3, r4, r5]) + FzF zq [20, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_0 :
    ∀ r2, r2 < 64 → allowed (code3 20 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 0, r2, r3, r4, r5]) - hH (keyL [20, 0, r2, r3, r4, r5]) +
      hV (keyT [20, 0, r2, r3, r4, r5]) - hV (keyB [20, 0, r2, r3, r4, r5]) + FzF zq [20, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_0 = true := by decide +kernel
  simp only [chkB20_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 1, r2, r3, r4, r5]) - hH (keyL [20, 1, r2, r3, r4, r5]) +
      hV (keyT [20, 1, r2, r3, r4, r5]) - hV (keyB [20, 1, r2, r3, r4, r5]) + FzF zq [20, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_1 :
    ∀ r2, r2 < 64 → allowed (code3 20 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 1, r2, r3, r4, r5]) - hH (keyL [20, 1, r2, r3, r4, r5]) +
      hV (keyT [20, 1, r2, r3, r4, r5]) - hV (keyB [20, 1, r2, r3, r4, r5]) + FzF zq [20, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_1 = true := by decide +kernel
  simp only [chkB20_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 2, r2, r3, r4, r5]) - hH (keyL [20, 2, r2, r3, r4, r5]) +
      hV (keyT [20, 2, r2, r3, r4, r5]) - hV (keyB [20, 2, r2, r3, r4, r5]) + FzF zq [20, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_2 :
    ∀ r2, r2 < 64 → allowed (code3 20 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 2, r2, r3, r4, r5]) - hH (keyL [20, 2, r2, r3, r4, r5]) +
      hV (keyT [20, 2, r2, r3, r4, r5]) - hV (keyB [20, 2, r2, r3, r4, r5]) + FzF zq [20, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_2 = true := by decide +kernel
  simp only [chkB20_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 3, r2, r3, r4, r5]) - hH (keyL [20, 3, r2, r3, r4, r5]) +
      hV (keyT [20, 3, r2, r3, r4, r5]) - hV (keyB [20, 3, r2, r3, r4, r5]) + FzF zq [20, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_3 :
    ∀ r2, r2 < 64 → allowed (code3 20 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 3, r2, r3, r4, r5]) - hH (keyL [20, 3, r2, r3, r4, r5]) +
      hV (keyT [20, 3, r2, r3, r4, r5]) - hV (keyB [20, 3, r2, r3, r4, r5]) + FzF zq [20, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_3 = true := by decide +kernel
  simp only [chkB20_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 4, r2, r3, r4, r5]) - hH (keyL [20, 4, r2, r3, r4, r5]) +
      hV (keyT [20, 4, r2, r3, r4, r5]) - hV (keyB [20, 4, r2, r3, r4, r5]) + FzF zq [20, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_4 :
    ∀ r2, r2 < 64 → allowed (code3 20 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 4, r2, r3, r4, r5]) - hH (keyL [20, 4, r2, r3, r4, r5]) +
      hV (keyT [20, 4, r2, r3, r4, r5]) - hV (keyB [20, 4, r2, r3, r4, r5]) + FzF zq [20, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_4 = true := by decide +kernel
  simp only [chkB20_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 5, r2, r3, r4, r5]) - hH (keyL [20, 5, r2, r3, r4, r5]) +
      hV (keyT [20, 5, r2, r3, r4, r5]) - hV (keyB [20, 5, r2, r3, r4, r5]) + FzF zq [20, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_5 :
    ∀ r2, r2 < 64 → allowed (code3 20 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 5, r2, r3, r4, r5]) - hH (keyL [20, 5, r2, r3, r4, r5]) +
      hV (keyT [20, 5, r2, r3, r4, r5]) - hV (keyB [20, 5, r2, r3, r4, r5]) + FzF zq [20, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_5 = true := by decide +kernel
  simp only [chkB20_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 6, r2, r3, r4, r5]) - hH (keyL [20, 6, r2, r3, r4, r5]) +
      hV (keyT [20, 6, r2, r3, r4, r5]) - hV (keyB [20, 6, r2, r3, r4, r5]) + FzF zq [20, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_6 :
    ∀ r2, r2 < 64 → allowed (code3 20 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 6, r2, r3, r4, r5]) - hH (keyL [20, 6, r2, r3, r4, r5]) +
      hV (keyT [20, 6, r2, r3, r4, r5]) - hV (keyB [20, 6, r2, r3, r4, r5]) + FzF zq [20, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_6 = true := by decide +kernel
  simp only [chkB20_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 7, r2, r3, r4, r5]) - hH (keyL [20, 7, r2, r3, r4, r5]) +
      hV (keyT [20, 7, r2, r3, r4, r5]) - hV (keyB [20, 7, r2, r3, r4, r5]) + FzF zq [20, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_7 :
    ∀ r2, r2 < 64 → allowed (code3 20 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 7, r2, r3, r4, r5]) - hH (keyL [20, 7, r2, r3, r4, r5]) +
      hV (keyT [20, 7, r2, r3, r4, r5]) - hV (keyB [20, 7, r2, r3, r4, r5]) + FzF zq [20, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_7 = true := by decide +kernel
  simp only [chkB20_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 8, r2, r3, r4, r5]) - hH (keyL [20, 8, r2, r3, r4, r5]) +
      hV (keyT [20, 8, r2, r3, r4, r5]) - hV (keyB [20, 8, r2, r3, r4, r5]) + FzF zq [20, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_8 :
    ∀ r2, r2 < 64 → allowed (code3 20 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 8, r2, r3, r4, r5]) - hH (keyL [20, 8, r2, r3, r4, r5]) +
      hV (keyT [20, 8, r2, r3, r4, r5]) - hV (keyB [20, 8, r2, r3, r4, r5]) + FzF zq [20, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_8 = true := by decide +kernel
  simp only [chkB20_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 9, r2, r3, r4, r5]) - hH (keyL [20, 9, r2, r3, r4, r5]) +
      hV (keyT [20, 9, r2, r3, r4, r5]) - hV (keyB [20, 9, r2, r3, r4, r5]) + FzF zq [20, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_9 :
    ∀ r2, r2 < 64 → allowed (code3 20 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 9, r2, r3, r4, r5]) - hH (keyL [20, 9, r2, r3, r4, r5]) +
      hV (keyT [20, 9, r2, r3, r4, r5]) - hV (keyB [20, 9, r2, r3, r4, r5]) + FzF zq [20, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_9 = true := by decide +kernel
  simp only [chkB20_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 10, r2, r3, r4, r5]) - hH (keyL [20, 10, r2, r3, r4, r5]) +
      hV (keyT [20, 10, r2, r3, r4, r5]) - hV (keyB [20, 10, r2, r3, r4, r5]) + FzF zq [20, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_10 :
    ∀ r2, r2 < 64 → allowed (code3 20 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 10, r2, r3, r4, r5]) - hH (keyL [20, 10, r2, r3, r4, r5]) +
      hV (keyT [20, 10, r2, r3, r4, r5]) - hV (keyB [20, 10, r2, r3, r4, r5]) + FzF zq [20, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_10 = true := by decide +kernel
  simp only [chkB20_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 11, r2, r3, r4, r5]) - hH (keyL [20, 11, r2, r3, r4, r5]) +
      hV (keyT [20, 11, r2, r3, r4, r5]) - hV (keyB [20, 11, r2, r3, r4, r5]) + FzF zq [20, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_11 :
    ∀ r2, r2 < 64 → allowed (code3 20 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 11, r2, r3, r4, r5]) - hH (keyL [20, 11, r2, r3, r4, r5]) +
      hV (keyT [20, 11, r2, r3, r4, r5]) - hV (keyB [20, 11, r2, r3, r4, r5]) + FzF zq [20, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_11 = true := by decide +kernel
  simp only [chkB20_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 12, r2, r3, r4, r5]) - hH (keyL [20, 12, r2, r3, r4, r5]) +
      hV (keyT [20, 12, r2, r3, r4, r5]) - hV (keyB [20, 12, r2, r3, r4, r5]) + FzF zq [20, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_12 :
    ∀ r2, r2 < 64 → allowed (code3 20 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 12, r2, r3, r4, r5]) - hH (keyL [20, 12, r2, r3, r4, r5]) +
      hV (keyT [20, 12, r2, r3, r4, r5]) - hV (keyB [20, 12, r2, r3, r4, r5]) + FzF zq [20, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_12 = true := by decide +kernel
  simp only [chkB20_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 13, r2, r3, r4, r5]) - hH (keyL [20, 13, r2, r3, r4, r5]) +
      hV (keyT [20, 13, r2, r3, r4, r5]) - hV (keyB [20, 13, r2, r3, r4, r5]) + FzF zq [20, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_13 :
    ∀ r2, r2 < 64 → allowed (code3 20 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 13, r2, r3, r4, r5]) - hH (keyL [20, 13, r2, r3, r4, r5]) +
      hV (keyT [20, 13, r2, r3, r4, r5]) - hV (keyB [20, 13, r2, r3, r4, r5]) + FzF zq [20, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_13 = true := by decide +kernel
  simp only [chkB20_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 14, r2, r3, r4, r5]) - hH (keyL [20, 14, r2, r3, r4, r5]) +
      hV (keyT [20, 14, r2, r3, r4, r5]) - hV (keyB [20, 14, r2, r3, r4, r5]) + FzF zq [20, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_14 :
    ∀ r2, r2 < 64 → allowed (code3 20 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 14, r2, r3, r4, r5]) - hH (keyL [20, 14, r2, r3, r4, r5]) +
      hV (keyT [20, 14, r2, r3, r4, r5]) - hV (keyB [20, 14, r2, r3, r4, r5]) + FzF zq [20, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_14 = true := by decide +kernel
  simp only [chkB20_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 15, r2, r3, r4, r5]) - hH (keyL [20, 15, r2, r3, r4, r5]) +
      hV (keyT [20, 15, r2, r3, r4, r5]) - hV (keyB [20, 15, r2, r3, r4, r5]) + FzF zq [20, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_15 :
    ∀ r2, r2 < 64 → allowed (code3 20 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 15, r2, r3, r4, r5]) - hH (keyL [20, 15, r2, r3, r4, r5]) +
      hV (keyT [20, 15, r2, r3, r4, r5]) - hV (keyB [20, 15, r2, r3, r4, r5]) + FzF zq [20, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_15 = true := by decide +kernel
  simp only [chkB20_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 16, r2, r3, r4, r5]) - hH (keyL [20, 16, r2, r3, r4, r5]) +
      hV (keyT [20, 16, r2, r3, r4, r5]) - hV (keyB [20, 16, r2, r3, r4, r5]) + FzF zq [20, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_16 :
    ∀ r2, r2 < 64 → allowed (code3 20 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 16, r2, r3, r4, r5]) - hH (keyL [20, 16, r2, r3, r4, r5]) +
      hV (keyT [20, 16, r2, r3, r4, r5]) - hV (keyB [20, 16, r2, r3, r4, r5]) + FzF zq [20, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_16 = true := by decide +kernel
  simp only [chkB20_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 17, r2, r3, r4, r5]) - hH (keyL [20, 17, r2, r3, r4, r5]) +
      hV (keyT [20, 17, r2, r3, r4, r5]) - hV (keyB [20, 17, r2, r3, r4, r5]) + FzF zq [20, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_17 :
    ∀ r2, r2 < 64 → allowed (code3 20 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 17, r2, r3, r4, r5]) - hH (keyL [20, 17, r2, r3, r4, r5]) +
      hV (keyT [20, 17, r2, r3, r4, r5]) - hV (keyB [20, 17, r2, r3, r4, r5]) + FzF zq [20, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_17 = true := by decide +kernel
  simp only [chkB20_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 18, r2, r3, r4, r5]) - hH (keyL [20, 18, r2, r3, r4, r5]) +
      hV (keyT [20, 18, r2, r3, r4, r5]) - hV (keyB [20, 18, r2, r3, r4, r5]) + FzF zq [20, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_18 :
    ∀ r2, r2 < 64 → allowed (code3 20 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 18, r2, r3, r4, r5]) - hH (keyL [20, 18, r2, r3, r4, r5]) +
      hV (keyT [20, 18, r2, r3, r4, r5]) - hV (keyB [20, 18, r2, r3, r4, r5]) + FzF zq [20, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_18 = true := by decide +kernel
  simp only [chkB20_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 19, r2, r3, r4, r5]) - hH (keyL [20, 19, r2, r3, r4, r5]) +
      hV (keyT [20, 19, r2, r3, r4, r5]) - hV (keyB [20, 19, r2, r3, r4, r5]) + FzF zq [20, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_19 :
    ∀ r2, r2 < 64 → allowed (code3 20 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 19, r2, r3, r4, r5]) - hH (keyL [20, 19, r2, r3, r4, r5]) +
      hV (keyT [20, 19, r2, r3, r4, r5]) - hV (keyB [20, 19, r2, r3, r4, r5]) + FzF zq [20, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_19 = true := by decide +kernel
  simp only [chkB20_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 20, r2, r3, r4, r5]) - hH (keyL [20, 20, r2, r3, r4, r5]) +
      hV (keyT [20, 20, r2, r3, r4, r5]) - hV (keyB [20, 20, r2, r3, r4, r5]) + FzF zq [20, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_20 :
    ∀ r2, r2 < 64 → allowed (code3 20 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 20, r2, r3, r4, r5]) - hH (keyL [20, 20, r2, r3, r4, r5]) +
      hV (keyT [20, 20, r2, r3, r4, r5]) - hV (keyB [20, 20, r2, r3, r4, r5]) + FzF zq [20, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_20 = true := by decide +kernel
  simp only [chkB20_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 21, r2, r3, r4, r5]) - hH (keyL [20, 21, r2, r3, r4, r5]) +
      hV (keyT [20, 21, r2, r3, r4, r5]) - hV (keyB [20, 21, r2, r3, r4, r5]) + FzF zq [20, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_21 :
    ∀ r2, r2 < 64 → allowed (code3 20 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 21, r2, r3, r4, r5]) - hH (keyL [20, 21, r2, r3, r4, r5]) +
      hV (keyT [20, 21, r2, r3, r4, r5]) - hV (keyB [20, 21, r2, r3, r4, r5]) + FzF zq [20, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_21 = true := by decide +kernel
  simp only [chkB20_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 22, r2, r3, r4, r5]) - hH (keyL [20, 22, r2, r3, r4, r5]) +
      hV (keyT [20, 22, r2, r3, r4, r5]) - hV (keyB [20, 22, r2, r3, r4, r5]) + FzF zq [20, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_22 :
    ∀ r2, r2 < 64 → allowed (code3 20 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 22, r2, r3, r4, r5]) - hH (keyL [20, 22, r2, r3, r4, r5]) +
      hV (keyT [20, 22, r2, r3, r4, r5]) - hV (keyB [20, 22, r2, r3, r4, r5]) + FzF zq [20, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_22 = true := by decide +kernel
  simp only [chkB20_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 23, r2, r3, r4, r5]) - hH (keyL [20, 23, r2, r3, r4, r5]) +
      hV (keyT [20, 23, r2, r3, r4, r5]) - hV (keyB [20, 23, r2, r3, r4, r5]) + FzF zq [20, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_23 :
    ∀ r2, r2 < 64 → allowed (code3 20 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 23, r2, r3, r4, r5]) - hH (keyL [20, 23, r2, r3, r4, r5]) +
      hV (keyT [20, 23, r2, r3, r4, r5]) - hV (keyB [20, 23, r2, r3, r4, r5]) + FzF zq [20, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_23 = true := by decide +kernel
  simp only [chkB20_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 24, r2, r3, r4, r5]) - hH (keyL [20, 24, r2, r3, r4, r5]) +
      hV (keyT [20, 24, r2, r3, r4, r5]) - hV (keyB [20, 24, r2, r3, r4, r5]) + FzF zq [20, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_24 :
    ∀ r2, r2 < 64 → allowed (code3 20 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 24, r2, r3, r4, r5]) - hH (keyL [20, 24, r2, r3, r4, r5]) +
      hV (keyT [20, 24, r2, r3, r4, r5]) - hV (keyB [20, 24, r2, r3, r4, r5]) + FzF zq [20, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_24 = true := by decide +kernel
  simp only [chkB20_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 25, r2, r3, r4, r5]) - hH (keyL [20, 25, r2, r3, r4, r5]) +
      hV (keyT [20, 25, r2, r3, r4, r5]) - hV (keyB [20, 25, r2, r3, r4, r5]) + FzF zq [20, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_25 :
    ∀ r2, r2 < 64 → allowed (code3 20 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 25, r2, r3, r4, r5]) - hH (keyL [20, 25, r2, r3, r4, r5]) +
      hV (keyT [20, 25, r2, r3, r4, r5]) - hV (keyB [20, 25, r2, r3, r4, r5]) + FzF zq [20, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_25 = true := by decide +kernel
  simp only [chkB20_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 26, r2, r3, r4, r5]) - hH (keyL [20, 26, r2, r3, r4, r5]) +
      hV (keyT [20, 26, r2, r3, r4, r5]) - hV (keyB [20, 26, r2, r3, r4, r5]) + FzF zq [20, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_26 :
    ∀ r2, r2 < 64 → allowed (code3 20 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 26, r2, r3, r4, r5]) - hH (keyL [20, 26, r2, r3, r4, r5]) +
      hV (keyT [20, 26, r2, r3, r4, r5]) - hV (keyB [20, 26, r2, r3, r4, r5]) + FzF zq [20, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_26 = true := by decide +kernel
  simp only [chkB20_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 27, r2, r3, r4, r5]) - hH (keyL [20, 27, r2, r3, r4, r5]) +
      hV (keyT [20, 27, r2, r3, r4, r5]) - hV (keyB [20, 27, r2, r3, r4, r5]) + FzF zq [20, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_27 :
    ∀ r2, r2 < 64 → allowed (code3 20 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 27, r2, r3, r4, r5]) - hH (keyL [20, 27, r2, r3, r4, r5]) +
      hV (keyT [20, 27, r2, r3, r4, r5]) - hV (keyB [20, 27, r2, r3, r4, r5]) + FzF zq [20, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_27 = true := by decide +kernel
  simp only [chkB20_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 28, r2, r3, r4, r5]) - hH (keyL [20, 28, r2, r3, r4, r5]) +
      hV (keyT [20, 28, r2, r3, r4, r5]) - hV (keyB [20, 28, r2, r3, r4, r5]) + FzF zq [20, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_28 :
    ∀ r2, r2 < 64 → allowed (code3 20 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 28, r2, r3, r4, r5]) - hH (keyL [20, 28, r2, r3, r4, r5]) +
      hV (keyT [20, 28, r2, r3, r4, r5]) - hV (keyB [20, 28, r2, r3, r4, r5]) + FzF zq [20, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_28 = true := by decide +kernel
  simp only [chkB20_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 29, r2, r3, r4, r5]) - hH (keyL [20, 29, r2, r3, r4, r5]) +
      hV (keyT [20, 29, r2, r3, r4, r5]) - hV (keyB [20, 29, r2, r3, r4, r5]) + FzF zq [20, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_29 :
    ∀ r2, r2 < 64 → allowed (code3 20 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 29, r2, r3, r4, r5]) - hH (keyL [20, 29, r2, r3, r4, r5]) +
      hV (keyT [20, 29, r2, r3, r4, r5]) - hV (keyB [20, 29, r2, r3, r4, r5]) + FzF zq [20, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_29 = true := by decide +kernel
  simp only [chkB20_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 30, r2, r3, r4, r5]) - hH (keyL [20, 30, r2, r3, r4, r5]) +
      hV (keyT [20, 30, r2, r3, r4, r5]) - hV (keyB [20, 30, r2, r3, r4, r5]) + FzF zq [20, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_30 :
    ∀ r2, r2 < 64 → allowed (code3 20 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 30, r2, r3, r4, r5]) - hH (keyL [20, 30, r2, r3, r4, r5]) +
      hV (keyT [20, 30, r2, r3, r4, r5]) - hV (keyB [20, 30, r2, r3, r4, r5]) + FzF zq [20, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_30 = true := by decide +kernel
  simp only [chkB20_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 31, r2, r3, r4, r5]) - hH (keyL [20, 31, r2, r3, r4, r5]) +
      hV (keyT [20, 31, r2, r3, r4, r5]) - hV (keyB [20, 31, r2, r3, r4, r5]) + FzF zq [20, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_31 :
    ∀ r2, r2 < 64 → allowed (code3 20 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 31, r2, r3, r4, r5]) - hH (keyL [20, 31, r2, r3, r4, r5]) +
      hV (keyT [20, 31, r2, r3, r4, r5]) - hV (keyB [20, 31, r2, r3, r4, r5]) + FzF zq [20, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_31 = true := by decide +kernel
  simp only [chkB20_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 32, r2, r3, r4, r5]) - hH (keyL [20, 32, r2, r3, r4, r5]) +
      hV (keyT [20, 32, r2, r3, r4, r5]) - hV (keyB [20, 32, r2, r3, r4, r5]) + FzF zq [20, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_32 :
    ∀ r2, r2 < 64 → allowed (code3 20 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 32, r2, r3, r4, r5]) - hH (keyL [20, 32, r2, r3, r4, r5]) +
      hV (keyT [20, 32, r2, r3, r4, r5]) - hV (keyB [20, 32, r2, r3, r4, r5]) + FzF zq [20, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_32 = true := by decide +kernel
  simp only [chkB20_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 33, r2, r3, r4, r5]) - hH (keyL [20, 33, r2, r3, r4, r5]) +
      hV (keyT [20, 33, r2, r3, r4, r5]) - hV (keyB [20, 33, r2, r3, r4, r5]) + FzF zq [20, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_33 :
    ∀ r2, r2 < 64 → allowed (code3 20 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 33, r2, r3, r4, r5]) - hH (keyL [20, 33, r2, r3, r4, r5]) +
      hV (keyT [20, 33, r2, r3, r4, r5]) - hV (keyB [20, 33, r2, r3, r4, r5]) + FzF zq [20, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_33 = true := by decide +kernel
  simp only [chkB20_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 34, r2, r3, r4, r5]) - hH (keyL [20, 34, r2, r3, r4, r5]) +
      hV (keyT [20, 34, r2, r3, r4, r5]) - hV (keyB [20, 34, r2, r3, r4, r5]) + FzF zq [20, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_34 :
    ∀ r2, r2 < 64 → allowed (code3 20 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 34, r2, r3, r4, r5]) - hH (keyL [20, 34, r2, r3, r4, r5]) +
      hV (keyT [20, 34, r2, r3, r4, r5]) - hV (keyB [20, 34, r2, r3, r4, r5]) + FzF zq [20, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_34 = true := by decide +kernel
  simp only [chkB20_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 35, r2, r3, r4, r5]) - hH (keyL [20, 35, r2, r3, r4, r5]) +
      hV (keyT [20, 35, r2, r3, r4, r5]) - hV (keyB [20, 35, r2, r3, r4, r5]) + FzF zq [20, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_35 :
    ∀ r2, r2 < 64 → allowed (code3 20 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 35, r2, r3, r4, r5]) - hH (keyL [20, 35, r2, r3, r4, r5]) +
      hV (keyT [20, 35, r2, r3, r4, r5]) - hV (keyB [20, 35, r2, r3, r4, r5]) + FzF zq [20, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_35 = true := by decide +kernel
  simp only [chkB20_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 36, r2, r3, r4, r5]) - hH (keyL [20, 36, r2, r3, r4, r5]) +
      hV (keyT [20, 36, r2, r3, r4, r5]) - hV (keyB [20, 36, r2, r3, r4, r5]) + FzF zq [20, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_36 :
    ∀ r2, r2 < 64 → allowed (code3 20 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 36, r2, r3, r4, r5]) - hH (keyL [20, 36, r2, r3, r4, r5]) +
      hV (keyT [20, 36, r2, r3, r4, r5]) - hV (keyB [20, 36, r2, r3, r4, r5]) + FzF zq [20, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_36 = true := by decide +kernel
  simp only [chkB20_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 37, r2, r3, r4, r5]) - hH (keyL [20, 37, r2, r3, r4, r5]) +
      hV (keyT [20, 37, r2, r3, r4, r5]) - hV (keyB [20, 37, r2, r3, r4, r5]) + FzF zq [20, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_37 :
    ∀ r2, r2 < 64 → allowed (code3 20 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 37, r2, r3, r4, r5]) - hH (keyL [20, 37, r2, r3, r4, r5]) +
      hV (keyT [20, 37, r2, r3, r4, r5]) - hV (keyB [20, 37, r2, r3, r4, r5]) + FzF zq [20, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_37 = true := by decide +kernel
  simp only [chkB20_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 38, r2, r3, r4, r5]) - hH (keyL [20, 38, r2, r3, r4, r5]) +
      hV (keyT [20, 38, r2, r3, r4, r5]) - hV (keyB [20, 38, r2, r3, r4, r5]) + FzF zq [20, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_38 :
    ∀ r2, r2 < 64 → allowed (code3 20 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 38, r2, r3, r4, r5]) - hH (keyL [20, 38, r2, r3, r4, r5]) +
      hV (keyT [20, 38, r2, r3, r4, r5]) - hV (keyB [20, 38, r2, r3, r4, r5]) + FzF zq [20, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_38 = true := by decide +kernel
  simp only [chkB20_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 39, r2, r3, r4, r5]) - hH (keyL [20, 39, r2, r3, r4, r5]) +
      hV (keyT [20, 39, r2, r3, r4, r5]) - hV (keyB [20, 39, r2, r3, r4, r5]) + FzF zq [20, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_39 :
    ∀ r2, r2 < 64 → allowed (code3 20 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 39, r2, r3, r4, r5]) - hH (keyL [20, 39, r2, r3, r4, r5]) +
      hV (keyT [20, 39, r2, r3, r4, r5]) - hV (keyB [20, 39, r2, r3, r4, r5]) + FzF zq [20, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_39 = true := by decide +kernel
  simp only [chkB20_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 40, r2, r3, r4, r5]) - hH (keyL [20, 40, r2, r3, r4, r5]) +
      hV (keyT [20, 40, r2, r3, r4, r5]) - hV (keyB [20, 40, r2, r3, r4, r5]) + FzF zq [20, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_40 :
    ∀ r2, r2 < 64 → allowed (code3 20 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 40, r2, r3, r4, r5]) - hH (keyL [20, 40, r2, r3, r4, r5]) +
      hV (keyT [20, 40, r2, r3, r4, r5]) - hV (keyB [20, 40, r2, r3, r4, r5]) + FzF zq [20, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_40 = true := by decide +kernel
  simp only [chkB20_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 41, r2, r3, r4, r5]) - hH (keyL [20, 41, r2, r3, r4, r5]) +
      hV (keyT [20, 41, r2, r3, r4, r5]) - hV (keyB [20, 41, r2, r3, r4, r5]) + FzF zq [20, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_41 :
    ∀ r2, r2 < 64 → allowed (code3 20 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 41, r2, r3, r4, r5]) - hH (keyL [20, 41, r2, r3, r4, r5]) +
      hV (keyT [20, 41, r2, r3, r4, r5]) - hV (keyB [20, 41, r2, r3, r4, r5]) + FzF zq [20, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_41 = true := by decide +kernel
  simp only [chkB20_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 42, r2, r3, r4, r5]) - hH (keyL [20, 42, r2, r3, r4, r5]) +
      hV (keyT [20, 42, r2, r3, r4, r5]) - hV (keyB [20, 42, r2, r3, r4, r5]) + FzF zq [20, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_42 :
    ∀ r2, r2 < 64 → allowed (code3 20 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 42, r2, r3, r4, r5]) - hH (keyL [20, 42, r2, r3, r4, r5]) +
      hV (keyT [20, 42, r2, r3, r4, r5]) - hV (keyB [20, 42, r2, r3, r4, r5]) + FzF zq [20, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_42 = true := by decide +kernel
  simp only [chkB20_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 43, r2, r3, r4, r5]) - hH (keyL [20, 43, r2, r3, r4, r5]) +
      hV (keyT [20, 43, r2, r3, r4, r5]) - hV (keyB [20, 43, r2, r3, r4, r5]) + FzF zq [20, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_43 :
    ∀ r2, r2 < 64 → allowed (code3 20 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 43, r2, r3, r4, r5]) - hH (keyL [20, 43, r2, r3, r4, r5]) +
      hV (keyT [20, 43, r2, r3, r4, r5]) - hV (keyB [20, 43, r2, r3, r4, r5]) + FzF zq [20, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_43 = true := by decide +kernel
  simp only [chkB20_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 44, r2, r3, r4, r5]) - hH (keyL [20, 44, r2, r3, r4, r5]) +
      hV (keyT [20, 44, r2, r3, r4, r5]) - hV (keyB [20, 44, r2, r3, r4, r5]) + FzF zq [20, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_44 :
    ∀ r2, r2 < 64 → allowed (code3 20 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 44, r2, r3, r4, r5]) - hH (keyL [20, 44, r2, r3, r4, r5]) +
      hV (keyT [20, 44, r2, r3, r4, r5]) - hV (keyB [20, 44, r2, r3, r4, r5]) + FzF zq [20, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_44 = true := by decide +kernel
  simp only [chkB20_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 45, r2, r3, r4, r5]) - hH (keyL [20, 45, r2, r3, r4, r5]) +
      hV (keyT [20, 45, r2, r3, r4, r5]) - hV (keyB [20, 45, r2, r3, r4, r5]) + FzF zq [20, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_45 :
    ∀ r2, r2 < 64 → allowed (code3 20 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 45, r2, r3, r4, r5]) - hH (keyL [20, 45, r2, r3, r4, r5]) +
      hV (keyT [20, 45, r2, r3, r4, r5]) - hV (keyB [20, 45, r2, r3, r4, r5]) + FzF zq [20, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_45 = true := by decide +kernel
  simp only [chkB20_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 46, r2, r3, r4, r5]) - hH (keyL [20, 46, r2, r3, r4, r5]) +
      hV (keyT [20, 46, r2, r3, r4, r5]) - hV (keyB [20, 46, r2, r3, r4, r5]) + FzF zq [20, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_46 :
    ∀ r2, r2 < 64 → allowed (code3 20 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 46, r2, r3, r4, r5]) - hH (keyL [20, 46, r2, r3, r4, r5]) +
      hV (keyT [20, 46, r2, r3, r4, r5]) - hV (keyB [20, 46, r2, r3, r4, r5]) + FzF zq [20, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_46 = true := by decide +kernel
  simp only [chkB20_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 47, r2, r3, r4, r5]) - hH (keyL [20, 47, r2, r3, r4, r5]) +
      hV (keyT [20, 47, r2, r3, r4, r5]) - hV (keyB [20, 47, r2, r3, r4, r5]) + FzF zq [20, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_47 :
    ∀ r2, r2 < 64 → allowed (code3 20 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 47, r2, r3, r4, r5]) - hH (keyL [20, 47, r2, r3, r4, r5]) +
      hV (keyT [20, 47, r2, r3, r4, r5]) - hV (keyB [20, 47, r2, r3, r4, r5]) + FzF zq [20, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_47 = true := by decide +kernel
  simp only [chkB20_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 48, r2, r3, r4, r5]) - hH (keyL [20, 48, r2, r3, r4, r5]) +
      hV (keyT [20, 48, r2, r3, r4, r5]) - hV (keyB [20, 48, r2, r3, r4, r5]) + FzF zq [20, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_48 :
    ∀ r2, r2 < 64 → allowed (code3 20 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 48, r2, r3, r4, r5]) - hH (keyL [20, 48, r2, r3, r4, r5]) +
      hV (keyT [20, 48, r2, r3, r4, r5]) - hV (keyB [20, 48, r2, r3, r4, r5]) + FzF zq [20, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_48 = true := by decide +kernel
  simp only [chkB20_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 49, r2, r3, r4, r5]) - hH (keyL [20, 49, r2, r3, r4, r5]) +
      hV (keyT [20, 49, r2, r3, r4, r5]) - hV (keyB [20, 49, r2, r3, r4, r5]) + FzF zq [20, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_49 :
    ∀ r2, r2 < 64 → allowed (code3 20 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 49, r2, r3, r4, r5]) - hH (keyL [20, 49, r2, r3, r4, r5]) +
      hV (keyT [20, 49, r2, r3, r4, r5]) - hV (keyB [20, 49, r2, r3, r4, r5]) + FzF zq [20, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_49 = true := by decide +kernel
  simp only [chkB20_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 50, r2, r3, r4, r5]) - hH (keyL [20, 50, r2, r3, r4, r5]) +
      hV (keyT [20, 50, r2, r3, r4, r5]) - hV (keyB [20, 50, r2, r3, r4, r5]) + FzF zq [20, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_50 :
    ∀ r2, r2 < 64 → allowed (code3 20 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 50, r2, r3, r4, r5]) - hH (keyL [20, 50, r2, r3, r4, r5]) +
      hV (keyT [20, 50, r2, r3, r4, r5]) - hV (keyB [20, 50, r2, r3, r4, r5]) + FzF zq [20, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_50 = true := by decide +kernel
  simp only [chkB20_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 51, r2, r3, r4, r5]) - hH (keyL [20, 51, r2, r3, r4, r5]) +
      hV (keyT [20, 51, r2, r3, r4, r5]) - hV (keyB [20, 51, r2, r3, r4, r5]) + FzF zq [20, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_51 :
    ∀ r2, r2 < 64 → allowed (code3 20 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 51, r2, r3, r4, r5]) - hH (keyL [20, 51, r2, r3, r4, r5]) +
      hV (keyT [20, 51, r2, r3, r4, r5]) - hV (keyB [20, 51, r2, r3, r4, r5]) + FzF zq [20, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_51 = true := by decide +kernel
  simp only [chkB20_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 52, r2, r3, r4, r5]) - hH (keyL [20, 52, r2, r3, r4, r5]) +
      hV (keyT [20, 52, r2, r3, r4, r5]) - hV (keyB [20, 52, r2, r3, r4, r5]) + FzF zq [20, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_52 :
    ∀ r2, r2 < 64 → allowed (code3 20 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 52, r2, r3, r4, r5]) - hH (keyL [20, 52, r2, r3, r4, r5]) +
      hV (keyT [20, 52, r2, r3, r4, r5]) - hV (keyB [20, 52, r2, r3, r4, r5]) + FzF zq [20, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_52 = true := by decide +kernel
  simp only [chkB20_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 53, r2, r3, r4, r5]) - hH (keyL [20, 53, r2, r3, r4, r5]) +
      hV (keyT [20, 53, r2, r3, r4, r5]) - hV (keyB [20, 53, r2, r3, r4, r5]) + FzF zq [20, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_53 :
    ∀ r2, r2 < 64 → allowed (code3 20 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 53, r2, r3, r4, r5]) - hH (keyL [20, 53, r2, r3, r4, r5]) +
      hV (keyT [20, 53, r2, r3, r4, r5]) - hV (keyB [20, 53, r2, r3, r4, r5]) + FzF zq [20, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_53 = true := by decide +kernel
  simp only [chkB20_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 54, r2, r3, r4, r5]) - hH (keyL [20, 54, r2, r3, r4, r5]) +
      hV (keyT [20, 54, r2, r3, r4, r5]) - hV (keyB [20, 54, r2, r3, r4, r5]) + FzF zq [20, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_54 :
    ∀ r2, r2 < 64 → allowed (code3 20 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 54, r2, r3, r4, r5]) - hH (keyL [20, 54, r2, r3, r4, r5]) +
      hV (keyT [20, 54, r2, r3, r4, r5]) - hV (keyB [20, 54, r2, r3, r4, r5]) + FzF zq [20, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_54 = true := by decide +kernel
  simp only [chkB20_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 55, r2, r3, r4, r5]) - hH (keyL [20, 55, r2, r3, r4, r5]) +
      hV (keyT [20, 55, r2, r3, r4, r5]) - hV (keyB [20, 55, r2, r3, r4, r5]) + FzF zq [20, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_55 :
    ∀ r2, r2 < 64 → allowed (code3 20 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 55, r2, r3, r4, r5]) - hH (keyL [20, 55, r2, r3, r4, r5]) +
      hV (keyT [20, 55, r2, r3, r4, r5]) - hV (keyB [20, 55, r2, r3, r4, r5]) + FzF zq [20, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_55 = true := by decide +kernel
  simp only [chkB20_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 56, r2, r3, r4, r5]) - hH (keyL [20, 56, r2, r3, r4, r5]) +
      hV (keyT [20, 56, r2, r3, r4, r5]) - hV (keyB [20, 56, r2, r3, r4, r5]) + FzF zq [20, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_56 :
    ∀ r2, r2 < 64 → allowed (code3 20 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 56, r2, r3, r4, r5]) - hH (keyL [20, 56, r2, r3, r4, r5]) +
      hV (keyT [20, 56, r2, r3, r4, r5]) - hV (keyB [20, 56, r2, r3, r4, r5]) + FzF zq [20, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_56 = true := by decide +kernel
  simp only [chkB20_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 57, r2, r3, r4, r5]) - hH (keyL [20, 57, r2, r3, r4, r5]) +
      hV (keyT [20, 57, r2, r3, r4, r5]) - hV (keyB [20, 57, r2, r3, r4, r5]) + FzF zq [20, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_57 :
    ∀ r2, r2 < 64 → allowed (code3 20 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 57, r2, r3, r4, r5]) - hH (keyL [20, 57, r2, r3, r4, r5]) +
      hV (keyT [20, 57, r2, r3, r4, r5]) - hV (keyB [20, 57, r2, r3, r4, r5]) + FzF zq [20, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_57 = true := by decide +kernel
  simp only [chkB20_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 58, r2, r3, r4, r5]) - hH (keyL [20, 58, r2, r3, r4, r5]) +
      hV (keyT [20, 58, r2, r3, r4, r5]) - hV (keyB [20, 58, r2, r3, r4, r5]) + FzF zq [20, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_58 :
    ∀ r2, r2 < 64 → allowed (code3 20 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 58, r2, r3, r4, r5]) - hH (keyL [20, 58, r2, r3, r4, r5]) +
      hV (keyT [20, 58, r2, r3, r4, r5]) - hV (keyB [20, 58, r2, r3, r4, r5]) + FzF zq [20, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_58 = true := by decide +kernel
  simp only [chkB20_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 59, r2, r3, r4, r5]) - hH (keyL [20, 59, r2, r3, r4, r5]) +
      hV (keyT [20, 59, r2, r3, r4, r5]) - hV (keyB [20, 59, r2, r3, r4, r5]) + FzF zq [20, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_59 :
    ∀ r2, r2 < 64 → allowed (code3 20 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 59, r2, r3, r4, r5]) - hH (keyL [20, 59, r2, r3, r4, r5]) +
      hV (keyT [20, 59, r2, r3, r4, r5]) - hV (keyB [20, 59, r2, r3, r4, r5]) + FzF zq [20, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_59 = true := by decide +kernel
  simp only [chkB20_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 60, r2, r3, r4, r5]) - hH (keyL [20, 60, r2, r3, r4, r5]) +
      hV (keyT [20, 60, r2, r3, r4, r5]) - hV (keyB [20, 60, r2, r3, r4, r5]) + FzF zq [20, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_60 :
    ∀ r2, r2 < 64 → allowed (code3 20 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 60, r2, r3, r4, r5]) - hH (keyL [20, 60, r2, r3, r4, r5]) +
      hV (keyT [20, 60, r2, r3, r4, r5]) - hV (keyB [20, 60, r2, r3, r4, r5]) + FzF zq [20, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_60 = true := by decide +kernel
  simp only [chkB20_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 61, r2, r3, r4, r5]) - hH (keyL [20, 61, r2, r3, r4, r5]) +
      hV (keyT [20, 61, r2, r3, r4, r5]) - hV (keyB [20, 61, r2, r3, r4, r5]) + FzF zq [20, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_61 :
    ∀ r2, r2 < 64 → allowed (code3 20 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 61, r2, r3, r4, r5]) - hH (keyL [20, 61, r2, r3, r4, r5]) +
      hV (keyT [20, 61, r2, r3, r4, r5]) - hV (keyB [20, 61, r2, r3, r4, r5]) + FzF zq [20, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_61 = true := by decide +kernel
  simp only [chkB20_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 62, r2, r3, r4, r5]) - hH (keyL [20, 62, r2, r3, r4, r5]) +
      hV (keyT [20, 62, r2, r3, r4, r5]) - hV (keyB [20, 62, r2, r3, r4, r5]) + FzF zq [20, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_62 :
    ∀ r2, r2 < 64 → allowed (code3 20 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 62, r2, r3, r4, r5]) - hH (keyL [20, 62, r2, r3, r4, r5]) +
      hV (keyT [20, 62, r2, r3, r4, r5]) - hV (keyB [20, 62, r2, r3, r4, r5]) + FzF zq [20, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_62 = true := by decide +kernel
  simp only [chkB20_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB20_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 20 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [20, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 63, r2, r3, r4, r5]) - hH (keyL [20, 63, r2, r3, r4, r5]) +
      hV (keyT [20, 63, r2, r3, r4, r5]) - hV (keyB [20, 63, r2, r3, r4, r5]) + FzF zq [20, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk20_63 :
    ∀ r2, r2 < 64 → allowed (code3 20 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, 63, r2, r3, r4, r5]) - hH (keyL [20, 63, r2, r3, r4, r5]) +
      hV (keyT [20, 63, r2, r3, r4, r5]) - hV (keyB [20, 63, r2, r3, r4, r5]) + FzF zq [20, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB20_63 = true := by decide +kernel
  simp only [chkB20_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 20 satisfies the certificate inequality. -/
theorem chk20 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 20 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [20, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [20, r1, r2, r3, r4, r5]) - hH (keyL [20, r1, r2, r3, r4, r5]) +
      hV (keyT [20, r1, r2, r3, r4, r5]) - hV (keyB [20, r1, r2, r3, r4, r5]) + FzF zq [20, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk20_0
  · exact chk20_1
  · exact chk20_2
  · exact chk20_3
  · exact chk20_4
  · exact chk20_5
  · exact chk20_6
  · exact chk20_7
  · exact chk20_8
  · exact chk20_9
  · exact chk20_10
  · exact chk20_11
  · exact chk20_12
  · exact chk20_13
  · exact chk20_14
  · exact chk20_15
  · exact chk20_16
  · exact chk20_17
  · exact chk20_18
  · exact chk20_19
  · exact chk20_20
  · exact chk20_21
  · exact chk20_22
  · exact chk20_23
  · exact chk20_24
  · exact chk20_25
  · exact chk20_26
  · exact chk20_27
  · exact chk20_28
  · exact chk20_29
  · exact chk20_30
  · exact chk20_31
  · exact chk20_32
  · exact chk20_33
  · exact chk20_34
  · exact chk20_35
  · exact chk20_36
  · exact chk20_37
  · exact chk20_38
  · exact chk20_39
  · exact chk20_40
  · exact chk20_41
  · exact chk20_42
  · exact chk20_43
  · exact chk20_44
  · exact chk20_45
  · exact chk20_46
  · exact chk20_47
  · exact chk20_48
  · exact chk20_49
  · exact chk20_50
  · exact chk20_51
  · exact chk20_52
  · exact chk20_53
  · exact chk20_54
  · exact chk20_55
  · exact chk20_56
  · exact chk20_57
  · exact chk20_58
  · exact chk20_59
  · exact chk20_60
  · exact chk20_61
  · exact chk20_62
  · exact chk20_63

end ThinCoupled.Proto6
