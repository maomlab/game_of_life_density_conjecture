import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB37_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 0, r2, r3, r4, r5]) - hH (keyL [37, 0, r2, r3, r4, r5]) +
      hV (keyT [37, 0, r2, r3, r4, r5]) - hV (keyB [37, 0, r2, r3, r4, r5]) + FzF zq [37, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_0 :
    ∀ r2, r2 < 64 → allowed (code3 37 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 0, r2, r3, r4, r5]) - hH (keyL [37, 0, r2, r3, r4, r5]) +
      hV (keyT [37, 0, r2, r3, r4, r5]) - hV (keyB [37, 0, r2, r3, r4, r5]) + FzF zq [37, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_0 = true := by decide +kernel
  simp only [chkB37_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 1, r2, r3, r4, r5]) - hH (keyL [37, 1, r2, r3, r4, r5]) +
      hV (keyT [37, 1, r2, r3, r4, r5]) - hV (keyB [37, 1, r2, r3, r4, r5]) + FzF zq [37, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_1 :
    ∀ r2, r2 < 64 → allowed (code3 37 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 1, r2, r3, r4, r5]) - hH (keyL [37, 1, r2, r3, r4, r5]) +
      hV (keyT [37, 1, r2, r3, r4, r5]) - hV (keyB [37, 1, r2, r3, r4, r5]) + FzF zq [37, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_1 = true := by decide +kernel
  simp only [chkB37_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 2, r2, r3, r4, r5]) - hH (keyL [37, 2, r2, r3, r4, r5]) +
      hV (keyT [37, 2, r2, r3, r4, r5]) - hV (keyB [37, 2, r2, r3, r4, r5]) + FzF zq [37, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_2 :
    ∀ r2, r2 < 64 → allowed (code3 37 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 2, r2, r3, r4, r5]) - hH (keyL [37, 2, r2, r3, r4, r5]) +
      hV (keyT [37, 2, r2, r3, r4, r5]) - hV (keyB [37, 2, r2, r3, r4, r5]) + FzF zq [37, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_2 = true := by decide +kernel
  simp only [chkB37_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 3, r2, r3, r4, r5]) - hH (keyL [37, 3, r2, r3, r4, r5]) +
      hV (keyT [37, 3, r2, r3, r4, r5]) - hV (keyB [37, 3, r2, r3, r4, r5]) + FzF zq [37, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_3 :
    ∀ r2, r2 < 64 → allowed (code3 37 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 3, r2, r3, r4, r5]) - hH (keyL [37, 3, r2, r3, r4, r5]) +
      hV (keyT [37, 3, r2, r3, r4, r5]) - hV (keyB [37, 3, r2, r3, r4, r5]) + FzF zq [37, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_3 = true := by decide +kernel
  simp only [chkB37_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 4, r2, r3, r4, r5]) - hH (keyL [37, 4, r2, r3, r4, r5]) +
      hV (keyT [37, 4, r2, r3, r4, r5]) - hV (keyB [37, 4, r2, r3, r4, r5]) + FzF zq [37, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_4 :
    ∀ r2, r2 < 64 → allowed (code3 37 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 4, r2, r3, r4, r5]) - hH (keyL [37, 4, r2, r3, r4, r5]) +
      hV (keyT [37, 4, r2, r3, r4, r5]) - hV (keyB [37, 4, r2, r3, r4, r5]) + FzF zq [37, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_4 = true := by decide +kernel
  simp only [chkB37_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 5, r2, r3, r4, r5]) - hH (keyL [37, 5, r2, r3, r4, r5]) +
      hV (keyT [37, 5, r2, r3, r4, r5]) - hV (keyB [37, 5, r2, r3, r4, r5]) + FzF zq [37, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_5 :
    ∀ r2, r2 < 64 → allowed (code3 37 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 5, r2, r3, r4, r5]) - hH (keyL [37, 5, r2, r3, r4, r5]) +
      hV (keyT [37, 5, r2, r3, r4, r5]) - hV (keyB [37, 5, r2, r3, r4, r5]) + FzF zq [37, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_5 = true := by decide +kernel
  simp only [chkB37_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 6, r2, r3, r4, r5]) - hH (keyL [37, 6, r2, r3, r4, r5]) +
      hV (keyT [37, 6, r2, r3, r4, r5]) - hV (keyB [37, 6, r2, r3, r4, r5]) + FzF zq [37, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_6 :
    ∀ r2, r2 < 64 → allowed (code3 37 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 6, r2, r3, r4, r5]) - hH (keyL [37, 6, r2, r3, r4, r5]) +
      hV (keyT [37, 6, r2, r3, r4, r5]) - hV (keyB [37, 6, r2, r3, r4, r5]) + FzF zq [37, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_6 = true := by decide +kernel
  simp only [chkB37_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 7, r2, r3, r4, r5]) - hH (keyL [37, 7, r2, r3, r4, r5]) +
      hV (keyT [37, 7, r2, r3, r4, r5]) - hV (keyB [37, 7, r2, r3, r4, r5]) + FzF zq [37, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_7 :
    ∀ r2, r2 < 64 → allowed (code3 37 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 7, r2, r3, r4, r5]) - hH (keyL [37, 7, r2, r3, r4, r5]) +
      hV (keyT [37, 7, r2, r3, r4, r5]) - hV (keyB [37, 7, r2, r3, r4, r5]) + FzF zq [37, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_7 = true := by decide +kernel
  simp only [chkB37_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 8, r2, r3, r4, r5]) - hH (keyL [37, 8, r2, r3, r4, r5]) +
      hV (keyT [37, 8, r2, r3, r4, r5]) - hV (keyB [37, 8, r2, r3, r4, r5]) + FzF zq [37, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_8 :
    ∀ r2, r2 < 64 → allowed (code3 37 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 8, r2, r3, r4, r5]) - hH (keyL [37, 8, r2, r3, r4, r5]) +
      hV (keyT [37, 8, r2, r3, r4, r5]) - hV (keyB [37, 8, r2, r3, r4, r5]) + FzF zq [37, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_8 = true := by decide +kernel
  simp only [chkB37_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 9, r2, r3, r4, r5]) - hH (keyL [37, 9, r2, r3, r4, r5]) +
      hV (keyT [37, 9, r2, r3, r4, r5]) - hV (keyB [37, 9, r2, r3, r4, r5]) + FzF zq [37, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_9 :
    ∀ r2, r2 < 64 → allowed (code3 37 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 9, r2, r3, r4, r5]) - hH (keyL [37, 9, r2, r3, r4, r5]) +
      hV (keyT [37, 9, r2, r3, r4, r5]) - hV (keyB [37, 9, r2, r3, r4, r5]) + FzF zq [37, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_9 = true := by decide +kernel
  simp only [chkB37_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 10, r2, r3, r4, r5]) - hH (keyL [37, 10, r2, r3, r4, r5]) +
      hV (keyT [37, 10, r2, r3, r4, r5]) - hV (keyB [37, 10, r2, r3, r4, r5]) + FzF zq [37, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_10 :
    ∀ r2, r2 < 64 → allowed (code3 37 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 10, r2, r3, r4, r5]) - hH (keyL [37, 10, r2, r3, r4, r5]) +
      hV (keyT [37, 10, r2, r3, r4, r5]) - hV (keyB [37, 10, r2, r3, r4, r5]) + FzF zq [37, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_10 = true := by decide +kernel
  simp only [chkB37_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 11, r2, r3, r4, r5]) - hH (keyL [37, 11, r2, r3, r4, r5]) +
      hV (keyT [37, 11, r2, r3, r4, r5]) - hV (keyB [37, 11, r2, r3, r4, r5]) + FzF zq [37, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_11 :
    ∀ r2, r2 < 64 → allowed (code3 37 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 11, r2, r3, r4, r5]) - hH (keyL [37, 11, r2, r3, r4, r5]) +
      hV (keyT [37, 11, r2, r3, r4, r5]) - hV (keyB [37, 11, r2, r3, r4, r5]) + FzF zq [37, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_11 = true := by decide +kernel
  simp only [chkB37_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 12, r2, r3, r4, r5]) - hH (keyL [37, 12, r2, r3, r4, r5]) +
      hV (keyT [37, 12, r2, r3, r4, r5]) - hV (keyB [37, 12, r2, r3, r4, r5]) + FzF zq [37, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_12 :
    ∀ r2, r2 < 64 → allowed (code3 37 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 12, r2, r3, r4, r5]) - hH (keyL [37, 12, r2, r3, r4, r5]) +
      hV (keyT [37, 12, r2, r3, r4, r5]) - hV (keyB [37, 12, r2, r3, r4, r5]) + FzF zq [37, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_12 = true := by decide +kernel
  simp only [chkB37_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 13, r2, r3, r4, r5]) - hH (keyL [37, 13, r2, r3, r4, r5]) +
      hV (keyT [37, 13, r2, r3, r4, r5]) - hV (keyB [37, 13, r2, r3, r4, r5]) + FzF zq [37, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_13 :
    ∀ r2, r2 < 64 → allowed (code3 37 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 13, r2, r3, r4, r5]) - hH (keyL [37, 13, r2, r3, r4, r5]) +
      hV (keyT [37, 13, r2, r3, r4, r5]) - hV (keyB [37, 13, r2, r3, r4, r5]) + FzF zq [37, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_13 = true := by decide +kernel
  simp only [chkB37_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 14, r2, r3, r4, r5]) - hH (keyL [37, 14, r2, r3, r4, r5]) +
      hV (keyT [37, 14, r2, r3, r4, r5]) - hV (keyB [37, 14, r2, r3, r4, r5]) + FzF zq [37, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_14 :
    ∀ r2, r2 < 64 → allowed (code3 37 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 14, r2, r3, r4, r5]) - hH (keyL [37, 14, r2, r3, r4, r5]) +
      hV (keyT [37, 14, r2, r3, r4, r5]) - hV (keyB [37, 14, r2, r3, r4, r5]) + FzF zq [37, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_14 = true := by decide +kernel
  simp only [chkB37_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 15, r2, r3, r4, r5]) - hH (keyL [37, 15, r2, r3, r4, r5]) +
      hV (keyT [37, 15, r2, r3, r4, r5]) - hV (keyB [37, 15, r2, r3, r4, r5]) + FzF zq [37, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_15 :
    ∀ r2, r2 < 64 → allowed (code3 37 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 15, r2, r3, r4, r5]) - hH (keyL [37, 15, r2, r3, r4, r5]) +
      hV (keyT [37, 15, r2, r3, r4, r5]) - hV (keyB [37, 15, r2, r3, r4, r5]) + FzF zq [37, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_15 = true := by decide +kernel
  simp only [chkB37_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 16, r2, r3, r4, r5]) - hH (keyL [37, 16, r2, r3, r4, r5]) +
      hV (keyT [37, 16, r2, r3, r4, r5]) - hV (keyB [37, 16, r2, r3, r4, r5]) + FzF zq [37, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_16 :
    ∀ r2, r2 < 64 → allowed (code3 37 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 16, r2, r3, r4, r5]) - hH (keyL [37, 16, r2, r3, r4, r5]) +
      hV (keyT [37, 16, r2, r3, r4, r5]) - hV (keyB [37, 16, r2, r3, r4, r5]) + FzF zq [37, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_16 = true := by decide +kernel
  simp only [chkB37_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 17, r2, r3, r4, r5]) - hH (keyL [37, 17, r2, r3, r4, r5]) +
      hV (keyT [37, 17, r2, r3, r4, r5]) - hV (keyB [37, 17, r2, r3, r4, r5]) + FzF zq [37, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_17 :
    ∀ r2, r2 < 64 → allowed (code3 37 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 17, r2, r3, r4, r5]) - hH (keyL [37, 17, r2, r3, r4, r5]) +
      hV (keyT [37, 17, r2, r3, r4, r5]) - hV (keyB [37, 17, r2, r3, r4, r5]) + FzF zq [37, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_17 = true := by decide +kernel
  simp only [chkB37_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 18, r2, r3, r4, r5]) - hH (keyL [37, 18, r2, r3, r4, r5]) +
      hV (keyT [37, 18, r2, r3, r4, r5]) - hV (keyB [37, 18, r2, r3, r4, r5]) + FzF zq [37, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_18 :
    ∀ r2, r2 < 64 → allowed (code3 37 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 18, r2, r3, r4, r5]) - hH (keyL [37, 18, r2, r3, r4, r5]) +
      hV (keyT [37, 18, r2, r3, r4, r5]) - hV (keyB [37, 18, r2, r3, r4, r5]) + FzF zq [37, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_18 = true := by decide +kernel
  simp only [chkB37_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 19, r2, r3, r4, r5]) - hH (keyL [37, 19, r2, r3, r4, r5]) +
      hV (keyT [37, 19, r2, r3, r4, r5]) - hV (keyB [37, 19, r2, r3, r4, r5]) + FzF zq [37, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_19 :
    ∀ r2, r2 < 64 → allowed (code3 37 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 19, r2, r3, r4, r5]) - hH (keyL [37, 19, r2, r3, r4, r5]) +
      hV (keyT [37, 19, r2, r3, r4, r5]) - hV (keyB [37, 19, r2, r3, r4, r5]) + FzF zq [37, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_19 = true := by decide +kernel
  simp only [chkB37_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 20, r2, r3, r4, r5]) - hH (keyL [37, 20, r2, r3, r4, r5]) +
      hV (keyT [37, 20, r2, r3, r4, r5]) - hV (keyB [37, 20, r2, r3, r4, r5]) + FzF zq [37, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_20 :
    ∀ r2, r2 < 64 → allowed (code3 37 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 20, r2, r3, r4, r5]) - hH (keyL [37, 20, r2, r3, r4, r5]) +
      hV (keyT [37, 20, r2, r3, r4, r5]) - hV (keyB [37, 20, r2, r3, r4, r5]) + FzF zq [37, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_20 = true := by decide +kernel
  simp only [chkB37_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 21, r2, r3, r4, r5]) - hH (keyL [37, 21, r2, r3, r4, r5]) +
      hV (keyT [37, 21, r2, r3, r4, r5]) - hV (keyB [37, 21, r2, r3, r4, r5]) + FzF zq [37, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_21 :
    ∀ r2, r2 < 64 → allowed (code3 37 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 21, r2, r3, r4, r5]) - hH (keyL [37, 21, r2, r3, r4, r5]) +
      hV (keyT [37, 21, r2, r3, r4, r5]) - hV (keyB [37, 21, r2, r3, r4, r5]) + FzF zq [37, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_21 = true := by decide +kernel
  simp only [chkB37_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 22, r2, r3, r4, r5]) - hH (keyL [37, 22, r2, r3, r4, r5]) +
      hV (keyT [37, 22, r2, r3, r4, r5]) - hV (keyB [37, 22, r2, r3, r4, r5]) + FzF zq [37, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_22 :
    ∀ r2, r2 < 64 → allowed (code3 37 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 22, r2, r3, r4, r5]) - hH (keyL [37, 22, r2, r3, r4, r5]) +
      hV (keyT [37, 22, r2, r3, r4, r5]) - hV (keyB [37, 22, r2, r3, r4, r5]) + FzF zq [37, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_22 = true := by decide +kernel
  simp only [chkB37_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 23, r2, r3, r4, r5]) - hH (keyL [37, 23, r2, r3, r4, r5]) +
      hV (keyT [37, 23, r2, r3, r4, r5]) - hV (keyB [37, 23, r2, r3, r4, r5]) + FzF zq [37, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_23 :
    ∀ r2, r2 < 64 → allowed (code3 37 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 23, r2, r3, r4, r5]) - hH (keyL [37, 23, r2, r3, r4, r5]) +
      hV (keyT [37, 23, r2, r3, r4, r5]) - hV (keyB [37, 23, r2, r3, r4, r5]) + FzF zq [37, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_23 = true := by decide +kernel
  simp only [chkB37_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 24, r2, r3, r4, r5]) - hH (keyL [37, 24, r2, r3, r4, r5]) +
      hV (keyT [37, 24, r2, r3, r4, r5]) - hV (keyB [37, 24, r2, r3, r4, r5]) + FzF zq [37, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_24 :
    ∀ r2, r2 < 64 → allowed (code3 37 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 24, r2, r3, r4, r5]) - hH (keyL [37, 24, r2, r3, r4, r5]) +
      hV (keyT [37, 24, r2, r3, r4, r5]) - hV (keyB [37, 24, r2, r3, r4, r5]) + FzF zq [37, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_24 = true := by decide +kernel
  simp only [chkB37_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 25, r2, r3, r4, r5]) - hH (keyL [37, 25, r2, r3, r4, r5]) +
      hV (keyT [37, 25, r2, r3, r4, r5]) - hV (keyB [37, 25, r2, r3, r4, r5]) + FzF zq [37, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_25 :
    ∀ r2, r2 < 64 → allowed (code3 37 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 25, r2, r3, r4, r5]) - hH (keyL [37, 25, r2, r3, r4, r5]) +
      hV (keyT [37, 25, r2, r3, r4, r5]) - hV (keyB [37, 25, r2, r3, r4, r5]) + FzF zq [37, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_25 = true := by decide +kernel
  simp only [chkB37_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 26, r2, r3, r4, r5]) - hH (keyL [37, 26, r2, r3, r4, r5]) +
      hV (keyT [37, 26, r2, r3, r4, r5]) - hV (keyB [37, 26, r2, r3, r4, r5]) + FzF zq [37, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_26 :
    ∀ r2, r2 < 64 → allowed (code3 37 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 26, r2, r3, r4, r5]) - hH (keyL [37, 26, r2, r3, r4, r5]) +
      hV (keyT [37, 26, r2, r3, r4, r5]) - hV (keyB [37, 26, r2, r3, r4, r5]) + FzF zq [37, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_26 = true := by decide +kernel
  simp only [chkB37_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 27, r2, r3, r4, r5]) - hH (keyL [37, 27, r2, r3, r4, r5]) +
      hV (keyT [37, 27, r2, r3, r4, r5]) - hV (keyB [37, 27, r2, r3, r4, r5]) + FzF zq [37, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_27 :
    ∀ r2, r2 < 64 → allowed (code3 37 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 27, r2, r3, r4, r5]) - hH (keyL [37, 27, r2, r3, r4, r5]) +
      hV (keyT [37, 27, r2, r3, r4, r5]) - hV (keyB [37, 27, r2, r3, r4, r5]) + FzF zq [37, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_27 = true := by decide +kernel
  simp only [chkB37_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 28, r2, r3, r4, r5]) - hH (keyL [37, 28, r2, r3, r4, r5]) +
      hV (keyT [37, 28, r2, r3, r4, r5]) - hV (keyB [37, 28, r2, r3, r4, r5]) + FzF zq [37, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_28 :
    ∀ r2, r2 < 64 → allowed (code3 37 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 28, r2, r3, r4, r5]) - hH (keyL [37, 28, r2, r3, r4, r5]) +
      hV (keyT [37, 28, r2, r3, r4, r5]) - hV (keyB [37, 28, r2, r3, r4, r5]) + FzF zq [37, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_28 = true := by decide +kernel
  simp only [chkB37_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 29, r2, r3, r4, r5]) - hH (keyL [37, 29, r2, r3, r4, r5]) +
      hV (keyT [37, 29, r2, r3, r4, r5]) - hV (keyB [37, 29, r2, r3, r4, r5]) + FzF zq [37, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_29 :
    ∀ r2, r2 < 64 → allowed (code3 37 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 29, r2, r3, r4, r5]) - hH (keyL [37, 29, r2, r3, r4, r5]) +
      hV (keyT [37, 29, r2, r3, r4, r5]) - hV (keyB [37, 29, r2, r3, r4, r5]) + FzF zq [37, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_29 = true := by decide +kernel
  simp only [chkB37_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 30, r2, r3, r4, r5]) - hH (keyL [37, 30, r2, r3, r4, r5]) +
      hV (keyT [37, 30, r2, r3, r4, r5]) - hV (keyB [37, 30, r2, r3, r4, r5]) + FzF zq [37, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_30 :
    ∀ r2, r2 < 64 → allowed (code3 37 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 30, r2, r3, r4, r5]) - hH (keyL [37, 30, r2, r3, r4, r5]) +
      hV (keyT [37, 30, r2, r3, r4, r5]) - hV (keyB [37, 30, r2, r3, r4, r5]) + FzF zq [37, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_30 = true := by decide +kernel
  simp only [chkB37_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 31, r2, r3, r4, r5]) - hH (keyL [37, 31, r2, r3, r4, r5]) +
      hV (keyT [37, 31, r2, r3, r4, r5]) - hV (keyB [37, 31, r2, r3, r4, r5]) + FzF zq [37, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_31 :
    ∀ r2, r2 < 64 → allowed (code3 37 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 31, r2, r3, r4, r5]) - hH (keyL [37, 31, r2, r3, r4, r5]) +
      hV (keyT [37, 31, r2, r3, r4, r5]) - hV (keyB [37, 31, r2, r3, r4, r5]) + FzF zq [37, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_31 = true := by decide +kernel
  simp only [chkB37_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 32, r2, r3, r4, r5]) - hH (keyL [37, 32, r2, r3, r4, r5]) +
      hV (keyT [37, 32, r2, r3, r4, r5]) - hV (keyB [37, 32, r2, r3, r4, r5]) + FzF zq [37, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_32 :
    ∀ r2, r2 < 64 → allowed (code3 37 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 32, r2, r3, r4, r5]) - hH (keyL [37, 32, r2, r3, r4, r5]) +
      hV (keyT [37, 32, r2, r3, r4, r5]) - hV (keyB [37, 32, r2, r3, r4, r5]) + FzF zq [37, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_32 = true := by decide +kernel
  simp only [chkB37_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 33, r2, r3, r4, r5]) - hH (keyL [37, 33, r2, r3, r4, r5]) +
      hV (keyT [37, 33, r2, r3, r4, r5]) - hV (keyB [37, 33, r2, r3, r4, r5]) + FzF zq [37, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_33 :
    ∀ r2, r2 < 64 → allowed (code3 37 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 33, r2, r3, r4, r5]) - hH (keyL [37, 33, r2, r3, r4, r5]) +
      hV (keyT [37, 33, r2, r3, r4, r5]) - hV (keyB [37, 33, r2, r3, r4, r5]) + FzF zq [37, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_33 = true := by decide +kernel
  simp only [chkB37_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 34, r2, r3, r4, r5]) - hH (keyL [37, 34, r2, r3, r4, r5]) +
      hV (keyT [37, 34, r2, r3, r4, r5]) - hV (keyB [37, 34, r2, r3, r4, r5]) + FzF zq [37, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_34 :
    ∀ r2, r2 < 64 → allowed (code3 37 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 34, r2, r3, r4, r5]) - hH (keyL [37, 34, r2, r3, r4, r5]) +
      hV (keyT [37, 34, r2, r3, r4, r5]) - hV (keyB [37, 34, r2, r3, r4, r5]) + FzF zq [37, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_34 = true := by decide +kernel
  simp only [chkB37_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 35, r2, r3, r4, r5]) - hH (keyL [37, 35, r2, r3, r4, r5]) +
      hV (keyT [37, 35, r2, r3, r4, r5]) - hV (keyB [37, 35, r2, r3, r4, r5]) + FzF zq [37, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_35 :
    ∀ r2, r2 < 64 → allowed (code3 37 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 35, r2, r3, r4, r5]) - hH (keyL [37, 35, r2, r3, r4, r5]) +
      hV (keyT [37, 35, r2, r3, r4, r5]) - hV (keyB [37, 35, r2, r3, r4, r5]) + FzF zq [37, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_35 = true := by decide +kernel
  simp only [chkB37_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 36, r2, r3, r4, r5]) - hH (keyL [37, 36, r2, r3, r4, r5]) +
      hV (keyT [37, 36, r2, r3, r4, r5]) - hV (keyB [37, 36, r2, r3, r4, r5]) + FzF zq [37, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_36 :
    ∀ r2, r2 < 64 → allowed (code3 37 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 36, r2, r3, r4, r5]) - hH (keyL [37, 36, r2, r3, r4, r5]) +
      hV (keyT [37, 36, r2, r3, r4, r5]) - hV (keyB [37, 36, r2, r3, r4, r5]) + FzF zq [37, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_36 = true := by decide +kernel
  simp only [chkB37_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 37, r2, r3, r4, r5]) - hH (keyL [37, 37, r2, r3, r4, r5]) +
      hV (keyT [37, 37, r2, r3, r4, r5]) - hV (keyB [37, 37, r2, r3, r4, r5]) + FzF zq [37, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_37 :
    ∀ r2, r2 < 64 → allowed (code3 37 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 37, r2, r3, r4, r5]) - hH (keyL [37, 37, r2, r3, r4, r5]) +
      hV (keyT [37, 37, r2, r3, r4, r5]) - hV (keyB [37, 37, r2, r3, r4, r5]) + FzF zq [37, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_37 = true := by decide +kernel
  simp only [chkB37_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 38, r2, r3, r4, r5]) - hH (keyL [37, 38, r2, r3, r4, r5]) +
      hV (keyT [37, 38, r2, r3, r4, r5]) - hV (keyB [37, 38, r2, r3, r4, r5]) + FzF zq [37, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_38 :
    ∀ r2, r2 < 64 → allowed (code3 37 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 38, r2, r3, r4, r5]) - hH (keyL [37, 38, r2, r3, r4, r5]) +
      hV (keyT [37, 38, r2, r3, r4, r5]) - hV (keyB [37, 38, r2, r3, r4, r5]) + FzF zq [37, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_38 = true := by decide +kernel
  simp only [chkB37_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 39, r2, r3, r4, r5]) - hH (keyL [37, 39, r2, r3, r4, r5]) +
      hV (keyT [37, 39, r2, r3, r4, r5]) - hV (keyB [37, 39, r2, r3, r4, r5]) + FzF zq [37, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_39 :
    ∀ r2, r2 < 64 → allowed (code3 37 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 39, r2, r3, r4, r5]) - hH (keyL [37, 39, r2, r3, r4, r5]) +
      hV (keyT [37, 39, r2, r3, r4, r5]) - hV (keyB [37, 39, r2, r3, r4, r5]) + FzF zq [37, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_39 = true := by decide +kernel
  simp only [chkB37_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 40, r2, r3, r4, r5]) - hH (keyL [37, 40, r2, r3, r4, r5]) +
      hV (keyT [37, 40, r2, r3, r4, r5]) - hV (keyB [37, 40, r2, r3, r4, r5]) + FzF zq [37, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_40 :
    ∀ r2, r2 < 64 → allowed (code3 37 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 40, r2, r3, r4, r5]) - hH (keyL [37, 40, r2, r3, r4, r5]) +
      hV (keyT [37, 40, r2, r3, r4, r5]) - hV (keyB [37, 40, r2, r3, r4, r5]) + FzF zq [37, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_40 = true := by decide +kernel
  simp only [chkB37_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 41, r2, r3, r4, r5]) - hH (keyL [37, 41, r2, r3, r4, r5]) +
      hV (keyT [37, 41, r2, r3, r4, r5]) - hV (keyB [37, 41, r2, r3, r4, r5]) + FzF zq [37, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_41 :
    ∀ r2, r2 < 64 → allowed (code3 37 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 41, r2, r3, r4, r5]) - hH (keyL [37, 41, r2, r3, r4, r5]) +
      hV (keyT [37, 41, r2, r3, r4, r5]) - hV (keyB [37, 41, r2, r3, r4, r5]) + FzF zq [37, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_41 = true := by decide +kernel
  simp only [chkB37_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 42, r2, r3, r4, r5]) - hH (keyL [37, 42, r2, r3, r4, r5]) +
      hV (keyT [37, 42, r2, r3, r4, r5]) - hV (keyB [37, 42, r2, r3, r4, r5]) + FzF zq [37, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_42 :
    ∀ r2, r2 < 64 → allowed (code3 37 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 42, r2, r3, r4, r5]) - hH (keyL [37, 42, r2, r3, r4, r5]) +
      hV (keyT [37, 42, r2, r3, r4, r5]) - hV (keyB [37, 42, r2, r3, r4, r5]) + FzF zq [37, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_42 = true := by decide +kernel
  simp only [chkB37_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 43, r2, r3, r4, r5]) - hH (keyL [37, 43, r2, r3, r4, r5]) +
      hV (keyT [37, 43, r2, r3, r4, r5]) - hV (keyB [37, 43, r2, r3, r4, r5]) + FzF zq [37, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_43 :
    ∀ r2, r2 < 64 → allowed (code3 37 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 43, r2, r3, r4, r5]) - hH (keyL [37, 43, r2, r3, r4, r5]) +
      hV (keyT [37, 43, r2, r3, r4, r5]) - hV (keyB [37, 43, r2, r3, r4, r5]) + FzF zq [37, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_43 = true := by decide +kernel
  simp only [chkB37_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 44, r2, r3, r4, r5]) - hH (keyL [37, 44, r2, r3, r4, r5]) +
      hV (keyT [37, 44, r2, r3, r4, r5]) - hV (keyB [37, 44, r2, r3, r4, r5]) + FzF zq [37, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_44 :
    ∀ r2, r2 < 64 → allowed (code3 37 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 44, r2, r3, r4, r5]) - hH (keyL [37, 44, r2, r3, r4, r5]) +
      hV (keyT [37, 44, r2, r3, r4, r5]) - hV (keyB [37, 44, r2, r3, r4, r5]) + FzF zq [37, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_44 = true := by decide +kernel
  simp only [chkB37_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 45, r2, r3, r4, r5]) - hH (keyL [37, 45, r2, r3, r4, r5]) +
      hV (keyT [37, 45, r2, r3, r4, r5]) - hV (keyB [37, 45, r2, r3, r4, r5]) + FzF zq [37, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_45 :
    ∀ r2, r2 < 64 → allowed (code3 37 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 45, r2, r3, r4, r5]) - hH (keyL [37, 45, r2, r3, r4, r5]) +
      hV (keyT [37, 45, r2, r3, r4, r5]) - hV (keyB [37, 45, r2, r3, r4, r5]) + FzF zq [37, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_45 = true := by decide +kernel
  simp only [chkB37_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 46, r2, r3, r4, r5]) - hH (keyL [37, 46, r2, r3, r4, r5]) +
      hV (keyT [37, 46, r2, r3, r4, r5]) - hV (keyB [37, 46, r2, r3, r4, r5]) + FzF zq [37, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_46 :
    ∀ r2, r2 < 64 → allowed (code3 37 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 46, r2, r3, r4, r5]) - hH (keyL [37, 46, r2, r3, r4, r5]) +
      hV (keyT [37, 46, r2, r3, r4, r5]) - hV (keyB [37, 46, r2, r3, r4, r5]) + FzF zq [37, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_46 = true := by decide +kernel
  simp only [chkB37_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 47, r2, r3, r4, r5]) - hH (keyL [37, 47, r2, r3, r4, r5]) +
      hV (keyT [37, 47, r2, r3, r4, r5]) - hV (keyB [37, 47, r2, r3, r4, r5]) + FzF zq [37, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_47 :
    ∀ r2, r2 < 64 → allowed (code3 37 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 47, r2, r3, r4, r5]) - hH (keyL [37, 47, r2, r3, r4, r5]) +
      hV (keyT [37, 47, r2, r3, r4, r5]) - hV (keyB [37, 47, r2, r3, r4, r5]) + FzF zq [37, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_47 = true := by decide +kernel
  simp only [chkB37_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 48, r2, r3, r4, r5]) - hH (keyL [37, 48, r2, r3, r4, r5]) +
      hV (keyT [37, 48, r2, r3, r4, r5]) - hV (keyB [37, 48, r2, r3, r4, r5]) + FzF zq [37, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_48 :
    ∀ r2, r2 < 64 → allowed (code3 37 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 48, r2, r3, r4, r5]) - hH (keyL [37, 48, r2, r3, r4, r5]) +
      hV (keyT [37, 48, r2, r3, r4, r5]) - hV (keyB [37, 48, r2, r3, r4, r5]) + FzF zq [37, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_48 = true := by decide +kernel
  simp only [chkB37_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 49, r2, r3, r4, r5]) - hH (keyL [37, 49, r2, r3, r4, r5]) +
      hV (keyT [37, 49, r2, r3, r4, r5]) - hV (keyB [37, 49, r2, r3, r4, r5]) + FzF zq [37, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_49 :
    ∀ r2, r2 < 64 → allowed (code3 37 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 49, r2, r3, r4, r5]) - hH (keyL [37, 49, r2, r3, r4, r5]) +
      hV (keyT [37, 49, r2, r3, r4, r5]) - hV (keyB [37, 49, r2, r3, r4, r5]) + FzF zq [37, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_49 = true := by decide +kernel
  simp only [chkB37_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 50, r2, r3, r4, r5]) - hH (keyL [37, 50, r2, r3, r4, r5]) +
      hV (keyT [37, 50, r2, r3, r4, r5]) - hV (keyB [37, 50, r2, r3, r4, r5]) + FzF zq [37, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_50 :
    ∀ r2, r2 < 64 → allowed (code3 37 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 50, r2, r3, r4, r5]) - hH (keyL [37, 50, r2, r3, r4, r5]) +
      hV (keyT [37, 50, r2, r3, r4, r5]) - hV (keyB [37, 50, r2, r3, r4, r5]) + FzF zq [37, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_50 = true := by decide +kernel
  simp only [chkB37_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 51, r2, r3, r4, r5]) - hH (keyL [37, 51, r2, r3, r4, r5]) +
      hV (keyT [37, 51, r2, r3, r4, r5]) - hV (keyB [37, 51, r2, r3, r4, r5]) + FzF zq [37, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_51 :
    ∀ r2, r2 < 64 → allowed (code3 37 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 51, r2, r3, r4, r5]) - hH (keyL [37, 51, r2, r3, r4, r5]) +
      hV (keyT [37, 51, r2, r3, r4, r5]) - hV (keyB [37, 51, r2, r3, r4, r5]) + FzF zq [37, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_51 = true := by decide +kernel
  simp only [chkB37_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 52, r2, r3, r4, r5]) - hH (keyL [37, 52, r2, r3, r4, r5]) +
      hV (keyT [37, 52, r2, r3, r4, r5]) - hV (keyB [37, 52, r2, r3, r4, r5]) + FzF zq [37, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_52 :
    ∀ r2, r2 < 64 → allowed (code3 37 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 52, r2, r3, r4, r5]) - hH (keyL [37, 52, r2, r3, r4, r5]) +
      hV (keyT [37, 52, r2, r3, r4, r5]) - hV (keyB [37, 52, r2, r3, r4, r5]) + FzF zq [37, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_52 = true := by decide +kernel
  simp only [chkB37_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 53, r2, r3, r4, r5]) - hH (keyL [37, 53, r2, r3, r4, r5]) +
      hV (keyT [37, 53, r2, r3, r4, r5]) - hV (keyB [37, 53, r2, r3, r4, r5]) + FzF zq [37, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_53 :
    ∀ r2, r2 < 64 → allowed (code3 37 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 53, r2, r3, r4, r5]) - hH (keyL [37, 53, r2, r3, r4, r5]) +
      hV (keyT [37, 53, r2, r3, r4, r5]) - hV (keyB [37, 53, r2, r3, r4, r5]) + FzF zq [37, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_53 = true := by decide +kernel
  simp only [chkB37_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 54, r2, r3, r4, r5]) - hH (keyL [37, 54, r2, r3, r4, r5]) +
      hV (keyT [37, 54, r2, r3, r4, r5]) - hV (keyB [37, 54, r2, r3, r4, r5]) + FzF zq [37, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_54 :
    ∀ r2, r2 < 64 → allowed (code3 37 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 54, r2, r3, r4, r5]) - hH (keyL [37, 54, r2, r3, r4, r5]) +
      hV (keyT [37, 54, r2, r3, r4, r5]) - hV (keyB [37, 54, r2, r3, r4, r5]) + FzF zq [37, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_54 = true := by decide +kernel
  simp only [chkB37_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 55, r2, r3, r4, r5]) - hH (keyL [37, 55, r2, r3, r4, r5]) +
      hV (keyT [37, 55, r2, r3, r4, r5]) - hV (keyB [37, 55, r2, r3, r4, r5]) + FzF zq [37, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_55 :
    ∀ r2, r2 < 64 → allowed (code3 37 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 55, r2, r3, r4, r5]) - hH (keyL [37, 55, r2, r3, r4, r5]) +
      hV (keyT [37, 55, r2, r3, r4, r5]) - hV (keyB [37, 55, r2, r3, r4, r5]) + FzF zq [37, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_55 = true := by decide +kernel
  simp only [chkB37_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 56, r2, r3, r4, r5]) - hH (keyL [37, 56, r2, r3, r4, r5]) +
      hV (keyT [37, 56, r2, r3, r4, r5]) - hV (keyB [37, 56, r2, r3, r4, r5]) + FzF zq [37, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_56 :
    ∀ r2, r2 < 64 → allowed (code3 37 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 56, r2, r3, r4, r5]) - hH (keyL [37, 56, r2, r3, r4, r5]) +
      hV (keyT [37, 56, r2, r3, r4, r5]) - hV (keyB [37, 56, r2, r3, r4, r5]) + FzF zq [37, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_56 = true := by decide +kernel
  simp only [chkB37_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 57, r2, r3, r4, r5]) - hH (keyL [37, 57, r2, r3, r4, r5]) +
      hV (keyT [37, 57, r2, r3, r4, r5]) - hV (keyB [37, 57, r2, r3, r4, r5]) + FzF zq [37, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_57 :
    ∀ r2, r2 < 64 → allowed (code3 37 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 57, r2, r3, r4, r5]) - hH (keyL [37, 57, r2, r3, r4, r5]) +
      hV (keyT [37, 57, r2, r3, r4, r5]) - hV (keyB [37, 57, r2, r3, r4, r5]) + FzF zq [37, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_57 = true := by decide +kernel
  simp only [chkB37_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 58, r2, r3, r4, r5]) - hH (keyL [37, 58, r2, r3, r4, r5]) +
      hV (keyT [37, 58, r2, r3, r4, r5]) - hV (keyB [37, 58, r2, r3, r4, r5]) + FzF zq [37, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_58 :
    ∀ r2, r2 < 64 → allowed (code3 37 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 58, r2, r3, r4, r5]) - hH (keyL [37, 58, r2, r3, r4, r5]) +
      hV (keyT [37, 58, r2, r3, r4, r5]) - hV (keyB [37, 58, r2, r3, r4, r5]) + FzF zq [37, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_58 = true := by decide +kernel
  simp only [chkB37_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 59, r2, r3, r4, r5]) - hH (keyL [37, 59, r2, r3, r4, r5]) +
      hV (keyT [37, 59, r2, r3, r4, r5]) - hV (keyB [37, 59, r2, r3, r4, r5]) + FzF zq [37, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_59 :
    ∀ r2, r2 < 64 → allowed (code3 37 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 59, r2, r3, r4, r5]) - hH (keyL [37, 59, r2, r3, r4, r5]) +
      hV (keyT [37, 59, r2, r3, r4, r5]) - hV (keyB [37, 59, r2, r3, r4, r5]) + FzF zq [37, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_59 = true := by decide +kernel
  simp only [chkB37_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 60, r2, r3, r4, r5]) - hH (keyL [37, 60, r2, r3, r4, r5]) +
      hV (keyT [37, 60, r2, r3, r4, r5]) - hV (keyB [37, 60, r2, r3, r4, r5]) + FzF zq [37, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_60 :
    ∀ r2, r2 < 64 → allowed (code3 37 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 60, r2, r3, r4, r5]) - hH (keyL [37, 60, r2, r3, r4, r5]) +
      hV (keyT [37, 60, r2, r3, r4, r5]) - hV (keyB [37, 60, r2, r3, r4, r5]) + FzF zq [37, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_60 = true := by decide +kernel
  simp only [chkB37_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 61, r2, r3, r4, r5]) - hH (keyL [37, 61, r2, r3, r4, r5]) +
      hV (keyT [37, 61, r2, r3, r4, r5]) - hV (keyB [37, 61, r2, r3, r4, r5]) + FzF zq [37, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_61 :
    ∀ r2, r2 < 64 → allowed (code3 37 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 61, r2, r3, r4, r5]) - hH (keyL [37, 61, r2, r3, r4, r5]) +
      hV (keyT [37, 61, r2, r3, r4, r5]) - hV (keyB [37, 61, r2, r3, r4, r5]) + FzF zq [37, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_61 = true := by decide +kernel
  simp only [chkB37_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 62, r2, r3, r4, r5]) - hH (keyL [37, 62, r2, r3, r4, r5]) +
      hV (keyT [37, 62, r2, r3, r4, r5]) - hV (keyB [37, 62, r2, r3, r4, r5]) + FzF zq [37, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_62 :
    ∀ r2, r2 < 64 → allowed (code3 37 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 62, r2, r3, r4, r5]) - hH (keyL [37, 62, r2, r3, r4, r5]) +
      hV (keyT [37, 62, r2, r3, r4, r5]) - hV (keyB [37, 62, r2, r3, r4, r5]) + FzF zq [37, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_62 = true := by decide +kernel
  simp only [chkB37_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB37_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 37 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [37, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 63, r2, r3, r4, r5]) - hH (keyL [37, 63, r2, r3, r4, r5]) +
      hV (keyT [37, 63, r2, r3, r4, r5]) - hV (keyB [37, 63, r2, r3, r4, r5]) + FzF zq [37, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk37_63 :
    ∀ r2, r2 < 64 → allowed (code3 37 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, 63, r2, r3, r4, r5]) - hH (keyL [37, 63, r2, r3, r4, r5]) +
      hV (keyT [37, 63, r2, r3, r4, r5]) - hV (keyB [37, 63, r2, r3, r4, r5]) + FzF zq [37, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB37_63 = true := by decide +kernel
  simp only [chkB37_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 37 satisfies the certificate inequality. -/
theorem chk37 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 37 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [37, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [37, r1, r2, r3, r4, r5]) - hH (keyL [37, r1, r2, r3, r4, r5]) +
      hV (keyT [37, r1, r2, r3, r4, r5]) - hV (keyB [37, r1, r2, r3, r4, r5]) + FzF zq [37, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk37_0
  · exact chk37_1
  · exact chk37_2
  · exact chk37_3
  · exact chk37_4
  · exact chk37_5
  · exact chk37_6
  · exact chk37_7
  · exact chk37_8
  · exact chk37_9
  · exact chk37_10
  · exact chk37_11
  · exact chk37_12
  · exact chk37_13
  · exact chk37_14
  · exact chk37_15
  · exact chk37_16
  · exact chk37_17
  · exact chk37_18
  · exact chk37_19
  · exact chk37_20
  · exact chk37_21
  · exact chk37_22
  · exact chk37_23
  · exact chk37_24
  · exact chk37_25
  · exact chk37_26
  · exact chk37_27
  · exact chk37_28
  · exact chk37_29
  · exact chk37_30
  · exact chk37_31
  · exact chk37_32
  · exact chk37_33
  · exact chk37_34
  · exact chk37_35
  · exact chk37_36
  · exact chk37_37
  · exact chk37_38
  · exact chk37_39
  · exact chk37_40
  · exact chk37_41
  · exact chk37_42
  · exact chk37_43
  · exact chk37_44
  · exact chk37_45
  · exact chk37_46
  · exact chk37_47
  · exact chk37_48
  · exact chk37_49
  · exact chk37_50
  · exact chk37_51
  · exact chk37_52
  · exact chk37_53
  · exact chk37_54
  · exact chk37_55
  · exact chk37_56
  · exact chk37_57
  · exact chk37_58
  · exact chk37_59
  · exact chk37_60
  · exact chk37_61
  · exact chk37_62
  · exact chk37_63

end ThinCoupled.Proto6
