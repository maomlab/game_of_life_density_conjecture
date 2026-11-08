import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB53_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 0, r2, r3, r4, r5]) - hH (keyL [53, 0, r2, r3, r4, r5]) +
      hV (keyT [53, 0, r2, r3, r4, r5]) - hV (keyB [53, 0, r2, r3, r4, r5]) + FzF zq [53, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_0 :
    ∀ r2, r2 < 64 → allowed (code3 53 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 0, r2, r3, r4, r5]) - hH (keyL [53, 0, r2, r3, r4, r5]) +
      hV (keyT [53, 0, r2, r3, r4, r5]) - hV (keyB [53, 0, r2, r3, r4, r5]) + FzF zq [53, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_0 = true := by decide +kernel
  simp only [chkB53_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 1, r2, r3, r4, r5]) - hH (keyL [53, 1, r2, r3, r4, r5]) +
      hV (keyT [53, 1, r2, r3, r4, r5]) - hV (keyB [53, 1, r2, r3, r4, r5]) + FzF zq [53, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_1 :
    ∀ r2, r2 < 64 → allowed (code3 53 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 1, r2, r3, r4, r5]) - hH (keyL [53, 1, r2, r3, r4, r5]) +
      hV (keyT [53, 1, r2, r3, r4, r5]) - hV (keyB [53, 1, r2, r3, r4, r5]) + FzF zq [53, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_1 = true := by decide +kernel
  simp only [chkB53_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 2, r2, r3, r4, r5]) - hH (keyL [53, 2, r2, r3, r4, r5]) +
      hV (keyT [53, 2, r2, r3, r4, r5]) - hV (keyB [53, 2, r2, r3, r4, r5]) + FzF zq [53, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_2 :
    ∀ r2, r2 < 64 → allowed (code3 53 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 2, r2, r3, r4, r5]) - hH (keyL [53, 2, r2, r3, r4, r5]) +
      hV (keyT [53, 2, r2, r3, r4, r5]) - hV (keyB [53, 2, r2, r3, r4, r5]) + FzF zq [53, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_2 = true := by decide +kernel
  simp only [chkB53_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 3, r2, r3, r4, r5]) - hH (keyL [53, 3, r2, r3, r4, r5]) +
      hV (keyT [53, 3, r2, r3, r4, r5]) - hV (keyB [53, 3, r2, r3, r4, r5]) + FzF zq [53, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_3 :
    ∀ r2, r2 < 64 → allowed (code3 53 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 3, r2, r3, r4, r5]) - hH (keyL [53, 3, r2, r3, r4, r5]) +
      hV (keyT [53, 3, r2, r3, r4, r5]) - hV (keyB [53, 3, r2, r3, r4, r5]) + FzF zq [53, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_3 = true := by decide +kernel
  simp only [chkB53_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 4, r2, r3, r4, r5]) - hH (keyL [53, 4, r2, r3, r4, r5]) +
      hV (keyT [53, 4, r2, r3, r4, r5]) - hV (keyB [53, 4, r2, r3, r4, r5]) + FzF zq [53, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_4 :
    ∀ r2, r2 < 64 → allowed (code3 53 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 4, r2, r3, r4, r5]) - hH (keyL [53, 4, r2, r3, r4, r5]) +
      hV (keyT [53, 4, r2, r3, r4, r5]) - hV (keyB [53, 4, r2, r3, r4, r5]) + FzF zq [53, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_4 = true := by decide +kernel
  simp only [chkB53_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 5, r2, r3, r4, r5]) - hH (keyL [53, 5, r2, r3, r4, r5]) +
      hV (keyT [53, 5, r2, r3, r4, r5]) - hV (keyB [53, 5, r2, r3, r4, r5]) + FzF zq [53, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_5 :
    ∀ r2, r2 < 64 → allowed (code3 53 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 5, r2, r3, r4, r5]) - hH (keyL [53, 5, r2, r3, r4, r5]) +
      hV (keyT [53, 5, r2, r3, r4, r5]) - hV (keyB [53, 5, r2, r3, r4, r5]) + FzF zq [53, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_5 = true := by decide +kernel
  simp only [chkB53_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 6, r2, r3, r4, r5]) - hH (keyL [53, 6, r2, r3, r4, r5]) +
      hV (keyT [53, 6, r2, r3, r4, r5]) - hV (keyB [53, 6, r2, r3, r4, r5]) + FzF zq [53, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_6 :
    ∀ r2, r2 < 64 → allowed (code3 53 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 6, r2, r3, r4, r5]) - hH (keyL [53, 6, r2, r3, r4, r5]) +
      hV (keyT [53, 6, r2, r3, r4, r5]) - hV (keyB [53, 6, r2, r3, r4, r5]) + FzF zq [53, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_6 = true := by decide +kernel
  simp only [chkB53_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 7, r2, r3, r4, r5]) - hH (keyL [53, 7, r2, r3, r4, r5]) +
      hV (keyT [53, 7, r2, r3, r4, r5]) - hV (keyB [53, 7, r2, r3, r4, r5]) + FzF zq [53, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_7 :
    ∀ r2, r2 < 64 → allowed (code3 53 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 7, r2, r3, r4, r5]) - hH (keyL [53, 7, r2, r3, r4, r5]) +
      hV (keyT [53, 7, r2, r3, r4, r5]) - hV (keyB [53, 7, r2, r3, r4, r5]) + FzF zq [53, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_7 = true := by decide +kernel
  simp only [chkB53_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 8, r2, r3, r4, r5]) - hH (keyL [53, 8, r2, r3, r4, r5]) +
      hV (keyT [53, 8, r2, r3, r4, r5]) - hV (keyB [53, 8, r2, r3, r4, r5]) + FzF zq [53, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_8 :
    ∀ r2, r2 < 64 → allowed (code3 53 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 8, r2, r3, r4, r5]) - hH (keyL [53, 8, r2, r3, r4, r5]) +
      hV (keyT [53, 8, r2, r3, r4, r5]) - hV (keyB [53, 8, r2, r3, r4, r5]) + FzF zq [53, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_8 = true := by decide +kernel
  simp only [chkB53_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 9, r2, r3, r4, r5]) - hH (keyL [53, 9, r2, r3, r4, r5]) +
      hV (keyT [53, 9, r2, r3, r4, r5]) - hV (keyB [53, 9, r2, r3, r4, r5]) + FzF zq [53, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_9 :
    ∀ r2, r2 < 64 → allowed (code3 53 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 9, r2, r3, r4, r5]) - hH (keyL [53, 9, r2, r3, r4, r5]) +
      hV (keyT [53, 9, r2, r3, r4, r5]) - hV (keyB [53, 9, r2, r3, r4, r5]) + FzF zq [53, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_9 = true := by decide +kernel
  simp only [chkB53_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 10, r2, r3, r4, r5]) - hH (keyL [53, 10, r2, r3, r4, r5]) +
      hV (keyT [53, 10, r2, r3, r4, r5]) - hV (keyB [53, 10, r2, r3, r4, r5]) + FzF zq [53, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_10 :
    ∀ r2, r2 < 64 → allowed (code3 53 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 10, r2, r3, r4, r5]) - hH (keyL [53, 10, r2, r3, r4, r5]) +
      hV (keyT [53, 10, r2, r3, r4, r5]) - hV (keyB [53, 10, r2, r3, r4, r5]) + FzF zq [53, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_10 = true := by decide +kernel
  simp only [chkB53_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 11, r2, r3, r4, r5]) - hH (keyL [53, 11, r2, r3, r4, r5]) +
      hV (keyT [53, 11, r2, r3, r4, r5]) - hV (keyB [53, 11, r2, r3, r4, r5]) + FzF zq [53, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_11 :
    ∀ r2, r2 < 64 → allowed (code3 53 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 11, r2, r3, r4, r5]) - hH (keyL [53, 11, r2, r3, r4, r5]) +
      hV (keyT [53, 11, r2, r3, r4, r5]) - hV (keyB [53, 11, r2, r3, r4, r5]) + FzF zq [53, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_11 = true := by decide +kernel
  simp only [chkB53_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 12, r2, r3, r4, r5]) - hH (keyL [53, 12, r2, r3, r4, r5]) +
      hV (keyT [53, 12, r2, r3, r4, r5]) - hV (keyB [53, 12, r2, r3, r4, r5]) + FzF zq [53, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_12 :
    ∀ r2, r2 < 64 → allowed (code3 53 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 12, r2, r3, r4, r5]) - hH (keyL [53, 12, r2, r3, r4, r5]) +
      hV (keyT [53, 12, r2, r3, r4, r5]) - hV (keyB [53, 12, r2, r3, r4, r5]) + FzF zq [53, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_12 = true := by decide +kernel
  simp only [chkB53_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 13, r2, r3, r4, r5]) - hH (keyL [53, 13, r2, r3, r4, r5]) +
      hV (keyT [53, 13, r2, r3, r4, r5]) - hV (keyB [53, 13, r2, r3, r4, r5]) + FzF zq [53, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_13 :
    ∀ r2, r2 < 64 → allowed (code3 53 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 13, r2, r3, r4, r5]) - hH (keyL [53, 13, r2, r3, r4, r5]) +
      hV (keyT [53, 13, r2, r3, r4, r5]) - hV (keyB [53, 13, r2, r3, r4, r5]) + FzF zq [53, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_13 = true := by decide +kernel
  simp only [chkB53_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 14, r2, r3, r4, r5]) - hH (keyL [53, 14, r2, r3, r4, r5]) +
      hV (keyT [53, 14, r2, r3, r4, r5]) - hV (keyB [53, 14, r2, r3, r4, r5]) + FzF zq [53, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_14 :
    ∀ r2, r2 < 64 → allowed (code3 53 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 14, r2, r3, r4, r5]) - hH (keyL [53, 14, r2, r3, r4, r5]) +
      hV (keyT [53, 14, r2, r3, r4, r5]) - hV (keyB [53, 14, r2, r3, r4, r5]) + FzF zq [53, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_14 = true := by decide +kernel
  simp only [chkB53_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 15, r2, r3, r4, r5]) - hH (keyL [53, 15, r2, r3, r4, r5]) +
      hV (keyT [53, 15, r2, r3, r4, r5]) - hV (keyB [53, 15, r2, r3, r4, r5]) + FzF zq [53, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_15 :
    ∀ r2, r2 < 64 → allowed (code3 53 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 15, r2, r3, r4, r5]) - hH (keyL [53, 15, r2, r3, r4, r5]) +
      hV (keyT [53, 15, r2, r3, r4, r5]) - hV (keyB [53, 15, r2, r3, r4, r5]) + FzF zq [53, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_15 = true := by decide +kernel
  simp only [chkB53_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 16, r2, r3, r4, r5]) - hH (keyL [53, 16, r2, r3, r4, r5]) +
      hV (keyT [53, 16, r2, r3, r4, r5]) - hV (keyB [53, 16, r2, r3, r4, r5]) + FzF zq [53, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_16 :
    ∀ r2, r2 < 64 → allowed (code3 53 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 16, r2, r3, r4, r5]) - hH (keyL [53, 16, r2, r3, r4, r5]) +
      hV (keyT [53, 16, r2, r3, r4, r5]) - hV (keyB [53, 16, r2, r3, r4, r5]) + FzF zq [53, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_16 = true := by decide +kernel
  simp only [chkB53_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 17, r2, r3, r4, r5]) - hH (keyL [53, 17, r2, r3, r4, r5]) +
      hV (keyT [53, 17, r2, r3, r4, r5]) - hV (keyB [53, 17, r2, r3, r4, r5]) + FzF zq [53, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_17 :
    ∀ r2, r2 < 64 → allowed (code3 53 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 17, r2, r3, r4, r5]) - hH (keyL [53, 17, r2, r3, r4, r5]) +
      hV (keyT [53, 17, r2, r3, r4, r5]) - hV (keyB [53, 17, r2, r3, r4, r5]) + FzF zq [53, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_17 = true := by decide +kernel
  simp only [chkB53_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 18, r2, r3, r4, r5]) - hH (keyL [53, 18, r2, r3, r4, r5]) +
      hV (keyT [53, 18, r2, r3, r4, r5]) - hV (keyB [53, 18, r2, r3, r4, r5]) + FzF zq [53, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_18 :
    ∀ r2, r2 < 64 → allowed (code3 53 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 18, r2, r3, r4, r5]) - hH (keyL [53, 18, r2, r3, r4, r5]) +
      hV (keyT [53, 18, r2, r3, r4, r5]) - hV (keyB [53, 18, r2, r3, r4, r5]) + FzF zq [53, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_18 = true := by decide +kernel
  simp only [chkB53_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 19, r2, r3, r4, r5]) - hH (keyL [53, 19, r2, r3, r4, r5]) +
      hV (keyT [53, 19, r2, r3, r4, r5]) - hV (keyB [53, 19, r2, r3, r4, r5]) + FzF zq [53, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_19 :
    ∀ r2, r2 < 64 → allowed (code3 53 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 19, r2, r3, r4, r5]) - hH (keyL [53, 19, r2, r3, r4, r5]) +
      hV (keyT [53, 19, r2, r3, r4, r5]) - hV (keyB [53, 19, r2, r3, r4, r5]) + FzF zq [53, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_19 = true := by decide +kernel
  simp only [chkB53_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 20, r2, r3, r4, r5]) - hH (keyL [53, 20, r2, r3, r4, r5]) +
      hV (keyT [53, 20, r2, r3, r4, r5]) - hV (keyB [53, 20, r2, r3, r4, r5]) + FzF zq [53, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_20 :
    ∀ r2, r2 < 64 → allowed (code3 53 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 20, r2, r3, r4, r5]) - hH (keyL [53, 20, r2, r3, r4, r5]) +
      hV (keyT [53, 20, r2, r3, r4, r5]) - hV (keyB [53, 20, r2, r3, r4, r5]) + FzF zq [53, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_20 = true := by decide +kernel
  simp only [chkB53_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 21, r2, r3, r4, r5]) - hH (keyL [53, 21, r2, r3, r4, r5]) +
      hV (keyT [53, 21, r2, r3, r4, r5]) - hV (keyB [53, 21, r2, r3, r4, r5]) + FzF zq [53, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_21 :
    ∀ r2, r2 < 64 → allowed (code3 53 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 21, r2, r3, r4, r5]) - hH (keyL [53, 21, r2, r3, r4, r5]) +
      hV (keyT [53, 21, r2, r3, r4, r5]) - hV (keyB [53, 21, r2, r3, r4, r5]) + FzF zq [53, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_21 = true := by decide +kernel
  simp only [chkB53_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 22, r2, r3, r4, r5]) - hH (keyL [53, 22, r2, r3, r4, r5]) +
      hV (keyT [53, 22, r2, r3, r4, r5]) - hV (keyB [53, 22, r2, r3, r4, r5]) + FzF zq [53, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_22 :
    ∀ r2, r2 < 64 → allowed (code3 53 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 22, r2, r3, r4, r5]) - hH (keyL [53, 22, r2, r3, r4, r5]) +
      hV (keyT [53, 22, r2, r3, r4, r5]) - hV (keyB [53, 22, r2, r3, r4, r5]) + FzF zq [53, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_22 = true := by decide +kernel
  simp only [chkB53_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 23, r2, r3, r4, r5]) - hH (keyL [53, 23, r2, r3, r4, r5]) +
      hV (keyT [53, 23, r2, r3, r4, r5]) - hV (keyB [53, 23, r2, r3, r4, r5]) + FzF zq [53, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_23 :
    ∀ r2, r2 < 64 → allowed (code3 53 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 23, r2, r3, r4, r5]) - hH (keyL [53, 23, r2, r3, r4, r5]) +
      hV (keyT [53, 23, r2, r3, r4, r5]) - hV (keyB [53, 23, r2, r3, r4, r5]) + FzF zq [53, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_23 = true := by decide +kernel
  simp only [chkB53_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 24, r2, r3, r4, r5]) - hH (keyL [53, 24, r2, r3, r4, r5]) +
      hV (keyT [53, 24, r2, r3, r4, r5]) - hV (keyB [53, 24, r2, r3, r4, r5]) + FzF zq [53, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_24 :
    ∀ r2, r2 < 64 → allowed (code3 53 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 24, r2, r3, r4, r5]) - hH (keyL [53, 24, r2, r3, r4, r5]) +
      hV (keyT [53, 24, r2, r3, r4, r5]) - hV (keyB [53, 24, r2, r3, r4, r5]) + FzF zq [53, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_24 = true := by decide +kernel
  simp only [chkB53_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 25, r2, r3, r4, r5]) - hH (keyL [53, 25, r2, r3, r4, r5]) +
      hV (keyT [53, 25, r2, r3, r4, r5]) - hV (keyB [53, 25, r2, r3, r4, r5]) + FzF zq [53, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_25 :
    ∀ r2, r2 < 64 → allowed (code3 53 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 25, r2, r3, r4, r5]) - hH (keyL [53, 25, r2, r3, r4, r5]) +
      hV (keyT [53, 25, r2, r3, r4, r5]) - hV (keyB [53, 25, r2, r3, r4, r5]) + FzF zq [53, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_25 = true := by decide +kernel
  simp only [chkB53_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 26, r2, r3, r4, r5]) - hH (keyL [53, 26, r2, r3, r4, r5]) +
      hV (keyT [53, 26, r2, r3, r4, r5]) - hV (keyB [53, 26, r2, r3, r4, r5]) + FzF zq [53, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_26 :
    ∀ r2, r2 < 64 → allowed (code3 53 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 26, r2, r3, r4, r5]) - hH (keyL [53, 26, r2, r3, r4, r5]) +
      hV (keyT [53, 26, r2, r3, r4, r5]) - hV (keyB [53, 26, r2, r3, r4, r5]) + FzF zq [53, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_26 = true := by decide +kernel
  simp only [chkB53_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 27, r2, r3, r4, r5]) - hH (keyL [53, 27, r2, r3, r4, r5]) +
      hV (keyT [53, 27, r2, r3, r4, r5]) - hV (keyB [53, 27, r2, r3, r4, r5]) + FzF zq [53, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_27 :
    ∀ r2, r2 < 64 → allowed (code3 53 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 27, r2, r3, r4, r5]) - hH (keyL [53, 27, r2, r3, r4, r5]) +
      hV (keyT [53, 27, r2, r3, r4, r5]) - hV (keyB [53, 27, r2, r3, r4, r5]) + FzF zq [53, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_27 = true := by decide +kernel
  simp only [chkB53_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 28, r2, r3, r4, r5]) - hH (keyL [53, 28, r2, r3, r4, r5]) +
      hV (keyT [53, 28, r2, r3, r4, r5]) - hV (keyB [53, 28, r2, r3, r4, r5]) + FzF zq [53, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_28 :
    ∀ r2, r2 < 64 → allowed (code3 53 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 28, r2, r3, r4, r5]) - hH (keyL [53, 28, r2, r3, r4, r5]) +
      hV (keyT [53, 28, r2, r3, r4, r5]) - hV (keyB [53, 28, r2, r3, r4, r5]) + FzF zq [53, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_28 = true := by decide +kernel
  simp only [chkB53_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 29, r2, r3, r4, r5]) - hH (keyL [53, 29, r2, r3, r4, r5]) +
      hV (keyT [53, 29, r2, r3, r4, r5]) - hV (keyB [53, 29, r2, r3, r4, r5]) + FzF zq [53, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_29 :
    ∀ r2, r2 < 64 → allowed (code3 53 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 29, r2, r3, r4, r5]) - hH (keyL [53, 29, r2, r3, r4, r5]) +
      hV (keyT [53, 29, r2, r3, r4, r5]) - hV (keyB [53, 29, r2, r3, r4, r5]) + FzF zq [53, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_29 = true := by decide +kernel
  simp only [chkB53_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 30, r2, r3, r4, r5]) - hH (keyL [53, 30, r2, r3, r4, r5]) +
      hV (keyT [53, 30, r2, r3, r4, r5]) - hV (keyB [53, 30, r2, r3, r4, r5]) + FzF zq [53, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_30 :
    ∀ r2, r2 < 64 → allowed (code3 53 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 30, r2, r3, r4, r5]) - hH (keyL [53, 30, r2, r3, r4, r5]) +
      hV (keyT [53, 30, r2, r3, r4, r5]) - hV (keyB [53, 30, r2, r3, r4, r5]) + FzF zq [53, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_30 = true := by decide +kernel
  simp only [chkB53_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 31, r2, r3, r4, r5]) - hH (keyL [53, 31, r2, r3, r4, r5]) +
      hV (keyT [53, 31, r2, r3, r4, r5]) - hV (keyB [53, 31, r2, r3, r4, r5]) + FzF zq [53, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_31 :
    ∀ r2, r2 < 64 → allowed (code3 53 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 31, r2, r3, r4, r5]) - hH (keyL [53, 31, r2, r3, r4, r5]) +
      hV (keyT [53, 31, r2, r3, r4, r5]) - hV (keyB [53, 31, r2, r3, r4, r5]) + FzF zq [53, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_31 = true := by decide +kernel
  simp only [chkB53_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 32, r2, r3, r4, r5]) - hH (keyL [53, 32, r2, r3, r4, r5]) +
      hV (keyT [53, 32, r2, r3, r4, r5]) - hV (keyB [53, 32, r2, r3, r4, r5]) + FzF zq [53, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_32 :
    ∀ r2, r2 < 64 → allowed (code3 53 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 32, r2, r3, r4, r5]) - hH (keyL [53, 32, r2, r3, r4, r5]) +
      hV (keyT [53, 32, r2, r3, r4, r5]) - hV (keyB [53, 32, r2, r3, r4, r5]) + FzF zq [53, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_32 = true := by decide +kernel
  simp only [chkB53_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 33, r2, r3, r4, r5]) - hH (keyL [53, 33, r2, r3, r4, r5]) +
      hV (keyT [53, 33, r2, r3, r4, r5]) - hV (keyB [53, 33, r2, r3, r4, r5]) + FzF zq [53, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_33 :
    ∀ r2, r2 < 64 → allowed (code3 53 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 33, r2, r3, r4, r5]) - hH (keyL [53, 33, r2, r3, r4, r5]) +
      hV (keyT [53, 33, r2, r3, r4, r5]) - hV (keyB [53, 33, r2, r3, r4, r5]) + FzF zq [53, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_33 = true := by decide +kernel
  simp only [chkB53_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 34, r2, r3, r4, r5]) - hH (keyL [53, 34, r2, r3, r4, r5]) +
      hV (keyT [53, 34, r2, r3, r4, r5]) - hV (keyB [53, 34, r2, r3, r4, r5]) + FzF zq [53, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_34 :
    ∀ r2, r2 < 64 → allowed (code3 53 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 34, r2, r3, r4, r5]) - hH (keyL [53, 34, r2, r3, r4, r5]) +
      hV (keyT [53, 34, r2, r3, r4, r5]) - hV (keyB [53, 34, r2, r3, r4, r5]) + FzF zq [53, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_34 = true := by decide +kernel
  simp only [chkB53_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 35, r2, r3, r4, r5]) - hH (keyL [53, 35, r2, r3, r4, r5]) +
      hV (keyT [53, 35, r2, r3, r4, r5]) - hV (keyB [53, 35, r2, r3, r4, r5]) + FzF zq [53, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_35 :
    ∀ r2, r2 < 64 → allowed (code3 53 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 35, r2, r3, r4, r5]) - hH (keyL [53, 35, r2, r3, r4, r5]) +
      hV (keyT [53, 35, r2, r3, r4, r5]) - hV (keyB [53, 35, r2, r3, r4, r5]) + FzF zq [53, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_35 = true := by decide +kernel
  simp only [chkB53_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 36, r2, r3, r4, r5]) - hH (keyL [53, 36, r2, r3, r4, r5]) +
      hV (keyT [53, 36, r2, r3, r4, r5]) - hV (keyB [53, 36, r2, r3, r4, r5]) + FzF zq [53, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_36 :
    ∀ r2, r2 < 64 → allowed (code3 53 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 36, r2, r3, r4, r5]) - hH (keyL [53, 36, r2, r3, r4, r5]) +
      hV (keyT [53, 36, r2, r3, r4, r5]) - hV (keyB [53, 36, r2, r3, r4, r5]) + FzF zq [53, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_36 = true := by decide +kernel
  simp only [chkB53_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 37, r2, r3, r4, r5]) - hH (keyL [53, 37, r2, r3, r4, r5]) +
      hV (keyT [53, 37, r2, r3, r4, r5]) - hV (keyB [53, 37, r2, r3, r4, r5]) + FzF zq [53, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_37 :
    ∀ r2, r2 < 64 → allowed (code3 53 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 37, r2, r3, r4, r5]) - hH (keyL [53, 37, r2, r3, r4, r5]) +
      hV (keyT [53, 37, r2, r3, r4, r5]) - hV (keyB [53, 37, r2, r3, r4, r5]) + FzF zq [53, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_37 = true := by decide +kernel
  simp only [chkB53_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 38, r2, r3, r4, r5]) - hH (keyL [53, 38, r2, r3, r4, r5]) +
      hV (keyT [53, 38, r2, r3, r4, r5]) - hV (keyB [53, 38, r2, r3, r4, r5]) + FzF zq [53, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_38 :
    ∀ r2, r2 < 64 → allowed (code3 53 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 38, r2, r3, r4, r5]) - hH (keyL [53, 38, r2, r3, r4, r5]) +
      hV (keyT [53, 38, r2, r3, r4, r5]) - hV (keyB [53, 38, r2, r3, r4, r5]) + FzF zq [53, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_38 = true := by decide +kernel
  simp only [chkB53_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 39, r2, r3, r4, r5]) - hH (keyL [53, 39, r2, r3, r4, r5]) +
      hV (keyT [53, 39, r2, r3, r4, r5]) - hV (keyB [53, 39, r2, r3, r4, r5]) + FzF zq [53, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_39 :
    ∀ r2, r2 < 64 → allowed (code3 53 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 39, r2, r3, r4, r5]) - hH (keyL [53, 39, r2, r3, r4, r5]) +
      hV (keyT [53, 39, r2, r3, r4, r5]) - hV (keyB [53, 39, r2, r3, r4, r5]) + FzF zq [53, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_39 = true := by decide +kernel
  simp only [chkB53_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 40, r2, r3, r4, r5]) - hH (keyL [53, 40, r2, r3, r4, r5]) +
      hV (keyT [53, 40, r2, r3, r4, r5]) - hV (keyB [53, 40, r2, r3, r4, r5]) + FzF zq [53, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_40 :
    ∀ r2, r2 < 64 → allowed (code3 53 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 40, r2, r3, r4, r5]) - hH (keyL [53, 40, r2, r3, r4, r5]) +
      hV (keyT [53, 40, r2, r3, r4, r5]) - hV (keyB [53, 40, r2, r3, r4, r5]) + FzF zq [53, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_40 = true := by decide +kernel
  simp only [chkB53_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 41, r2, r3, r4, r5]) - hH (keyL [53, 41, r2, r3, r4, r5]) +
      hV (keyT [53, 41, r2, r3, r4, r5]) - hV (keyB [53, 41, r2, r3, r4, r5]) + FzF zq [53, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_41 :
    ∀ r2, r2 < 64 → allowed (code3 53 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 41, r2, r3, r4, r5]) - hH (keyL [53, 41, r2, r3, r4, r5]) +
      hV (keyT [53, 41, r2, r3, r4, r5]) - hV (keyB [53, 41, r2, r3, r4, r5]) + FzF zq [53, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_41 = true := by decide +kernel
  simp only [chkB53_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 42, r2, r3, r4, r5]) - hH (keyL [53, 42, r2, r3, r4, r5]) +
      hV (keyT [53, 42, r2, r3, r4, r5]) - hV (keyB [53, 42, r2, r3, r4, r5]) + FzF zq [53, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_42 :
    ∀ r2, r2 < 64 → allowed (code3 53 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 42, r2, r3, r4, r5]) - hH (keyL [53, 42, r2, r3, r4, r5]) +
      hV (keyT [53, 42, r2, r3, r4, r5]) - hV (keyB [53, 42, r2, r3, r4, r5]) + FzF zq [53, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_42 = true := by decide +kernel
  simp only [chkB53_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 43, r2, r3, r4, r5]) - hH (keyL [53, 43, r2, r3, r4, r5]) +
      hV (keyT [53, 43, r2, r3, r4, r5]) - hV (keyB [53, 43, r2, r3, r4, r5]) + FzF zq [53, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_43 :
    ∀ r2, r2 < 64 → allowed (code3 53 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 43, r2, r3, r4, r5]) - hH (keyL [53, 43, r2, r3, r4, r5]) +
      hV (keyT [53, 43, r2, r3, r4, r5]) - hV (keyB [53, 43, r2, r3, r4, r5]) + FzF zq [53, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_43 = true := by decide +kernel
  simp only [chkB53_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 44, r2, r3, r4, r5]) - hH (keyL [53, 44, r2, r3, r4, r5]) +
      hV (keyT [53, 44, r2, r3, r4, r5]) - hV (keyB [53, 44, r2, r3, r4, r5]) + FzF zq [53, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_44 :
    ∀ r2, r2 < 64 → allowed (code3 53 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 44, r2, r3, r4, r5]) - hH (keyL [53, 44, r2, r3, r4, r5]) +
      hV (keyT [53, 44, r2, r3, r4, r5]) - hV (keyB [53, 44, r2, r3, r4, r5]) + FzF zq [53, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_44 = true := by decide +kernel
  simp only [chkB53_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 45, r2, r3, r4, r5]) - hH (keyL [53, 45, r2, r3, r4, r5]) +
      hV (keyT [53, 45, r2, r3, r4, r5]) - hV (keyB [53, 45, r2, r3, r4, r5]) + FzF zq [53, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_45 :
    ∀ r2, r2 < 64 → allowed (code3 53 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 45, r2, r3, r4, r5]) - hH (keyL [53, 45, r2, r3, r4, r5]) +
      hV (keyT [53, 45, r2, r3, r4, r5]) - hV (keyB [53, 45, r2, r3, r4, r5]) + FzF zq [53, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_45 = true := by decide +kernel
  simp only [chkB53_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 46, r2, r3, r4, r5]) - hH (keyL [53, 46, r2, r3, r4, r5]) +
      hV (keyT [53, 46, r2, r3, r4, r5]) - hV (keyB [53, 46, r2, r3, r4, r5]) + FzF zq [53, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_46 :
    ∀ r2, r2 < 64 → allowed (code3 53 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 46, r2, r3, r4, r5]) - hH (keyL [53, 46, r2, r3, r4, r5]) +
      hV (keyT [53, 46, r2, r3, r4, r5]) - hV (keyB [53, 46, r2, r3, r4, r5]) + FzF zq [53, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_46 = true := by decide +kernel
  simp only [chkB53_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 47, r2, r3, r4, r5]) - hH (keyL [53, 47, r2, r3, r4, r5]) +
      hV (keyT [53, 47, r2, r3, r4, r5]) - hV (keyB [53, 47, r2, r3, r4, r5]) + FzF zq [53, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_47 :
    ∀ r2, r2 < 64 → allowed (code3 53 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 47, r2, r3, r4, r5]) - hH (keyL [53, 47, r2, r3, r4, r5]) +
      hV (keyT [53, 47, r2, r3, r4, r5]) - hV (keyB [53, 47, r2, r3, r4, r5]) + FzF zq [53, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_47 = true := by decide +kernel
  simp only [chkB53_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 48, r2, r3, r4, r5]) - hH (keyL [53, 48, r2, r3, r4, r5]) +
      hV (keyT [53, 48, r2, r3, r4, r5]) - hV (keyB [53, 48, r2, r3, r4, r5]) + FzF zq [53, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_48 :
    ∀ r2, r2 < 64 → allowed (code3 53 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 48, r2, r3, r4, r5]) - hH (keyL [53, 48, r2, r3, r4, r5]) +
      hV (keyT [53, 48, r2, r3, r4, r5]) - hV (keyB [53, 48, r2, r3, r4, r5]) + FzF zq [53, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_48 = true := by decide +kernel
  simp only [chkB53_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 49, r2, r3, r4, r5]) - hH (keyL [53, 49, r2, r3, r4, r5]) +
      hV (keyT [53, 49, r2, r3, r4, r5]) - hV (keyB [53, 49, r2, r3, r4, r5]) + FzF zq [53, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_49 :
    ∀ r2, r2 < 64 → allowed (code3 53 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 49, r2, r3, r4, r5]) - hH (keyL [53, 49, r2, r3, r4, r5]) +
      hV (keyT [53, 49, r2, r3, r4, r5]) - hV (keyB [53, 49, r2, r3, r4, r5]) + FzF zq [53, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_49 = true := by decide +kernel
  simp only [chkB53_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 50, r2, r3, r4, r5]) - hH (keyL [53, 50, r2, r3, r4, r5]) +
      hV (keyT [53, 50, r2, r3, r4, r5]) - hV (keyB [53, 50, r2, r3, r4, r5]) + FzF zq [53, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_50 :
    ∀ r2, r2 < 64 → allowed (code3 53 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 50, r2, r3, r4, r5]) - hH (keyL [53, 50, r2, r3, r4, r5]) +
      hV (keyT [53, 50, r2, r3, r4, r5]) - hV (keyB [53, 50, r2, r3, r4, r5]) + FzF zq [53, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_50 = true := by decide +kernel
  simp only [chkB53_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 51, r2, r3, r4, r5]) - hH (keyL [53, 51, r2, r3, r4, r5]) +
      hV (keyT [53, 51, r2, r3, r4, r5]) - hV (keyB [53, 51, r2, r3, r4, r5]) + FzF zq [53, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_51 :
    ∀ r2, r2 < 64 → allowed (code3 53 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 51, r2, r3, r4, r5]) - hH (keyL [53, 51, r2, r3, r4, r5]) +
      hV (keyT [53, 51, r2, r3, r4, r5]) - hV (keyB [53, 51, r2, r3, r4, r5]) + FzF zq [53, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_51 = true := by decide +kernel
  simp only [chkB53_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 52, r2, r3, r4, r5]) - hH (keyL [53, 52, r2, r3, r4, r5]) +
      hV (keyT [53, 52, r2, r3, r4, r5]) - hV (keyB [53, 52, r2, r3, r4, r5]) + FzF zq [53, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_52 :
    ∀ r2, r2 < 64 → allowed (code3 53 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 52, r2, r3, r4, r5]) - hH (keyL [53, 52, r2, r3, r4, r5]) +
      hV (keyT [53, 52, r2, r3, r4, r5]) - hV (keyB [53, 52, r2, r3, r4, r5]) + FzF zq [53, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_52 = true := by decide +kernel
  simp only [chkB53_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 53, r2, r3, r4, r5]) - hH (keyL [53, 53, r2, r3, r4, r5]) +
      hV (keyT [53, 53, r2, r3, r4, r5]) - hV (keyB [53, 53, r2, r3, r4, r5]) + FzF zq [53, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_53 :
    ∀ r2, r2 < 64 → allowed (code3 53 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 53, r2, r3, r4, r5]) - hH (keyL [53, 53, r2, r3, r4, r5]) +
      hV (keyT [53, 53, r2, r3, r4, r5]) - hV (keyB [53, 53, r2, r3, r4, r5]) + FzF zq [53, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_53 = true := by decide +kernel
  simp only [chkB53_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 54, r2, r3, r4, r5]) - hH (keyL [53, 54, r2, r3, r4, r5]) +
      hV (keyT [53, 54, r2, r3, r4, r5]) - hV (keyB [53, 54, r2, r3, r4, r5]) + FzF zq [53, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_54 :
    ∀ r2, r2 < 64 → allowed (code3 53 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 54, r2, r3, r4, r5]) - hH (keyL [53, 54, r2, r3, r4, r5]) +
      hV (keyT [53, 54, r2, r3, r4, r5]) - hV (keyB [53, 54, r2, r3, r4, r5]) + FzF zq [53, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_54 = true := by decide +kernel
  simp only [chkB53_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 55, r2, r3, r4, r5]) - hH (keyL [53, 55, r2, r3, r4, r5]) +
      hV (keyT [53, 55, r2, r3, r4, r5]) - hV (keyB [53, 55, r2, r3, r4, r5]) + FzF zq [53, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_55 :
    ∀ r2, r2 < 64 → allowed (code3 53 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 55, r2, r3, r4, r5]) - hH (keyL [53, 55, r2, r3, r4, r5]) +
      hV (keyT [53, 55, r2, r3, r4, r5]) - hV (keyB [53, 55, r2, r3, r4, r5]) + FzF zq [53, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_55 = true := by decide +kernel
  simp only [chkB53_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 56, r2, r3, r4, r5]) - hH (keyL [53, 56, r2, r3, r4, r5]) +
      hV (keyT [53, 56, r2, r3, r4, r5]) - hV (keyB [53, 56, r2, r3, r4, r5]) + FzF zq [53, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_56 :
    ∀ r2, r2 < 64 → allowed (code3 53 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 56, r2, r3, r4, r5]) - hH (keyL [53, 56, r2, r3, r4, r5]) +
      hV (keyT [53, 56, r2, r3, r4, r5]) - hV (keyB [53, 56, r2, r3, r4, r5]) + FzF zq [53, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_56 = true := by decide +kernel
  simp only [chkB53_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 57, r2, r3, r4, r5]) - hH (keyL [53, 57, r2, r3, r4, r5]) +
      hV (keyT [53, 57, r2, r3, r4, r5]) - hV (keyB [53, 57, r2, r3, r4, r5]) + FzF zq [53, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_57 :
    ∀ r2, r2 < 64 → allowed (code3 53 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 57, r2, r3, r4, r5]) - hH (keyL [53, 57, r2, r3, r4, r5]) +
      hV (keyT [53, 57, r2, r3, r4, r5]) - hV (keyB [53, 57, r2, r3, r4, r5]) + FzF zq [53, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_57 = true := by decide +kernel
  simp only [chkB53_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 58, r2, r3, r4, r5]) - hH (keyL [53, 58, r2, r3, r4, r5]) +
      hV (keyT [53, 58, r2, r3, r4, r5]) - hV (keyB [53, 58, r2, r3, r4, r5]) + FzF zq [53, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_58 :
    ∀ r2, r2 < 64 → allowed (code3 53 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 58, r2, r3, r4, r5]) - hH (keyL [53, 58, r2, r3, r4, r5]) +
      hV (keyT [53, 58, r2, r3, r4, r5]) - hV (keyB [53, 58, r2, r3, r4, r5]) + FzF zq [53, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_58 = true := by decide +kernel
  simp only [chkB53_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 59, r2, r3, r4, r5]) - hH (keyL [53, 59, r2, r3, r4, r5]) +
      hV (keyT [53, 59, r2, r3, r4, r5]) - hV (keyB [53, 59, r2, r3, r4, r5]) + FzF zq [53, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_59 :
    ∀ r2, r2 < 64 → allowed (code3 53 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 59, r2, r3, r4, r5]) - hH (keyL [53, 59, r2, r3, r4, r5]) +
      hV (keyT [53, 59, r2, r3, r4, r5]) - hV (keyB [53, 59, r2, r3, r4, r5]) + FzF zq [53, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_59 = true := by decide +kernel
  simp only [chkB53_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 60, r2, r3, r4, r5]) - hH (keyL [53, 60, r2, r3, r4, r5]) +
      hV (keyT [53, 60, r2, r3, r4, r5]) - hV (keyB [53, 60, r2, r3, r4, r5]) + FzF zq [53, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_60 :
    ∀ r2, r2 < 64 → allowed (code3 53 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 60, r2, r3, r4, r5]) - hH (keyL [53, 60, r2, r3, r4, r5]) +
      hV (keyT [53, 60, r2, r3, r4, r5]) - hV (keyB [53, 60, r2, r3, r4, r5]) + FzF zq [53, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_60 = true := by decide +kernel
  simp only [chkB53_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 61, r2, r3, r4, r5]) - hH (keyL [53, 61, r2, r3, r4, r5]) +
      hV (keyT [53, 61, r2, r3, r4, r5]) - hV (keyB [53, 61, r2, r3, r4, r5]) + FzF zq [53, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_61 :
    ∀ r2, r2 < 64 → allowed (code3 53 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 61, r2, r3, r4, r5]) - hH (keyL [53, 61, r2, r3, r4, r5]) +
      hV (keyT [53, 61, r2, r3, r4, r5]) - hV (keyB [53, 61, r2, r3, r4, r5]) + FzF zq [53, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_61 = true := by decide +kernel
  simp only [chkB53_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 62, r2, r3, r4, r5]) - hH (keyL [53, 62, r2, r3, r4, r5]) +
      hV (keyT [53, 62, r2, r3, r4, r5]) - hV (keyB [53, 62, r2, r3, r4, r5]) + FzF zq [53, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_62 :
    ∀ r2, r2 < 64 → allowed (code3 53 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 62, r2, r3, r4, r5]) - hH (keyL [53, 62, r2, r3, r4, r5]) +
      hV (keyT [53, 62, r2, r3, r4, r5]) - hV (keyB [53, 62, r2, r3, r4, r5]) + FzF zq [53, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_62 = true := by decide +kernel
  simp only [chkB53_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB53_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 53 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [53, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 63, r2, r3, r4, r5]) - hH (keyL [53, 63, r2, r3, r4, r5]) +
      hV (keyT [53, 63, r2, r3, r4, r5]) - hV (keyB [53, 63, r2, r3, r4, r5]) + FzF zq [53, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk53_63 :
    ∀ r2, r2 < 64 → allowed (code3 53 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, 63, r2, r3, r4, r5]) - hH (keyL [53, 63, r2, r3, r4, r5]) +
      hV (keyT [53, 63, r2, r3, r4, r5]) - hV (keyB [53, 63, r2, r3, r4, r5]) + FzF zq [53, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB53_63 = true := by decide +kernel
  simp only [chkB53_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 53 satisfies the certificate inequality. -/
theorem chk53 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 53 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [53, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [53, r1, r2, r3, r4, r5]) - hH (keyL [53, r1, r2, r3, r4, r5]) +
      hV (keyT [53, r1, r2, r3, r4, r5]) - hV (keyB [53, r1, r2, r3, r4, r5]) + FzF zq [53, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk53_0
  · exact chk53_1
  · exact chk53_2
  · exact chk53_3
  · exact chk53_4
  · exact chk53_5
  · exact chk53_6
  · exact chk53_7
  · exact chk53_8
  · exact chk53_9
  · exact chk53_10
  · exact chk53_11
  · exact chk53_12
  · exact chk53_13
  · exact chk53_14
  · exact chk53_15
  · exact chk53_16
  · exact chk53_17
  · exact chk53_18
  · exact chk53_19
  · exact chk53_20
  · exact chk53_21
  · exact chk53_22
  · exact chk53_23
  · exact chk53_24
  · exact chk53_25
  · exact chk53_26
  · exact chk53_27
  · exact chk53_28
  · exact chk53_29
  · exact chk53_30
  · exact chk53_31
  · exact chk53_32
  · exact chk53_33
  · exact chk53_34
  · exact chk53_35
  · exact chk53_36
  · exact chk53_37
  · exact chk53_38
  · exact chk53_39
  · exact chk53_40
  · exact chk53_41
  · exact chk53_42
  · exact chk53_43
  · exact chk53_44
  · exact chk53_45
  · exact chk53_46
  · exact chk53_47
  · exact chk53_48
  · exact chk53_49
  · exact chk53_50
  · exact chk53_51
  · exact chk53_52
  · exact chk53_53
  · exact chk53_54
  · exact chk53_55
  · exact chk53_56
  · exact chk53_57
  · exact chk53_58
  · exact chk53_59
  · exact chk53_60
  · exact chk53_61
  · exact chk53_62
  · exact chk53_63

end ThinCoupled.Proto6
