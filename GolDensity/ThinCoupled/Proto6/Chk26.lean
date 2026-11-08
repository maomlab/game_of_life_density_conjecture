import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB26_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 0, r2, r3, r4, r5]) - hH (keyL [26, 0, r2, r3, r4, r5]) +
      hV (keyT [26, 0, r2, r3, r4, r5]) - hV (keyB [26, 0, r2, r3, r4, r5]) + FzF zq [26, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_0 :
    ∀ r2, r2 < 64 → allowed (code3 26 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 0, r2, r3, r4, r5]) - hH (keyL [26, 0, r2, r3, r4, r5]) +
      hV (keyT [26, 0, r2, r3, r4, r5]) - hV (keyB [26, 0, r2, r3, r4, r5]) + FzF zq [26, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_0 = true := by decide +kernel
  simp only [chkB26_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 1, r2, r3, r4, r5]) - hH (keyL [26, 1, r2, r3, r4, r5]) +
      hV (keyT [26, 1, r2, r3, r4, r5]) - hV (keyB [26, 1, r2, r3, r4, r5]) + FzF zq [26, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_1 :
    ∀ r2, r2 < 64 → allowed (code3 26 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 1, r2, r3, r4, r5]) - hH (keyL [26, 1, r2, r3, r4, r5]) +
      hV (keyT [26, 1, r2, r3, r4, r5]) - hV (keyB [26, 1, r2, r3, r4, r5]) + FzF zq [26, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_1 = true := by decide +kernel
  simp only [chkB26_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 2, r2, r3, r4, r5]) - hH (keyL [26, 2, r2, r3, r4, r5]) +
      hV (keyT [26, 2, r2, r3, r4, r5]) - hV (keyB [26, 2, r2, r3, r4, r5]) + FzF zq [26, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_2 :
    ∀ r2, r2 < 64 → allowed (code3 26 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 2, r2, r3, r4, r5]) - hH (keyL [26, 2, r2, r3, r4, r5]) +
      hV (keyT [26, 2, r2, r3, r4, r5]) - hV (keyB [26, 2, r2, r3, r4, r5]) + FzF zq [26, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_2 = true := by decide +kernel
  simp only [chkB26_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 3, r2, r3, r4, r5]) - hH (keyL [26, 3, r2, r3, r4, r5]) +
      hV (keyT [26, 3, r2, r3, r4, r5]) - hV (keyB [26, 3, r2, r3, r4, r5]) + FzF zq [26, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_3 :
    ∀ r2, r2 < 64 → allowed (code3 26 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 3, r2, r3, r4, r5]) - hH (keyL [26, 3, r2, r3, r4, r5]) +
      hV (keyT [26, 3, r2, r3, r4, r5]) - hV (keyB [26, 3, r2, r3, r4, r5]) + FzF zq [26, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_3 = true := by decide +kernel
  simp only [chkB26_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 4, r2, r3, r4, r5]) - hH (keyL [26, 4, r2, r3, r4, r5]) +
      hV (keyT [26, 4, r2, r3, r4, r5]) - hV (keyB [26, 4, r2, r3, r4, r5]) + FzF zq [26, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_4 :
    ∀ r2, r2 < 64 → allowed (code3 26 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 4, r2, r3, r4, r5]) - hH (keyL [26, 4, r2, r3, r4, r5]) +
      hV (keyT [26, 4, r2, r3, r4, r5]) - hV (keyB [26, 4, r2, r3, r4, r5]) + FzF zq [26, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_4 = true := by decide +kernel
  simp only [chkB26_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 5, r2, r3, r4, r5]) - hH (keyL [26, 5, r2, r3, r4, r5]) +
      hV (keyT [26, 5, r2, r3, r4, r5]) - hV (keyB [26, 5, r2, r3, r4, r5]) + FzF zq [26, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_5 :
    ∀ r2, r2 < 64 → allowed (code3 26 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 5, r2, r3, r4, r5]) - hH (keyL [26, 5, r2, r3, r4, r5]) +
      hV (keyT [26, 5, r2, r3, r4, r5]) - hV (keyB [26, 5, r2, r3, r4, r5]) + FzF zq [26, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_5 = true := by decide +kernel
  simp only [chkB26_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 6, r2, r3, r4, r5]) - hH (keyL [26, 6, r2, r3, r4, r5]) +
      hV (keyT [26, 6, r2, r3, r4, r5]) - hV (keyB [26, 6, r2, r3, r4, r5]) + FzF zq [26, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_6 :
    ∀ r2, r2 < 64 → allowed (code3 26 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 6, r2, r3, r4, r5]) - hH (keyL [26, 6, r2, r3, r4, r5]) +
      hV (keyT [26, 6, r2, r3, r4, r5]) - hV (keyB [26, 6, r2, r3, r4, r5]) + FzF zq [26, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_6 = true := by decide +kernel
  simp only [chkB26_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 7, r2, r3, r4, r5]) - hH (keyL [26, 7, r2, r3, r4, r5]) +
      hV (keyT [26, 7, r2, r3, r4, r5]) - hV (keyB [26, 7, r2, r3, r4, r5]) + FzF zq [26, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_7 :
    ∀ r2, r2 < 64 → allowed (code3 26 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 7, r2, r3, r4, r5]) - hH (keyL [26, 7, r2, r3, r4, r5]) +
      hV (keyT [26, 7, r2, r3, r4, r5]) - hV (keyB [26, 7, r2, r3, r4, r5]) + FzF zq [26, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_7 = true := by decide +kernel
  simp only [chkB26_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 8, r2, r3, r4, r5]) - hH (keyL [26, 8, r2, r3, r4, r5]) +
      hV (keyT [26, 8, r2, r3, r4, r5]) - hV (keyB [26, 8, r2, r3, r4, r5]) + FzF zq [26, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_8 :
    ∀ r2, r2 < 64 → allowed (code3 26 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 8, r2, r3, r4, r5]) - hH (keyL [26, 8, r2, r3, r4, r5]) +
      hV (keyT [26, 8, r2, r3, r4, r5]) - hV (keyB [26, 8, r2, r3, r4, r5]) + FzF zq [26, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_8 = true := by decide +kernel
  simp only [chkB26_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 9, r2, r3, r4, r5]) - hH (keyL [26, 9, r2, r3, r4, r5]) +
      hV (keyT [26, 9, r2, r3, r4, r5]) - hV (keyB [26, 9, r2, r3, r4, r5]) + FzF zq [26, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_9 :
    ∀ r2, r2 < 64 → allowed (code3 26 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 9, r2, r3, r4, r5]) - hH (keyL [26, 9, r2, r3, r4, r5]) +
      hV (keyT [26, 9, r2, r3, r4, r5]) - hV (keyB [26, 9, r2, r3, r4, r5]) + FzF zq [26, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_9 = true := by decide +kernel
  simp only [chkB26_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 10, r2, r3, r4, r5]) - hH (keyL [26, 10, r2, r3, r4, r5]) +
      hV (keyT [26, 10, r2, r3, r4, r5]) - hV (keyB [26, 10, r2, r3, r4, r5]) + FzF zq [26, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_10 :
    ∀ r2, r2 < 64 → allowed (code3 26 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 10, r2, r3, r4, r5]) - hH (keyL [26, 10, r2, r3, r4, r5]) +
      hV (keyT [26, 10, r2, r3, r4, r5]) - hV (keyB [26, 10, r2, r3, r4, r5]) + FzF zq [26, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_10 = true := by decide +kernel
  simp only [chkB26_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 11, r2, r3, r4, r5]) - hH (keyL [26, 11, r2, r3, r4, r5]) +
      hV (keyT [26, 11, r2, r3, r4, r5]) - hV (keyB [26, 11, r2, r3, r4, r5]) + FzF zq [26, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_11 :
    ∀ r2, r2 < 64 → allowed (code3 26 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 11, r2, r3, r4, r5]) - hH (keyL [26, 11, r2, r3, r4, r5]) +
      hV (keyT [26, 11, r2, r3, r4, r5]) - hV (keyB [26, 11, r2, r3, r4, r5]) + FzF zq [26, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_11 = true := by decide +kernel
  simp only [chkB26_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 12, r2, r3, r4, r5]) - hH (keyL [26, 12, r2, r3, r4, r5]) +
      hV (keyT [26, 12, r2, r3, r4, r5]) - hV (keyB [26, 12, r2, r3, r4, r5]) + FzF zq [26, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_12 :
    ∀ r2, r2 < 64 → allowed (code3 26 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 12, r2, r3, r4, r5]) - hH (keyL [26, 12, r2, r3, r4, r5]) +
      hV (keyT [26, 12, r2, r3, r4, r5]) - hV (keyB [26, 12, r2, r3, r4, r5]) + FzF zq [26, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_12 = true := by decide +kernel
  simp only [chkB26_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 13, r2, r3, r4, r5]) - hH (keyL [26, 13, r2, r3, r4, r5]) +
      hV (keyT [26, 13, r2, r3, r4, r5]) - hV (keyB [26, 13, r2, r3, r4, r5]) + FzF zq [26, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_13 :
    ∀ r2, r2 < 64 → allowed (code3 26 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 13, r2, r3, r4, r5]) - hH (keyL [26, 13, r2, r3, r4, r5]) +
      hV (keyT [26, 13, r2, r3, r4, r5]) - hV (keyB [26, 13, r2, r3, r4, r5]) + FzF zq [26, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_13 = true := by decide +kernel
  simp only [chkB26_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 14, r2, r3, r4, r5]) - hH (keyL [26, 14, r2, r3, r4, r5]) +
      hV (keyT [26, 14, r2, r3, r4, r5]) - hV (keyB [26, 14, r2, r3, r4, r5]) + FzF zq [26, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_14 :
    ∀ r2, r2 < 64 → allowed (code3 26 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 14, r2, r3, r4, r5]) - hH (keyL [26, 14, r2, r3, r4, r5]) +
      hV (keyT [26, 14, r2, r3, r4, r5]) - hV (keyB [26, 14, r2, r3, r4, r5]) + FzF zq [26, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_14 = true := by decide +kernel
  simp only [chkB26_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 15, r2, r3, r4, r5]) - hH (keyL [26, 15, r2, r3, r4, r5]) +
      hV (keyT [26, 15, r2, r3, r4, r5]) - hV (keyB [26, 15, r2, r3, r4, r5]) + FzF zq [26, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_15 :
    ∀ r2, r2 < 64 → allowed (code3 26 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 15, r2, r3, r4, r5]) - hH (keyL [26, 15, r2, r3, r4, r5]) +
      hV (keyT [26, 15, r2, r3, r4, r5]) - hV (keyB [26, 15, r2, r3, r4, r5]) + FzF zq [26, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_15 = true := by decide +kernel
  simp only [chkB26_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 16, r2, r3, r4, r5]) - hH (keyL [26, 16, r2, r3, r4, r5]) +
      hV (keyT [26, 16, r2, r3, r4, r5]) - hV (keyB [26, 16, r2, r3, r4, r5]) + FzF zq [26, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_16 :
    ∀ r2, r2 < 64 → allowed (code3 26 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 16, r2, r3, r4, r5]) - hH (keyL [26, 16, r2, r3, r4, r5]) +
      hV (keyT [26, 16, r2, r3, r4, r5]) - hV (keyB [26, 16, r2, r3, r4, r5]) + FzF zq [26, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_16 = true := by decide +kernel
  simp only [chkB26_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 17, r2, r3, r4, r5]) - hH (keyL [26, 17, r2, r3, r4, r5]) +
      hV (keyT [26, 17, r2, r3, r4, r5]) - hV (keyB [26, 17, r2, r3, r4, r5]) + FzF zq [26, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_17 :
    ∀ r2, r2 < 64 → allowed (code3 26 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 17, r2, r3, r4, r5]) - hH (keyL [26, 17, r2, r3, r4, r5]) +
      hV (keyT [26, 17, r2, r3, r4, r5]) - hV (keyB [26, 17, r2, r3, r4, r5]) + FzF zq [26, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_17 = true := by decide +kernel
  simp only [chkB26_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 18, r2, r3, r4, r5]) - hH (keyL [26, 18, r2, r3, r4, r5]) +
      hV (keyT [26, 18, r2, r3, r4, r5]) - hV (keyB [26, 18, r2, r3, r4, r5]) + FzF zq [26, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_18 :
    ∀ r2, r2 < 64 → allowed (code3 26 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 18, r2, r3, r4, r5]) - hH (keyL [26, 18, r2, r3, r4, r5]) +
      hV (keyT [26, 18, r2, r3, r4, r5]) - hV (keyB [26, 18, r2, r3, r4, r5]) + FzF zq [26, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_18 = true := by decide +kernel
  simp only [chkB26_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 19, r2, r3, r4, r5]) - hH (keyL [26, 19, r2, r3, r4, r5]) +
      hV (keyT [26, 19, r2, r3, r4, r5]) - hV (keyB [26, 19, r2, r3, r4, r5]) + FzF zq [26, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_19 :
    ∀ r2, r2 < 64 → allowed (code3 26 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 19, r2, r3, r4, r5]) - hH (keyL [26, 19, r2, r3, r4, r5]) +
      hV (keyT [26, 19, r2, r3, r4, r5]) - hV (keyB [26, 19, r2, r3, r4, r5]) + FzF zq [26, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_19 = true := by decide +kernel
  simp only [chkB26_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 20, r2, r3, r4, r5]) - hH (keyL [26, 20, r2, r3, r4, r5]) +
      hV (keyT [26, 20, r2, r3, r4, r5]) - hV (keyB [26, 20, r2, r3, r4, r5]) + FzF zq [26, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_20 :
    ∀ r2, r2 < 64 → allowed (code3 26 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 20, r2, r3, r4, r5]) - hH (keyL [26, 20, r2, r3, r4, r5]) +
      hV (keyT [26, 20, r2, r3, r4, r5]) - hV (keyB [26, 20, r2, r3, r4, r5]) + FzF zq [26, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_20 = true := by decide +kernel
  simp only [chkB26_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 21, r2, r3, r4, r5]) - hH (keyL [26, 21, r2, r3, r4, r5]) +
      hV (keyT [26, 21, r2, r3, r4, r5]) - hV (keyB [26, 21, r2, r3, r4, r5]) + FzF zq [26, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_21 :
    ∀ r2, r2 < 64 → allowed (code3 26 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 21, r2, r3, r4, r5]) - hH (keyL [26, 21, r2, r3, r4, r5]) +
      hV (keyT [26, 21, r2, r3, r4, r5]) - hV (keyB [26, 21, r2, r3, r4, r5]) + FzF zq [26, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_21 = true := by decide +kernel
  simp only [chkB26_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 22, r2, r3, r4, r5]) - hH (keyL [26, 22, r2, r3, r4, r5]) +
      hV (keyT [26, 22, r2, r3, r4, r5]) - hV (keyB [26, 22, r2, r3, r4, r5]) + FzF zq [26, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_22 :
    ∀ r2, r2 < 64 → allowed (code3 26 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 22, r2, r3, r4, r5]) - hH (keyL [26, 22, r2, r3, r4, r5]) +
      hV (keyT [26, 22, r2, r3, r4, r5]) - hV (keyB [26, 22, r2, r3, r4, r5]) + FzF zq [26, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_22 = true := by decide +kernel
  simp only [chkB26_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 23, r2, r3, r4, r5]) - hH (keyL [26, 23, r2, r3, r4, r5]) +
      hV (keyT [26, 23, r2, r3, r4, r5]) - hV (keyB [26, 23, r2, r3, r4, r5]) + FzF zq [26, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_23 :
    ∀ r2, r2 < 64 → allowed (code3 26 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 23, r2, r3, r4, r5]) - hH (keyL [26, 23, r2, r3, r4, r5]) +
      hV (keyT [26, 23, r2, r3, r4, r5]) - hV (keyB [26, 23, r2, r3, r4, r5]) + FzF zq [26, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_23 = true := by decide +kernel
  simp only [chkB26_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 24, r2, r3, r4, r5]) - hH (keyL [26, 24, r2, r3, r4, r5]) +
      hV (keyT [26, 24, r2, r3, r4, r5]) - hV (keyB [26, 24, r2, r3, r4, r5]) + FzF zq [26, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_24 :
    ∀ r2, r2 < 64 → allowed (code3 26 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 24, r2, r3, r4, r5]) - hH (keyL [26, 24, r2, r3, r4, r5]) +
      hV (keyT [26, 24, r2, r3, r4, r5]) - hV (keyB [26, 24, r2, r3, r4, r5]) + FzF zq [26, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_24 = true := by decide +kernel
  simp only [chkB26_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 25, r2, r3, r4, r5]) - hH (keyL [26, 25, r2, r3, r4, r5]) +
      hV (keyT [26, 25, r2, r3, r4, r5]) - hV (keyB [26, 25, r2, r3, r4, r5]) + FzF zq [26, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_25 :
    ∀ r2, r2 < 64 → allowed (code3 26 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 25, r2, r3, r4, r5]) - hH (keyL [26, 25, r2, r3, r4, r5]) +
      hV (keyT [26, 25, r2, r3, r4, r5]) - hV (keyB [26, 25, r2, r3, r4, r5]) + FzF zq [26, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_25 = true := by decide +kernel
  simp only [chkB26_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 26, r2, r3, r4, r5]) - hH (keyL [26, 26, r2, r3, r4, r5]) +
      hV (keyT [26, 26, r2, r3, r4, r5]) - hV (keyB [26, 26, r2, r3, r4, r5]) + FzF zq [26, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_26 :
    ∀ r2, r2 < 64 → allowed (code3 26 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 26, r2, r3, r4, r5]) - hH (keyL [26, 26, r2, r3, r4, r5]) +
      hV (keyT [26, 26, r2, r3, r4, r5]) - hV (keyB [26, 26, r2, r3, r4, r5]) + FzF zq [26, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_26 = true := by decide +kernel
  simp only [chkB26_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 27, r2, r3, r4, r5]) - hH (keyL [26, 27, r2, r3, r4, r5]) +
      hV (keyT [26, 27, r2, r3, r4, r5]) - hV (keyB [26, 27, r2, r3, r4, r5]) + FzF zq [26, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_27 :
    ∀ r2, r2 < 64 → allowed (code3 26 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 27, r2, r3, r4, r5]) - hH (keyL [26, 27, r2, r3, r4, r5]) +
      hV (keyT [26, 27, r2, r3, r4, r5]) - hV (keyB [26, 27, r2, r3, r4, r5]) + FzF zq [26, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_27 = true := by decide +kernel
  simp only [chkB26_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 28, r2, r3, r4, r5]) - hH (keyL [26, 28, r2, r3, r4, r5]) +
      hV (keyT [26, 28, r2, r3, r4, r5]) - hV (keyB [26, 28, r2, r3, r4, r5]) + FzF zq [26, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_28 :
    ∀ r2, r2 < 64 → allowed (code3 26 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 28, r2, r3, r4, r5]) - hH (keyL [26, 28, r2, r3, r4, r5]) +
      hV (keyT [26, 28, r2, r3, r4, r5]) - hV (keyB [26, 28, r2, r3, r4, r5]) + FzF zq [26, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_28 = true := by decide +kernel
  simp only [chkB26_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 29, r2, r3, r4, r5]) - hH (keyL [26, 29, r2, r3, r4, r5]) +
      hV (keyT [26, 29, r2, r3, r4, r5]) - hV (keyB [26, 29, r2, r3, r4, r5]) + FzF zq [26, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_29 :
    ∀ r2, r2 < 64 → allowed (code3 26 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 29, r2, r3, r4, r5]) - hH (keyL [26, 29, r2, r3, r4, r5]) +
      hV (keyT [26, 29, r2, r3, r4, r5]) - hV (keyB [26, 29, r2, r3, r4, r5]) + FzF zq [26, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_29 = true := by decide +kernel
  simp only [chkB26_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 30, r2, r3, r4, r5]) - hH (keyL [26, 30, r2, r3, r4, r5]) +
      hV (keyT [26, 30, r2, r3, r4, r5]) - hV (keyB [26, 30, r2, r3, r4, r5]) + FzF zq [26, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_30 :
    ∀ r2, r2 < 64 → allowed (code3 26 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 30, r2, r3, r4, r5]) - hH (keyL [26, 30, r2, r3, r4, r5]) +
      hV (keyT [26, 30, r2, r3, r4, r5]) - hV (keyB [26, 30, r2, r3, r4, r5]) + FzF zq [26, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_30 = true := by decide +kernel
  simp only [chkB26_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 31, r2, r3, r4, r5]) - hH (keyL [26, 31, r2, r3, r4, r5]) +
      hV (keyT [26, 31, r2, r3, r4, r5]) - hV (keyB [26, 31, r2, r3, r4, r5]) + FzF zq [26, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_31 :
    ∀ r2, r2 < 64 → allowed (code3 26 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 31, r2, r3, r4, r5]) - hH (keyL [26, 31, r2, r3, r4, r5]) +
      hV (keyT [26, 31, r2, r3, r4, r5]) - hV (keyB [26, 31, r2, r3, r4, r5]) + FzF zq [26, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_31 = true := by decide +kernel
  simp only [chkB26_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 32, r2, r3, r4, r5]) - hH (keyL [26, 32, r2, r3, r4, r5]) +
      hV (keyT [26, 32, r2, r3, r4, r5]) - hV (keyB [26, 32, r2, r3, r4, r5]) + FzF zq [26, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_32 :
    ∀ r2, r2 < 64 → allowed (code3 26 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 32, r2, r3, r4, r5]) - hH (keyL [26, 32, r2, r3, r4, r5]) +
      hV (keyT [26, 32, r2, r3, r4, r5]) - hV (keyB [26, 32, r2, r3, r4, r5]) + FzF zq [26, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_32 = true := by decide +kernel
  simp only [chkB26_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 33, r2, r3, r4, r5]) - hH (keyL [26, 33, r2, r3, r4, r5]) +
      hV (keyT [26, 33, r2, r3, r4, r5]) - hV (keyB [26, 33, r2, r3, r4, r5]) + FzF zq [26, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_33 :
    ∀ r2, r2 < 64 → allowed (code3 26 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 33, r2, r3, r4, r5]) - hH (keyL [26, 33, r2, r3, r4, r5]) +
      hV (keyT [26, 33, r2, r3, r4, r5]) - hV (keyB [26, 33, r2, r3, r4, r5]) + FzF zq [26, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_33 = true := by decide +kernel
  simp only [chkB26_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 34, r2, r3, r4, r5]) - hH (keyL [26, 34, r2, r3, r4, r5]) +
      hV (keyT [26, 34, r2, r3, r4, r5]) - hV (keyB [26, 34, r2, r3, r4, r5]) + FzF zq [26, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_34 :
    ∀ r2, r2 < 64 → allowed (code3 26 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 34, r2, r3, r4, r5]) - hH (keyL [26, 34, r2, r3, r4, r5]) +
      hV (keyT [26, 34, r2, r3, r4, r5]) - hV (keyB [26, 34, r2, r3, r4, r5]) + FzF zq [26, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_34 = true := by decide +kernel
  simp only [chkB26_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 35, r2, r3, r4, r5]) - hH (keyL [26, 35, r2, r3, r4, r5]) +
      hV (keyT [26, 35, r2, r3, r4, r5]) - hV (keyB [26, 35, r2, r3, r4, r5]) + FzF zq [26, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_35 :
    ∀ r2, r2 < 64 → allowed (code3 26 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 35, r2, r3, r4, r5]) - hH (keyL [26, 35, r2, r3, r4, r5]) +
      hV (keyT [26, 35, r2, r3, r4, r5]) - hV (keyB [26, 35, r2, r3, r4, r5]) + FzF zq [26, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_35 = true := by decide +kernel
  simp only [chkB26_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 36, r2, r3, r4, r5]) - hH (keyL [26, 36, r2, r3, r4, r5]) +
      hV (keyT [26, 36, r2, r3, r4, r5]) - hV (keyB [26, 36, r2, r3, r4, r5]) + FzF zq [26, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_36 :
    ∀ r2, r2 < 64 → allowed (code3 26 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 36, r2, r3, r4, r5]) - hH (keyL [26, 36, r2, r3, r4, r5]) +
      hV (keyT [26, 36, r2, r3, r4, r5]) - hV (keyB [26, 36, r2, r3, r4, r5]) + FzF zq [26, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_36 = true := by decide +kernel
  simp only [chkB26_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 37, r2, r3, r4, r5]) - hH (keyL [26, 37, r2, r3, r4, r5]) +
      hV (keyT [26, 37, r2, r3, r4, r5]) - hV (keyB [26, 37, r2, r3, r4, r5]) + FzF zq [26, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_37 :
    ∀ r2, r2 < 64 → allowed (code3 26 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 37, r2, r3, r4, r5]) - hH (keyL [26, 37, r2, r3, r4, r5]) +
      hV (keyT [26, 37, r2, r3, r4, r5]) - hV (keyB [26, 37, r2, r3, r4, r5]) + FzF zq [26, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_37 = true := by decide +kernel
  simp only [chkB26_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 38, r2, r3, r4, r5]) - hH (keyL [26, 38, r2, r3, r4, r5]) +
      hV (keyT [26, 38, r2, r3, r4, r5]) - hV (keyB [26, 38, r2, r3, r4, r5]) + FzF zq [26, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_38 :
    ∀ r2, r2 < 64 → allowed (code3 26 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 38, r2, r3, r4, r5]) - hH (keyL [26, 38, r2, r3, r4, r5]) +
      hV (keyT [26, 38, r2, r3, r4, r5]) - hV (keyB [26, 38, r2, r3, r4, r5]) + FzF zq [26, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_38 = true := by decide +kernel
  simp only [chkB26_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 39, r2, r3, r4, r5]) - hH (keyL [26, 39, r2, r3, r4, r5]) +
      hV (keyT [26, 39, r2, r3, r4, r5]) - hV (keyB [26, 39, r2, r3, r4, r5]) + FzF zq [26, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_39 :
    ∀ r2, r2 < 64 → allowed (code3 26 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 39, r2, r3, r4, r5]) - hH (keyL [26, 39, r2, r3, r4, r5]) +
      hV (keyT [26, 39, r2, r3, r4, r5]) - hV (keyB [26, 39, r2, r3, r4, r5]) + FzF zq [26, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_39 = true := by decide +kernel
  simp only [chkB26_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 40, r2, r3, r4, r5]) - hH (keyL [26, 40, r2, r3, r4, r5]) +
      hV (keyT [26, 40, r2, r3, r4, r5]) - hV (keyB [26, 40, r2, r3, r4, r5]) + FzF zq [26, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_40 :
    ∀ r2, r2 < 64 → allowed (code3 26 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 40, r2, r3, r4, r5]) - hH (keyL [26, 40, r2, r3, r4, r5]) +
      hV (keyT [26, 40, r2, r3, r4, r5]) - hV (keyB [26, 40, r2, r3, r4, r5]) + FzF zq [26, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_40 = true := by decide +kernel
  simp only [chkB26_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 41, r2, r3, r4, r5]) - hH (keyL [26, 41, r2, r3, r4, r5]) +
      hV (keyT [26, 41, r2, r3, r4, r5]) - hV (keyB [26, 41, r2, r3, r4, r5]) + FzF zq [26, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_41 :
    ∀ r2, r2 < 64 → allowed (code3 26 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 41, r2, r3, r4, r5]) - hH (keyL [26, 41, r2, r3, r4, r5]) +
      hV (keyT [26, 41, r2, r3, r4, r5]) - hV (keyB [26, 41, r2, r3, r4, r5]) + FzF zq [26, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_41 = true := by decide +kernel
  simp only [chkB26_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 42, r2, r3, r4, r5]) - hH (keyL [26, 42, r2, r3, r4, r5]) +
      hV (keyT [26, 42, r2, r3, r4, r5]) - hV (keyB [26, 42, r2, r3, r4, r5]) + FzF zq [26, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_42 :
    ∀ r2, r2 < 64 → allowed (code3 26 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 42, r2, r3, r4, r5]) - hH (keyL [26, 42, r2, r3, r4, r5]) +
      hV (keyT [26, 42, r2, r3, r4, r5]) - hV (keyB [26, 42, r2, r3, r4, r5]) + FzF zq [26, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_42 = true := by decide +kernel
  simp only [chkB26_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 43, r2, r3, r4, r5]) - hH (keyL [26, 43, r2, r3, r4, r5]) +
      hV (keyT [26, 43, r2, r3, r4, r5]) - hV (keyB [26, 43, r2, r3, r4, r5]) + FzF zq [26, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_43 :
    ∀ r2, r2 < 64 → allowed (code3 26 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 43, r2, r3, r4, r5]) - hH (keyL [26, 43, r2, r3, r4, r5]) +
      hV (keyT [26, 43, r2, r3, r4, r5]) - hV (keyB [26, 43, r2, r3, r4, r5]) + FzF zq [26, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_43 = true := by decide +kernel
  simp only [chkB26_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 44, r2, r3, r4, r5]) - hH (keyL [26, 44, r2, r3, r4, r5]) +
      hV (keyT [26, 44, r2, r3, r4, r5]) - hV (keyB [26, 44, r2, r3, r4, r5]) + FzF zq [26, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_44 :
    ∀ r2, r2 < 64 → allowed (code3 26 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 44, r2, r3, r4, r5]) - hH (keyL [26, 44, r2, r3, r4, r5]) +
      hV (keyT [26, 44, r2, r3, r4, r5]) - hV (keyB [26, 44, r2, r3, r4, r5]) + FzF zq [26, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_44 = true := by decide +kernel
  simp only [chkB26_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 45, r2, r3, r4, r5]) - hH (keyL [26, 45, r2, r3, r4, r5]) +
      hV (keyT [26, 45, r2, r3, r4, r5]) - hV (keyB [26, 45, r2, r3, r4, r5]) + FzF zq [26, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_45 :
    ∀ r2, r2 < 64 → allowed (code3 26 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 45, r2, r3, r4, r5]) - hH (keyL [26, 45, r2, r3, r4, r5]) +
      hV (keyT [26, 45, r2, r3, r4, r5]) - hV (keyB [26, 45, r2, r3, r4, r5]) + FzF zq [26, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_45 = true := by decide +kernel
  simp only [chkB26_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 46, r2, r3, r4, r5]) - hH (keyL [26, 46, r2, r3, r4, r5]) +
      hV (keyT [26, 46, r2, r3, r4, r5]) - hV (keyB [26, 46, r2, r3, r4, r5]) + FzF zq [26, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_46 :
    ∀ r2, r2 < 64 → allowed (code3 26 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 46, r2, r3, r4, r5]) - hH (keyL [26, 46, r2, r3, r4, r5]) +
      hV (keyT [26, 46, r2, r3, r4, r5]) - hV (keyB [26, 46, r2, r3, r4, r5]) + FzF zq [26, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_46 = true := by decide +kernel
  simp only [chkB26_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 47, r2, r3, r4, r5]) - hH (keyL [26, 47, r2, r3, r4, r5]) +
      hV (keyT [26, 47, r2, r3, r4, r5]) - hV (keyB [26, 47, r2, r3, r4, r5]) + FzF zq [26, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_47 :
    ∀ r2, r2 < 64 → allowed (code3 26 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 47, r2, r3, r4, r5]) - hH (keyL [26, 47, r2, r3, r4, r5]) +
      hV (keyT [26, 47, r2, r3, r4, r5]) - hV (keyB [26, 47, r2, r3, r4, r5]) + FzF zq [26, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_47 = true := by decide +kernel
  simp only [chkB26_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 48, r2, r3, r4, r5]) - hH (keyL [26, 48, r2, r3, r4, r5]) +
      hV (keyT [26, 48, r2, r3, r4, r5]) - hV (keyB [26, 48, r2, r3, r4, r5]) + FzF zq [26, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_48 :
    ∀ r2, r2 < 64 → allowed (code3 26 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 48, r2, r3, r4, r5]) - hH (keyL [26, 48, r2, r3, r4, r5]) +
      hV (keyT [26, 48, r2, r3, r4, r5]) - hV (keyB [26, 48, r2, r3, r4, r5]) + FzF zq [26, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_48 = true := by decide +kernel
  simp only [chkB26_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 49, r2, r3, r4, r5]) - hH (keyL [26, 49, r2, r3, r4, r5]) +
      hV (keyT [26, 49, r2, r3, r4, r5]) - hV (keyB [26, 49, r2, r3, r4, r5]) + FzF zq [26, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_49 :
    ∀ r2, r2 < 64 → allowed (code3 26 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 49, r2, r3, r4, r5]) - hH (keyL [26, 49, r2, r3, r4, r5]) +
      hV (keyT [26, 49, r2, r3, r4, r5]) - hV (keyB [26, 49, r2, r3, r4, r5]) + FzF zq [26, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_49 = true := by decide +kernel
  simp only [chkB26_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 50, r2, r3, r4, r5]) - hH (keyL [26, 50, r2, r3, r4, r5]) +
      hV (keyT [26, 50, r2, r3, r4, r5]) - hV (keyB [26, 50, r2, r3, r4, r5]) + FzF zq [26, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_50 :
    ∀ r2, r2 < 64 → allowed (code3 26 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 50, r2, r3, r4, r5]) - hH (keyL [26, 50, r2, r3, r4, r5]) +
      hV (keyT [26, 50, r2, r3, r4, r5]) - hV (keyB [26, 50, r2, r3, r4, r5]) + FzF zq [26, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_50 = true := by decide +kernel
  simp only [chkB26_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 51, r2, r3, r4, r5]) - hH (keyL [26, 51, r2, r3, r4, r5]) +
      hV (keyT [26, 51, r2, r3, r4, r5]) - hV (keyB [26, 51, r2, r3, r4, r5]) + FzF zq [26, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_51 :
    ∀ r2, r2 < 64 → allowed (code3 26 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 51, r2, r3, r4, r5]) - hH (keyL [26, 51, r2, r3, r4, r5]) +
      hV (keyT [26, 51, r2, r3, r4, r5]) - hV (keyB [26, 51, r2, r3, r4, r5]) + FzF zq [26, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_51 = true := by decide +kernel
  simp only [chkB26_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 52, r2, r3, r4, r5]) - hH (keyL [26, 52, r2, r3, r4, r5]) +
      hV (keyT [26, 52, r2, r3, r4, r5]) - hV (keyB [26, 52, r2, r3, r4, r5]) + FzF zq [26, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_52 :
    ∀ r2, r2 < 64 → allowed (code3 26 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 52, r2, r3, r4, r5]) - hH (keyL [26, 52, r2, r3, r4, r5]) +
      hV (keyT [26, 52, r2, r3, r4, r5]) - hV (keyB [26, 52, r2, r3, r4, r5]) + FzF zq [26, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_52 = true := by decide +kernel
  simp only [chkB26_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 53, r2, r3, r4, r5]) - hH (keyL [26, 53, r2, r3, r4, r5]) +
      hV (keyT [26, 53, r2, r3, r4, r5]) - hV (keyB [26, 53, r2, r3, r4, r5]) + FzF zq [26, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_53 :
    ∀ r2, r2 < 64 → allowed (code3 26 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 53, r2, r3, r4, r5]) - hH (keyL [26, 53, r2, r3, r4, r5]) +
      hV (keyT [26, 53, r2, r3, r4, r5]) - hV (keyB [26, 53, r2, r3, r4, r5]) + FzF zq [26, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_53 = true := by decide +kernel
  simp only [chkB26_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 54, r2, r3, r4, r5]) - hH (keyL [26, 54, r2, r3, r4, r5]) +
      hV (keyT [26, 54, r2, r3, r4, r5]) - hV (keyB [26, 54, r2, r3, r4, r5]) + FzF zq [26, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_54 :
    ∀ r2, r2 < 64 → allowed (code3 26 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 54, r2, r3, r4, r5]) - hH (keyL [26, 54, r2, r3, r4, r5]) +
      hV (keyT [26, 54, r2, r3, r4, r5]) - hV (keyB [26, 54, r2, r3, r4, r5]) + FzF zq [26, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_54 = true := by decide +kernel
  simp only [chkB26_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 55, r2, r3, r4, r5]) - hH (keyL [26, 55, r2, r3, r4, r5]) +
      hV (keyT [26, 55, r2, r3, r4, r5]) - hV (keyB [26, 55, r2, r3, r4, r5]) + FzF zq [26, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_55 :
    ∀ r2, r2 < 64 → allowed (code3 26 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 55, r2, r3, r4, r5]) - hH (keyL [26, 55, r2, r3, r4, r5]) +
      hV (keyT [26, 55, r2, r3, r4, r5]) - hV (keyB [26, 55, r2, r3, r4, r5]) + FzF zq [26, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_55 = true := by decide +kernel
  simp only [chkB26_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 56, r2, r3, r4, r5]) - hH (keyL [26, 56, r2, r3, r4, r5]) +
      hV (keyT [26, 56, r2, r3, r4, r5]) - hV (keyB [26, 56, r2, r3, r4, r5]) + FzF zq [26, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_56 :
    ∀ r2, r2 < 64 → allowed (code3 26 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 56, r2, r3, r4, r5]) - hH (keyL [26, 56, r2, r3, r4, r5]) +
      hV (keyT [26, 56, r2, r3, r4, r5]) - hV (keyB [26, 56, r2, r3, r4, r5]) + FzF zq [26, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_56 = true := by decide +kernel
  simp only [chkB26_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 57, r2, r3, r4, r5]) - hH (keyL [26, 57, r2, r3, r4, r5]) +
      hV (keyT [26, 57, r2, r3, r4, r5]) - hV (keyB [26, 57, r2, r3, r4, r5]) + FzF zq [26, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_57 :
    ∀ r2, r2 < 64 → allowed (code3 26 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 57, r2, r3, r4, r5]) - hH (keyL [26, 57, r2, r3, r4, r5]) +
      hV (keyT [26, 57, r2, r3, r4, r5]) - hV (keyB [26, 57, r2, r3, r4, r5]) + FzF zq [26, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_57 = true := by decide +kernel
  simp only [chkB26_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 58, r2, r3, r4, r5]) - hH (keyL [26, 58, r2, r3, r4, r5]) +
      hV (keyT [26, 58, r2, r3, r4, r5]) - hV (keyB [26, 58, r2, r3, r4, r5]) + FzF zq [26, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_58 :
    ∀ r2, r2 < 64 → allowed (code3 26 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 58, r2, r3, r4, r5]) - hH (keyL [26, 58, r2, r3, r4, r5]) +
      hV (keyT [26, 58, r2, r3, r4, r5]) - hV (keyB [26, 58, r2, r3, r4, r5]) + FzF zq [26, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_58 = true := by decide +kernel
  simp only [chkB26_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 59, r2, r3, r4, r5]) - hH (keyL [26, 59, r2, r3, r4, r5]) +
      hV (keyT [26, 59, r2, r3, r4, r5]) - hV (keyB [26, 59, r2, r3, r4, r5]) + FzF zq [26, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_59 :
    ∀ r2, r2 < 64 → allowed (code3 26 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 59, r2, r3, r4, r5]) - hH (keyL [26, 59, r2, r3, r4, r5]) +
      hV (keyT [26, 59, r2, r3, r4, r5]) - hV (keyB [26, 59, r2, r3, r4, r5]) + FzF zq [26, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_59 = true := by decide +kernel
  simp only [chkB26_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 60, r2, r3, r4, r5]) - hH (keyL [26, 60, r2, r3, r4, r5]) +
      hV (keyT [26, 60, r2, r3, r4, r5]) - hV (keyB [26, 60, r2, r3, r4, r5]) + FzF zq [26, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_60 :
    ∀ r2, r2 < 64 → allowed (code3 26 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 60, r2, r3, r4, r5]) - hH (keyL [26, 60, r2, r3, r4, r5]) +
      hV (keyT [26, 60, r2, r3, r4, r5]) - hV (keyB [26, 60, r2, r3, r4, r5]) + FzF zq [26, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_60 = true := by decide +kernel
  simp only [chkB26_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 61, r2, r3, r4, r5]) - hH (keyL [26, 61, r2, r3, r4, r5]) +
      hV (keyT [26, 61, r2, r3, r4, r5]) - hV (keyB [26, 61, r2, r3, r4, r5]) + FzF zq [26, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_61 :
    ∀ r2, r2 < 64 → allowed (code3 26 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 61, r2, r3, r4, r5]) - hH (keyL [26, 61, r2, r3, r4, r5]) +
      hV (keyT [26, 61, r2, r3, r4, r5]) - hV (keyB [26, 61, r2, r3, r4, r5]) + FzF zq [26, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_61 = true := by decide +kernel
  simp only [chkB26_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 62, r2, r3, r4, r5]) - hH (keyL [26, 62, r2, r3, r4, r5]) +
      hV (keyT [26, 62, r2, r3, r4, r5]) - hV (keyB [26, 62, r2, r3, r4, r5]) + FzF zq [26, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_62 :
    ∀ r2, r2 < 64 → allowed (code3 26 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 62, r2, r3, r4, r5]) - hH (keyL [26, 62, r2, r3, r4, r5]) +
      hV (keyT [26, 62, r2, r3, r4, r5]) - hV (keyB [26, 62, r2, r3, r4, r5]) + FzF zq [26, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_62 = true := by decide +kernel
  simp only [chkB26_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB26_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 26 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [26, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 63, r2, r3, r4, r5]) - hH (keyL [26, 63, r2, r3, r4, r5]) +
      hV (keyT [26, 63, r2, r3, r4, r5]) - hV (keyB [26, 63, r2, r3, r4, r5]) + FzF zq [26, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk26_63 :
    ∀ r2, r2 < 64 → allowed (code3 26 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, 63, r2, r3, r4, r5]) - hH (keyL [26, 63, r2, r3, r4, r5]) +
      hV (keyT [26, 63, r2, r3, r4, r5]) - hV (keyB [26, 63, r2, r3, r4, r5]) + FzF zq [26, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB26_63 = true := by decide +kernel
  simp only [chkB26_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 26 satisfies the certificate inequality. -/
theorem chk26 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 26 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [26, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [26, r1, r2, r3, r4, r5]) - hH (keyL [26, r1, r2, r3, r4, r5]) +
      hV (keyT [26, r1, r2, r3, r4, r5]) - hV (keyB [26, r1, r2, r3, r4, r5]) + FzF zq [26, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk26_0
  · exact chk26_1
  · exact chk26_2
  · exact chk26_3
  · exact chk26_4
  · exact chk26_5
  · exact chk26_6
  · exact chk26_7
  · exact chk26_8
  · exact chk26_9
  · exact chk26_10
  · exact chk26_11
  · exact chk26_12
  · exact chk26_13
  · exact chk26_14
  · exact chk26_15
  · exact chk26_16
  · exact chk26_17
  · exact chk26_18
  · exact chk26_19
  · exact chk26_20
  · exact chk26_21
  · exact chk26_22
  · exact chk26_23
  · exact chk26_24
  · exact chk26_25
  · exact chk26_26
  · exact chk26_27
  · exact chk26_28
  · exact chk26_29
  · exact chk26_30
  · exact chk26_31
  · exact chk26_32
  · exact chk26_33
  · exact chk26_34
  · exact chk26_35
  · exact chk26_36
  · exact chk26_37
  · exact chk26_38
  · exact chk26_39
  · exact chk26_40
  · exact chk26_41
  · exact chk26_42
  · exact chk26_43
  · exact chk26_44
  · exact chk26_45
  · exact chk26_46
  · exact chk26_47
  · exact chk26_48
  · exact chk26_49
  · exact chk26_50
  · exact chk26_51
  · exact chk26_52
  · exact chk26_53
  · exact chk26_54
  · exact chk26_55
  · exact chk26_56
  · exact chk26_57
  · exact chk26_58
  · exact chk26_59
  · exact chk26_60
  · exact chk26_61
  · exact chk26_62
  · exact chk26_63

end ThinCoupled.Proto6
