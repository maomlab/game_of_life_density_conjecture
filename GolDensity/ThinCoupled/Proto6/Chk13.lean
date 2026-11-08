import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB13_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 0, r2, r3, r4, r5]) - hH (keyL [13, 0, r2, r3, r4, r5]) +
      hV (keyT [13, 0, r2, r3, r4, r5]) - hV (keyB [13, 0, r2, r3, r4, r5]) + FzF zq [13, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_0 :
    ∀ r2, r2 < 64 → allowed (code3 13 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 0, r2, r3, r4, r5]) - hH (keyL [13, 0, r2, r3, r4, r5]) +
      hV (keyT [13, 0, r2, r3, r4, r5]) - hV (keyB [13, 0, r2, r3, r4, r5]) + FzF zq [13, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_0 = true := by decide +kernel
  simp only [chkB13_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 1, r2, r3, r4, r5]) - hH (keyL [13, 1, r2, r3, r4, r5]) +
      hV (keyT [13, 1, r2, r3, r4, r5]) - hV (keyB [13, 1, r2, r3, r4, r5]) + FzF zq [13, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_1 :
    ∀ r2, r2 < 64 → allowed (code3 13 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 1, r2, r3, r4, r5]) - hH (keyL [13, 1, r2, r3, r4, r5]) +
      hV (keyT [13, 1, r2, r3, r4, r5]) - hV (keyB [13, 1, r2, r3, r4, r5]) + FzF zq [13, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_1 = true := by decide +kernel
  simp only [chkB13_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 2, r2, r3, r4, r5]) - hH (keyL [13, 2, r2, r3, r4, r5]) +
      hV (keyT [13, 2, r2, r3, r4, r5]) - hV (keyB [13, 2, r2, r3, r4, r5]) + FzF zq [13, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_2 :
    ∀ r2, r2 < 64 → allowed (code3 13 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 2, r2, r3, r4, r5]) - hH (keyL [13, 2, r2, r3, r4, r5]) +
      hV (keyT [13, 2, r2, r3, r4, r5]) - hV (keyB [13, 2, r2, r3, r4, r5]) + FzF zq [13, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_2 = true := by decide +kernel
  simp only [chkB13_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 3, r2, r3, r4, r5]) - hH (keyL [13, 3, r2, r3, r4, r5]) +
      hV (keyT [13, 3, r2, r3, r4, r5]) - hV (keyB [13, 3, r2, r3, r4, r5]) + FzF zq [13, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_3 :
    ∀ r2, r2 < 64 → allowed (code3 13 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 3, r2, r3, r4, r5]) - hH (keyL [13, 3, r2, r3, r4, r5]) +
      hV (keyT [13, 3, r2, r3, r4, r5]) - hV (keyB [13, 3, r2, r3, r4, r5]) + FzF zq [13, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_3 = true := by decide +kernel
  simp only [chkB13_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 4, r2, r3, r4, r5]) - hH (keyL [13, 4, r2, r3, r4, r5]) +
      hV (keyT [13, 4, r2, r3, r4, r5]) - hV (keyB [13, 4, r2, r3, r4, r5]) + FzF zq [13, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_4 :
    ∀ r2, r2 < 64 → allowed (code3 13 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 4, r2, r3, r4, r5]) - hH (keyL [13, 4, r2, r3, r4, r5]) +
      hV (keyT [13, 4, r2, r3, r4, r5]) - hV (keyB [13, 4, r2, r3, r4, r5]) + FzF zq [13, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_4 = true := by decide +kernel
  simp only [chkB13_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 5, r2, r3, r4, r5]) - hH (keyL [13, 5, r2, r3, r4, r5]) +
      hV (keyT [13, 5, r2, r3, r4, r5]) - hV (keyB [13, 5, r2, r3, r4, r5]) + FzF zq [13, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_5 :
    ∀ r2, r2 < 64 → allowed (code3 13 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 5, r2, r3, r4, r5]) - hH (keyL [13, 5, r2, r3, r4, r5]) +
      hV (keyT [13, 5, r2, r3, r4, r5]) - hV (keyB [13, 5, r2, r3, r4, r5]) + FzF zq [13, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_5 = true := by decide +kernel
  simp only [chkB13_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 6, r2, r3, r4, r5]) - hH (keyL [13, 6, r2, r3, r4, r5]) +
      hV (keyT [13, 6, r2, r3, r4, r5]) - hV (keyB [13, 6, r2, r3, r4, r5]) + FzF zq [13, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_6 :
    ∀ r2, r2 < 64 → allowed (code3 13 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 6, r2, r3, r4, r5]) - hH (keyL [13, 6, r2, r3, r4, r5]) +
      hV (keyT [13, 6, r2, r3, r4, r5]) - hV (keyB [13, 6, r2, r3, r4, r5]) + FzF zq [13, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_6 = true := by decide +kernel
  simp only [chkB13_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 7, r2, r3, r4, r5]) - hH (keyL [13, 7, r2, r3, r4, r5]) +
      hV (keyT [13, 7, r2, r3, r4, r5]) - hV (keyB [13, 7, r2, r3, r4, r5]) + FzF zq [13, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_7 :
    ∀ r2, r2 < 64 → allowed (code3 13 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 7, r2, r3, r4, r5]) - hH (keyL [13, 7, r2, r3, r4, r5]) +
      hV (keyT [13, 7, r2, r3, r4, r5]) - hV (keyB [13, 7, r2, r3, r4, r5]) + FzF zq [13, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_7 = true := by decide +kernel
  simp only [chkB13_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 8, r2, r3, r4, r5]) - hH (keyL [13, 8, r2, r3, r4, r5]) +
      hV (keyT [13, 8, r2, r3, r4, r5]) - hV (keyB [13, 8, r2, r3, r4, r5]) + FzF zq [13, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_8 :
    ∀ r2, r2 < 64 → allowed (code3 13 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 8, r2, r3, r4, r5]) - hH (keyL [13, 8, r2, r3, r4, r5]) +
      hV (keyT [13, 8, r2, r3, r4, r5]) - hV (keyB [13, 8, r2, r3, r4, r5]) + FzF zq [13, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_8 = true := by decide +kernel
  simp only [chkB13_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 9, r2, r3, r4, r5]) - hH (keyL [13, 9, r2, r3, r4, r5]) +
      hV (keyT [13, 9, r2, r3, r4, r5]) - hV (keyB [13, 9, r2, r3, r4, r5]) + FzF zq [13, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_9 :
    ∀ r2, r2 < 64 → allowed (code3 13 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 9, r2, r3, r4, r5]) - hH (keyL [13, 9, r2, r3, r4, r5]) +
      hV (keyT [13, 9, r2, r3, r4, r5]) - hV (keyB [13, 9, r2, r3, r4, r5]) + FzF zq [13, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_9 = true := by decide +kernel
  simp only [chkB13_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 10, r2, r3, r4, r5]) - hH (keyL [13, 10, r2, r3, r4, r5]) +
      hV (keyT [13, 10, r2, r3, r4, r5]) - hV (keyB [13, 10, r2, r3, r4, r5]) + FzF zq [13, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_10 :
    ∀ r2, r2 < 64 → allowed (code3 13 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 10, r2, r3, r4, r5]) - hH (keyL [13, 10, r2, r3, r4, r5]) +
      hV (keyT [13, 10, r2, r3, r4, r5]) - hV (keyB [13, 10, r2, r3, r4, r5]) + FzF zq [13, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_10 = true := by decide +kernel
  simp only [chkB13_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 11, r2, r3, r4, r5]) - hH (keyL [13, 11, r2, r3, r4, r5]) +
      hV (keyT [13, 11, r2, r3, r4, r5]) - hV (keyB [13, 11, r2, r3, r4, r5]) + FzF zq [13, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_11 :
    ∀ r2, r2 < 64 → allowed (code3 13 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 11, r2, r3, r4, r5]) - hH (keyL [13, 11, r2, r3, r4, r5]) +
      hV (keyT [13, 11, r2, r3, r4, r5]) - hV (keyB [13, 11, r2, r3, r4, r5]) + FzF zq [13, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_11 = true := by decide +kernel
  simp only [chkB13_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 12, r2, r3, r4, r5]) - hH (keyL [13, 12, r2, r3, r4, r5]) +
      hV (keyT [13, 12, r2, r3, r4, r5]) - hV (keyB [13, 12, r2, r3, r4, r5]) + FzF zq [13, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_12 :
    ∀ r2, r2 < 64 → allowed (code3 13 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 12, r2, r3, r4, r5]) - hH (keyL [13, 12, r2, r3, r4, r5]) +
      hV (keyT [13, 12, r2, r3, r4, r5]) - hV (keyB [13, 12, r2, r3, r4, r5]) + FzF zq [13, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_12 = true := by decide +kernel
  simp only [chkB13_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 13, r2, r3, r4, r5]) - hH (keyL [13, 13, r2, r3, r4, r5]) +
      hV (keyT [13, 13, r2, r3, r4, r5]) - hV (keyB [13, 13, r2, r3, r4, r5]) + FzF zq [13, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_13 :
    ∀ r2, r2 < 64 → allowed (code3 13 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 13, r2, r3, r4, r5]) - hH (keyL [13, 13, r2, r3, r4, r5]) +
      hV (keyT [13, 13, r2, r3, r4, r5]) - hV (keyB [13, 13, r2, r3, r4, r5]) + FzF zq [13, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_13 = true := by decide +kernel
  simp only [chkB13_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 14, r2, r3, r4, r5]) - hH (keyL [13, 14, r2, r3, r4, r5]) +
      hV (keyT [13, 14, r2, r3, r4, r5]) - hV (keyB [13, 14, r2, r3, r4, r5]) + FzF zq [13, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_14 :
    ∀ r2, r2 < 64 → allowed (code3 13 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 14, r2, r3, r4, r5]) - hH (keyL [13, 14, r2, r3, r4, r5]) +
      hV (keyT [13, 14, r2, r3, r4, r5]) - hV (keyB [13, 14, r2, r3, r4, r5]) + FzF zq [13, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_14 = true := by decide +kernel
  simp only [chkB13_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 15, r2, r3, r4, r5]) - hH (keyL [13, 15, r2, r3, r4, r5]) +
      hV (keyT [13, 15, r2, r3, r4, r5]) - hV (keyB [13, 15, r2, r3, r4, r5]) + FzF zq [13, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_15 :
    ∀ r2, r2 < 64 → allowed (code3 13 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 15, r2, r3, r4, r5]) - hH (keyL [13, 15, r2, r3, r4, r5]) +
      hV (keyT [13, 15, r2, r3, r4, r5]) - hV (keyB [13, 15, r2, r3, r4, r5]) + FzF zq [13, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_15 = true := by decide +kernel
  simp only [chkB13_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 16, r2, r3, r4, r5]) - hH (keyL [13, 16, r2, r3, r4, r5]) +
      hV (keyT [13, 16, r2, r3, r4, r5]) - hV (keyB [13, 16, r2, r3, r4, r5]) + FzF zq [13, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_16 :
    ∀ r2, r2 < 64 → allowed (code3 13 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 16, r2, r3, r4, r5]) - hH (keyL [13, 16, r2, r3, r4, r5]) +
      hV (keyT [13, 16, r2, r3, r4, r5]) - hV (keyB [13, 16, r2, r3, r4, r5]) + FzF zq [13, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_16 = true := by decide +kernel
  simp only [chkB13_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 17, r2, r3, r4, r5]) - hH (keyL [13, 17, r2, r3, r4, r5]) +
      hV (keyT [13, 17, r2, r3, r4, r5]) - hV (keyB [13, 17, r2, r3, r4, r5]) + FzF zq [13, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_17 :
    ∀ r2, r2 < 64 → allowed (code3 13 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 17, r2, r3, r4, r5]) - hH (keyL [13, 17, r2, r3, r4, r5]) +
      hV (keyT [13, 17, r2, r3, r4, r5]) - hV (keyB [13, 17, r2, r3, r4, r5]) + FzF zq [13, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_17 = true := by decide +kernel
  simp only [chkB13_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 18, r2, r3, r4, r5]) - hH (keyL [13, 18, r2, r3, r4, r5]) +
      hV (keyT [13, 18, r2, r3, r4, r5]) - hV (keyB [13, 18, r2, r3, r4, r5]) + FzF zq [13, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_18 :
    ∀ r2, r2 < 64 → allowed (code3 13 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 18, r2, r3, r4, r5]) - hH (keyL [13, 18, r2, r3, r4, r5]) +
      hV (keyT [13, 18, r2, r3, r4, r5]) - hV (keyB [13, 18, r2, r3, r4, r5]) + FzF zq [13, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_18 = true := by decide +kernel
  simp only [chkB13_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 19, r2, r3, r4, r5]) - hH (keyL [13, 19, r2, r3, r4, r5]) +
      hV (keyT [13, 19, r2, r3, r4, r5]) - hV (keyB [13, 19, r2, r3, r4, r5]) + FzF zq [13, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_19 :
    ∀ r2, r2 < 64 → allowed (code3 13 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 19, r2, r3, r4, r5]) - hH (keyL [13, 19, r2, r3, r4, r5]) +
      hV (keyT [13, 19, r2, r3, r4, r5]) - hV (keyB [13, 19, r2, r3, r4, r5]) + FzF zq [13, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_19 = true := by decide +kernel
  simp only [chkB13_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 20, r2, r3, r4, r5]) - hH (keyL [13, 20, r2, r3, r4, r5]) +
      hV (keyT [13, 20, r2, r3, r4, r5]) - hV (keyB [13, 20, r2, r3, r4, r5]) + FzF zq [13, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_20 :
    ∀ r2, r2 < 64 → allowed (code3 13 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 20, r2, r3, r4, r5]) - hH (keyL [13, 20, r2, r3, r4, r5]) +
      hV (keyT [13, 20, r2, r3, r4, r5]) - hV (keyB [13, 20, r2, r3, r4, r5]) + FzF zq [13, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_20 = true := by decide +kernel
  simp only [chkB13_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 21, r2, r3, r4, r5]) - hH (keyL [13, 21, r2, r3, r4, r5]) +
      hV (keyT [13, 21, r2, r3, r4, r5]) - hV (keyB [13, 21, r2, r3, r4, r5]) + FzF zq [13, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_21 :
    ∀ r2, r2 < 64 → allowed (code3 13 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 21, r2, r3, r4, r5]) - hH (keyL [13, 21, r2, r3, r4, r5]) +
      hV (keyT [13, 21, r2, r3, r4, r5]) - hV (keyB [13, 21, r2, r3, r4, r5]) + FzF zq [13, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_21 = true := by decide +kernel
  simp only [chkB13_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 22, r2, r3, r4, r5]) - hH (keyL [13, 22, r2, r3, r4, r5]) +
      hV (keyT [13, 22, r2, r3, r4, r5]) - hV (keyB [13, 22, r2, r3, r4, r5]) + FzF zq [13, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_22 :
    ∀ r2, r2 < 64 → allowed (code3 13 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 22, r2, r3, r4, r5]) - hH (keyL [13, 22, r2, r3, r4, r5]) +
      hV (keyT [13, 22, r2, r3, r4, r5]) - hV (keyB [13, 22, r2, r3, r4, r5]) + FzF zq [13, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_22 = true := by decide +kernel
  simp only [chkB13_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 23, r2, r3, r4, r5]) - hH (keyL [13, 23, r2, r3, r4, r5]) +
      hV (keyT [13, 23, r2, r3, r4, r5]) - hV (keyB [13, 23, r2, r3, r4, r5]) + FzF zq [13, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_23 :
    ∀ r2, r2 < 64 → allowed (code3 13 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 23, r2, r3, r4, r5]) - hH (keyL [13, 23, r2, r3, r4, r5]) +
      hV (keyT [13, 23, r2, r3, r4, r5]) - hV (keyB [13, 23, r2, r3, r4, r5]) + FzF zq [13, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_23 = true := by decide +kernel
  simp only [chkB13_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 24, r2, r3, r4, r5]) - hH (keyL [13, 24, r2, r3, r4, r5]) +
      hV (keyT [13, 24, r2, r3, r4, r5]) - hV (keyB [13, 24, r2, r3, r4, r5]) + FzF zq [13, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_24 :
    ∀ r2, r2 < 64 → allowed (code3 13 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 24, r2, r3, r4, r5]) - hH (keyL [13, 24, r2, r3, r4, r5]) +
      hV (keyT [13, 24, r2, r3, r4, r5]) - hV (keyB [13, 24, r2, r3, r4, r5]) + FzF zq [13, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_24 = true := by decide +kernel
  simp only [chkB13_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 25, r2, r3, r4, r5]) - hH (keyL [13, 25, r2, r3, r4, r5]) +
      hV (keyT [13, 25, r2, r3, r4, r5]) - hV (keyB [13, 25, r2, r3, r4, r5]) + FzF zq [13, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_25 :
    ∀ r2, r2 < 64 → allowed (code3 13 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 25, r2, r3, r4, r5]) - hH (keyL [13, 25, r2, r3, r4, r5]) +
      hV (keyT [13, 25, r2, r3, r4, r5]) - hV (keyB [13, 25, r2, r3, r4, r5]) + FzF zq [13, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_25 = true := by decide +kernel
  simp only [chkB13_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 26, r2, r3, r4, r5]) - hH (keyL [13, 26, r2, r3, r4, r5]) +
      hV (keyT [13, 26, r2, r3, r4, r5]) - hV (keyB [13, 26, r2, r3, r4, r5]) + FzF zq [13, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_26 :
    ∀ r2, r2 < 64 → allowed (code3 13 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 26, r2, r3, r4, r5]) - hH (keyL [13, 26, r2, r3, r4, r5]) +
      hV (keyT [13, 26, r2, r3, r4, r5]) - hV (keyB [13, 26, r2, r3, r4, r5]) + FzF zq [13, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_26 = true := by decide +kernel
  simp only [chkB13_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 27, r2, r3, r4, r5]) - hH (keyL [13, 27, r2, r3, r4, r5]) +
      hV (keyT [13, 27, r2, r3, r4, r5]) - hV (keyB [13, 27, r2, r3, r4, r5]) + FzF zq [13, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_27 :
    ∀ r2, r2 < 64 → allowed (code3 13 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 27, r2, r3, r4, r5]) - hH (keyL [13, 27, r2, r3, r4, r5]) +
      hV (keyT [13, 27, r2, r3, r4, r5]) - hV (keyB [13, 27, r2, r3, r4, r5]) + FzF zq [13, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_27 = true := by decide +kernel
  simp only [chkB13_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 28, r2, r3, r4, r5]) - hH (keyL [13, 28, r2, r3, r4, r5]) +
      hV (keyT [13, 28, r2, r3, r4, r5]) - hV (keyB [13, 28, r2, r3, r4, r5]) + FzF zq [13, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_28 :
    ∀ r2, r2 < 64 → allowed (code3 13 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 28, r2, r3, r4, r5]) - hH (keyL [13, 28, r2, r3, r4, r5]) +
      hV (keyT [13, 28, r2, r3, r4, r5]) - hV (keyB [13, 28, r2, r3, r4, r5]) + FzF zq [13, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_28 = true := by decide +kernel
  simp only [chkB13_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 29, r2, r3, r4, r5]) - hH (keyL [13, 29, r2, r3, r4, r5]) +
      hV (keyT [13, 29, r2, r3, r4, r5]) - hV (keyB [13, 29, r2, r3, r4, r5]) + FzF zq [13, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_29 :
    ∀ r2, r2 < 64 → allowed (code3 13 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 29, r2, r3, r4, r5]) - hH (keyL [13, 29, r2, r3, r4, r5]) +
      hV (keyT [13, 29, r2, r3, r4, r5]) - hV (keyB [13, 29, r2, r3, r4, r5]) + FzF zq [13, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_29 = true := by decide +kernel
  simp only [chkB13_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 30, r2, r3, r4, r5]) - hH (keyL [13, 30, r2, r3, r4, r5]) +
      hV (keyT [13, 30, r2, r3, r4, r5]) - hV (keyB [13, 30, r2, r3, r4, r5]) + FzF zq [13, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_30 :
    ∀ r2, r2 < 64 → allowed (code3 13 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 30, r2, r3, r4, r5]) - hH (keyL [13, 30, r2, r3, r4, r5]) +
      hV (keyT [13, 30, r2, r3, r4, r5]) - hV (keyB [13, 30, r2, r3, r4, r5]) + FzF zq [13, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_30 = true := by decide +kernel
  simp only [chkB13_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 31, r2, r3, r4, r5]) - hH (keyL [13, 31, r2, r3, r4, r5]) +
      hV (keyT [13, 31, r2, r3, r4, r5]) - hV (keyB [13, 31, r2, r3, r4, r5]) + FzF zq [13, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_31 :
    ∀ r2, r2 < 64 → allowed (code3 13 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 31, r2, r3, r4, r5]) - hH (keyL [13, 31, r2, r3, r4, r5]) +
      hV (keyT [13, 31, r2, r3, r4, r5]) - hV (keyB [13, 31, r2, r3, r4, r5]) + FzF zq [13, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_31 = true := by decide +kernel
  simp only [chkB13_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 32, r2, r3, r4, r5]) - hH (keyL [13, 32, r2, r3, r4, r5]) +
      hV (keyT [13, 32, r2, r3, r4, r5]) - hV (keyB [13, 32, r2, r3, r4, r5]) + FzF zq [13, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_32 :
    ∀ r2, r2 < 64 → allowed (code3 13 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 32, r2, r3, r4, r5]) - hH (keyL [13, 32, r2, r3, r4, r5]) +
      hV (keyT [13, 32, r2, r3, r4, r5]) - hV (keyB [13, 32, r2, r3, r4, r5]) + FzF zq [13, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_32 = true := by decide +kernel
  simp only [chkB13_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 33, r2, r3, r4, r5]) - hH (keyL [13, 33, r2, r3, r4, r5]) +
      hV (keyT [13, 33, r2, r3, r4, r5]) - hV (keyB [13, 33, r2, r3, r4, r5]) + FzF zq [13, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_33 :
    ∀ r2, r2 < 64 → allowed (code3 13 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 33, r2, r3, r4, r5]) - hH (keyL [13, 33, r2, r3, r4, r5]) +
      hV (keyT [13, 33, r2, r3, r4, r5]) - hV (keyB [13, 33, r2, r3, r4, r5]) + FzF zq [13, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_33 = true := by decide +kernel
  simp only [chkB13_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 34, r2, r3, r4, r5]) - hH (keyL [13, 34, r2, r3, r4, r5]) +
      hV (keyT [13, 34, r2, r3, r4, r5]) - hV (keyB [13, 34, r2, r3, r4, r5]) + FzF zq [13, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_34 :
    ∀ r2, r2 < 64 → allowed (code3 13 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 34, r2, r3, r4, r5]) - hH (keyL [13, 34, r2, r3, r4, r5]) +
      hV (keyT [13, 34, r2, r3, r4, r5]) - hV (keyB [13, 34, r2, r3, r4, r5]) + FzF zq [13, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_34 = true := by decide +kernel
  simp only [chkB13_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 35, r2, r3, r4, r5]) - hH (keyL [13, 35, r2, r3, r4, r5]) +
      hV (keyT [13, 35, r2, r3, r4, r5]) - hV (keyB [13, 35, r2, r3, r4, r5]) + FzF zq [13, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_35 :
    ∀ r2, r2 < 64 → allowed (code3 13 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 35, r2, r3, r4, r5]) - hH (keyL [13, 35, r2, r3, r4, r5]) +
      hV (keyT [13, 35, r2, r3, r4, r5]) - hV (keyB [13, 35, r2, r3, r4, r5]) + FzF zq [13, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_35 = true := by decide +kernel
  simp only [chkB13_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 36, r2, r3, r4, r5]) - hH (keyL [13, 36, r2, r3, r4, r5]) +
      hV (keyT [13, 36, r2, r3, r4, r5]) - hV (keyB [13, 36, r2, r3, r4, r5]) + FzF zq [13, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_36 :
    ∀ r2, r2 < 64 → allowed (code3 13 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 36, r2, r3, r4, r5]) - hH (keyL [13, 36, r2, r3, r4, r5]) +
      hV (keyT [13, 36, r2, r3, r4, r5]) - hV (keyB [13, 36, r2, r3, r4, r5]) + FzF zq [13, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_36 = true := by decide +kernel
  simp only [chkB13_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 37, r2, r3, r4, r5]) - hH (keyL [13, 37, r2, r3, r4, r5]) +
      hV (keyT [13, 37, r2, r3, r4, r5]) - hV (keyB [13, 37, r2, r3, r4, r5]) + FzF zq [13, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_37 :
    ∀ r2, r2 < 64 → allowed (code3 13 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 37, r2, r3, r4, r5]) - hH (keyL [13, 37, r2, r3, r4, r5]) +
      hV (keyT [13, 37, r2, r3, r4, r5]) - hV (keyB [13, 37, r2, r3, r4, r5]) + FzF zq [13, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_37 = true := by decide +kernel
  simp only [chkB13_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 38, r2, r3, r4, r5]) - hH (keyL [13, 38, r2, r3, r4, r5]) +
      hV (keyT [13, 38, r2, r3, r4, r5]) - hV (keyB [13, 38, r2, r3, r4, r5]) + FzF zq [13, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_38 :
    ∀ r2, r2 < 64 → allowed (code3 13 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 38, r2, r3, r4, r5]) - hH (keyL [13, 38, r2, r3, r4, r5]) +
      hV (keyT [13, 38, r2, r3, r4, r5]) - hV (keyB [13, 38, r2, r3, r4, r5]) + FzF zq [13, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_38 = true := by decide +kernel
  simp only [chkB13_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 39, r2, r3, r4, r5]) - hH (keyL [13, 39, r2, r3, r4, r5]) +
      hV (keyT [13, 39, r2, r3, r4, r5]) - hV (keyB [13, 39, r2, r3, r4, r5]) + FzF zq [13, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_39 :
    ∀ r2, r2 < 64 → allowed (code3 13 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 39, r2, r3, r4, r5]) - hH (keyL [13, 39, r2, r3, r4, r5]) +
      hV (keyT [13, 39, r2, r3, r4, r5]) - hV (keyB [13, 39, r2, r3, r4, r5]) + FzF zq [13, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_39 = true := by decide +kernel
  simp only [chkB13_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 40, r2, r3, r4, r5]) - hH (keyL [13, 40, r2, r3, r4, r5]) +
      hV (keyT [13, 40, r2, r3, r4, r5]) - hV (keyB [13, 40, r2, r3, r4, r5]) + FzF zq [13, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_40 :
    ∀ r2, r2 < 64 → allowed (code3 13 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 40, r2, r3, r4, r5]) - hH (keyL [13, 40, r2, r3, r4, r5]) +
      hV (keyT [13, 40, r2, r3, r4, r5]) - hV (keyB [13, 40, r2, r3, r4, r5]) + FzF zq [13, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_40 = true := by decide +kernel
  simp only [chkB13_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 41, r2, r3, r4, r5]) - hH (keyL [13, 41, r2, r3, r4, r5]) +
      hV (keyT [13, 41, r2, r3, r4, r5]) - hV (keyB [13, 41, r2, r3, r4, r5]) + FzF zq [13, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_41 :
    ∀ r2, r2 < 64 → allowed (code3 13 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 41, r2, r3, r4, r5]) - hH (keyL [13, 41, r2, r3, r4, r5]) +
      hV (keyT [13, 41, r2, r3, r4, r5]) - hV (keyB [13, 41, r2, r3, r4, r5]) + FzF zq [13, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_41 = true := by decide +kernel
  simp only [chkB13_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 42, r2, r3, r4, r5]) - hH (keyL [13, 42, r2, r3, r4, r5]) +
      hV (keyT [13, 42, r2, r3, r4, r5]) - hV (keyB [13, 42, r2, r3, r4, r5]) + FzF zq [13, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_42 :
    ∀ r2, r2 < 64 → allowed (code3 13 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 42, r2, r3, r4, r5]) - hH (keyL [13, 42, r2, r3, r4, r5]) +
      hV (keyT [13, 42, r2, r3, r4, r5]) - hV (keyB [13, 42, r2, r3, r4, r5]) + FzF zq [13, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_42 = true := by decide +kernel
  simp only [chkB13_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 43, r2, r3, r4, r5]) - hH (keyL [13, 43, r2, r3, r4, r5]) +
      hV (keyT [13, 43, r2, r3, r4, r5]) - hV (keyB [13, 43, r2, r3, r4, r5]) + FzF zq [13, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_43 :
    ∀ r2, r2 < 64 → allowed (code3 13 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 43, r2, r3, r4, r5]) - hH (keyL [13, 43, r2, r3, r4, r5]) +
      hV (keyT [13, 43, r2, r3, r4, r5]) - hV (keyB [13, 43, r2, r3, r4, r5]) + FzF zq [13, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_43 = true := by decide +kernel
  simp only [chkB13_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 44, r2, r3, r4, r5]) - hH (keyL [13, 44, r2, r3, r4, r5]) +
      hV (keyT [13, 44, r2, r3, r4, r5]) - hV (keyB [13, 44, r2, r3, r4, r5]) + FzF zq [13, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_44 :
    ∀ r2, r2 < 64 → allowed (code3 13 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 44, r2, r3, r4, r5]) - hH (keyL [13, 44, r2, r3, r4, r5]) +
      hV (keyT [13, 44, r2, r3, r4, r5]) - hV (keyB [13, 44, r2, r3, r4, r5]) + FzF zq [13, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_44 = true := by decide +kernel
  simp only [chkB13_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 45, r2, r3, r4, r5]) - hH (keyL [13, 45, r2, r3, r4, r5]) +
      hV (keyT [13, 45, r2, r3, r4, r5]) - hV (keyB [13, 45, r2, r3, r4, r5]) + FzF zq [13, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_45 :
    ∀ r2, r2 < 64 → allowed (code3 13 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 45, r2, r3, r4, r5]) - hH (keyL [13, 45, r2, r3, r4, r5]) +
      hV (keyT [13, 45, r2, r3, r4, r5]) - hV (keyB [13, 45, r2, r3, r4, r5]) + FzF zq [13, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_45 = true := by decide +kernel
  simp only [chkB13_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 46, r2, r3, r4, r5]) - hH (keyL [13, 46, r2, r3, r4, r5]) +
      hV (keyT [13, 46, r2, r3, r4, r5]) - hV (keyB [13, 46, r2, r3, r4, r5]) + FzF zq [13, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_46 :
    ∀ r2, r2 < 64 → allowed (code3 13 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 46, r2, r3, r4, r5]) - hH (keyL [13, 46, r2, r3, r4, r5]) +
      hV (keyT [13, 46, r2, r3, r4, r5]) - hV (keyB [13, 46, r2, r3, r4, r5]) + FzF zq [13, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_46 = true := by decide +kernel
  simp only [chkB13_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 47, r2, r3, r4, r5]) - hH (keyL [13, 47, r2, r3, r4, r5]) +
      hV (keyT [13, 47, r2, r3, r4, r5]) - hV (keyB [13, 47, r2, r3, r4, r5]) + FzF zq [13, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_47 :
    ∀ r2, r2 < 64 → allowed (code3 13 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 47, r2, r3, r4, r5]) - hH (keyL [13, 47, r2, r3, r4, r5]) +
      hV (keyT [13, 47, r2, r3, r4, r5]) - hV (keyB [13, 47, r2, r3, r4, r5]) + FzF zq [13, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_47 = true := by decide +kernel
  simp only [chkB13_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 48, r2, r3, r4, r5]) - hH (keyL [13, 48, r2, r3, r4, r5]) +
      hV (keyT [13, 48, r2, r3, r4, r5]) - hV (keyB [13, 48, r2, r3, r4, r5]) + FzF zq [13, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_48 :
    ∀ r2, r2 < 64 → allowed (code3 13 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 48, r2, r3, r4, r5]) - hH (keyL [13, 48, r2, r3, r4, r5]) +
      hV (keyT [13, 48, r2, r3, r4, r5]) - hV (keyB [13, 48, r2, r3, r4, r5]) + FzF zq [13, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_48 = true := by decide +kernel
  simp only [chkB13_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 49, r2, r3, r4, r5]) - hH (keyL [13, 49, r2, r3, r4, r5]) +
      hV (keyT [13, 49, r2, r3, r4, r5]) - hV (keyB [13, 49, r2, r3, r4, r5]) + FzF zq [13, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_49 :
    ∀ r2, r2 < 64 → allowed (code3 13 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 49, r2, r3, r4, r5]) - hH (keyL [13, 49, r2, r3, r4, r5]) +
      hV (keyT [13, 49, r2, r3, r4, r5]) - hV (keyB [13, 49, r2, r3, r4, r5]) + FzF zq [13, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_49 = true := by decide +kernel
  simp only [chkB13_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 50, r2, r3, r4, r5]) - hH (keyL [13, 50, r2, r3, r4, r5]) +
      hV (keyT [13, 50, r2, r3, r4, r5]) - hV (keyB [13, 50, r2, r3, r4, r5]) + FzF zq [13, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_50 :
    ∀ r2, r2 < 64 → allowed (code3 13 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 50, r2, r3, r4, r5]) - hH (keyL [13, 50, r2, r3, r4, r5]) +
      hV (keyT [13, 50, r2, r3, r4, r5]) - hV (keyB [13, 50, r2, r3, r4, r5]) + FzF zq [13, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_50 = true := by decide +kernel
  simp only [chkB13_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 51, r2, r3, r4, r5]) - hH (keyL [13, 51, r2, r3, r4, r5]) +
      hV (keyT [13, 51, r2, r3, r4, r5]) - hV (keyB [13, 51, r2, r3, r4, r5]) + FzF zq [13, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_51 :
    ∀ r2, r2 < 64 → allowed (code3 13 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 51, r2, r3, r4, r5]) - hH (keyL [13, 51, r2, r3, r4, r5]) +
      hV (keyT [13, 51, r2, r3, r4, r5]) - hV (keyB [13, 51, r2, r3, r4, r5]) + FzF zq [13, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_51 = true := by decide +kernel
  simp only [chkB13_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 52, r2, r3, r4, r5]) - hH (keyL [13, 52, r2, r3, r4, r5]) +
      hV (keyT [13, 52, r2, r3, r4, r5]) - hV (keyB [13, 52, r2, r3, r4, r5]) + FzF zq [13, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_52 :
    ∀ r2, r2 < 64 → allowed (code3 13 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 52, r2, r3, r4, r5]) - hH (keyL [13, 52, r2, r3, r4, r5]) +
      hV (keyT [13, 52, r2, r3, r4, r5]) - hV (keyB [13, 52, r2, r3, r4, r5]) + FzF zq [13, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_52 = true := by decide +kernel
  simp only [chkB13_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 53, r2, r3, r4, r5]) - hH (keyL [13, 53, r2, r3, r4, r5]) +
      hV (keyT [13, 53, r2, r3, r4, r5]) - hV (keyB [13, 53, r2, r3, r4, r5]) + FzF zq [13, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_53 :
    ∀ r2, r2 < 64 → allowed (code3 13 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 53, r2, r3, r4, r5]) - hH (keyL [13, 53, r2, r3, r4, r5]) +
      hV (keyT [13, 53, r2, r3, r4, r5]) - hV (keyB [13, 53, r2, r3, r4, r5]) + FzF zq [13, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_53 = true := by decide +kernel
  simp only [chkB13_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 54, r2, r3, r4, r5]) - hH (keyL [13, 54, r2, r3, r4, r5]) +
      hV (keyT [13, 54, r2, r3, r4, r5]) - hV (keyB [13, 54, r2, r3, r4, r5]) + FzF zq [13, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_54 :
    ∀ r2, r2 < 64 → allowed (code3 13 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 54, r2, r3, r4, r5]) - hH (keyL [13, 54, r2, r3, r4, r5]) +
      hV (keyT [13, 54, r2, r3, r4, r5]) - hV (keyB [13, 54, r2, r3, r4, r5]) + FzF zq [13, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_54 = true := by decide +kernel
  simp only [chkB13_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 55, r2, r3, r4, r5]) - hH (keyL [13, 55, r2, r3, r4, r5]) +
      hV (keyT [13, 55, r2, r3, r4, r5]) - hV (keyB [13, 55, r2, r3, r4, r5]) + FzF zq [13, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_55 :
    ∀ r2, r2 < 64 → allowed (code3 13 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 55, r2, r3, r4, r5]) - hH (keyL [13, 55, r2, r3, r4, r5]) +
      hV (keyT [13, 55, r2, r3, r4, r5]) - hV (keyB [13, 55, r2, r3, r4, r5]) + FzF zq [13, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_55 = true := by decide +kernel
  simp only [chkB13_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 56, r2, r3, r4, r5]) - hH (keyL [13, 56, r2, r3, r4, r5]) +
      hV (keyT [13, 56, r2, r3, r4, r5]) - hV (keyB [13, 56, r2, r3, r4, r5]) + FzF zq [13, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_56 :
    ∀ r2, r2 < 64 → allowed (code3 13 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 56, r2, r3, r4, r5]) - hH (keyL [13, 56, r2, r3, r4, r5]) +
      hV (keyT [13, 56, r2, r3, r4, r5]) - hV (keyB [13, 56, r2, r3, r4, r5]) + FzF zq [13, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_56 = true := by decide +kernel
  simp only [chkB13_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 57, r2, r3, r4, r5]) - hH (keyL [13, 57, r2, r3, r4, r5]) +
      hV (keyT [13, 57, r2, r3, r4, r5]) - hV (keyB [13, 57, r2, r3, r4, r5]) + FzF zq [13, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_57 :
    ∀ r2, r2 < 64 → allowed (code3 13 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 57, r2, r3, r4, r5]) - hH (keyL [13, 57, r2, r3, r4, r5]) +
      hV (keyT [13, 57, r2, r3, r4, r5]) - hV (keyB [13, 57, r2, r3, r4, r5]) + FzF zq [13, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_57 = true := by decide +kernel
  simp only [chkB13_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 58, r2, r3, r4, r5]) - hH (keyL [13, 58, r2, r3, r4, r5]) +
      hV (keyT [13, 58, r2, r3, r4, r5]) - hV (keyB [13, 58, r2, r3, r4, r5]) + FzF zq [13, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_58 :
    ∀ r2, r2 < 64 → allowed (code3 13 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 58, r2, r3, r4, r5]) - hH (keyL [13, 58, r2, r3, r4, r5]) +
      hV (keyT [13, 58, r2, r3, r4, r5]) - hV (keyB [13, 58, r2, r3, r4, r5]) + FzF zq [13, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_58 = true := by decide +kernel
  simp only [chkB13_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 59, r2, r3, r4, r5]) - hH (keyL [13, 59, r2, r3, r4, r5]) +
      hV (keyT [13, 59, r2, r3, r4, r5]) - hV (keyB [13, 59, r2, r3, r4, r5]) + FzF zq [13, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_59 :
    ∀ r2, r2 < 64 → allowed (code3 13 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 59, r2, r3, r4, r5]) - hH (keyL [13, 59, r2, r3, r4, r5]) +
      hV (keyT [13, 59, r2, r3, r4, r5]) - hV (keyB [13, 59, r2, r3, r4, r5]) + FzF zq [13, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_59 = true := by decide +kernel
  simp only [chkB13_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 60, r2, r3, r4, r5]) - hH (keyL [13, 60, r2, r3, r4, r5]) +
      hV (keyT [13, 60, r2, r3, r4, r5]) - hV (keyB [13, 60, r2, r3, r4, r5]) + FzF zq [13, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_60 :
    ∀ r2, r2 < 64 → allowed (code3 13 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 60, r2, r3, r4, r5]) - hH (keyL [13, 60, r2, r3, r4, r5]) +
      hV (keyT [13, 60, r2, r3, r4, r5]) - hV (keyB [13, 60, r2, r3, r4, r5]) + FzF zq [13, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_60 = true := by decide +kernel
  simp only [chkB13_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 61, r2, r3, r4, r5]) - hH (keyL [13, 61, r2, r3, r4, r5]) +
      hV (keyT [13, 61, r2, r3, r4, r5]) - hV (keyB [13, 61, r2, r3, r4, r5]) + FzF zq [13, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_61 :
    ∀ r2, r2 < 64 → allowed (code3 13 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 61, r2, r3, r4, r5]) - hH (keyL [13, 61, r2, r3, r4, r5]) +
      hV (keyT [13, 61, r2, r3, r4, r5]) - hV (keyB [13, 61, r2, r3, r4, r5]) + FzF zq [13, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_61 = true := by decide +kernel
  simp only [chkB13_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 62, r2, r3, r4, r5]) - hH (keyL [13, 62, r2, r3, r4, r5]) +
      hV (keyT [13, 62, r2, r3, r4, r5]) - hV (keyB [13, 62, r2, r3, r4, r5]) + FzF zq [13, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_62 :
    ∀ r2, r2 < 64 → allowed (code3 13 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 62, r2, r3, r4, r5]) - hH (keyL [13, 62, r2, r3, r4, r5]) +
      hV (keyT [13, 62, r2, r3, r4, r5]) - hV (keyB [13, 62, r2, r3, r4, r5]) + FzF zq [13, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_62 = true := by decide +kernel
  simp only [chkB13_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB13_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 13 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [13, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 63, r2, r3, r4, r5]) - hH (keyL [13, 63, r2, r3, r4, r5]) +
      hV (keyT [13, 63, r2, r3, r4, r5]) - hV (keyB [13, 63, r2, r3, r4, r5]) + FzF zq [13, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk13_63 :
    ∀ r2, r2 < 64 → allowed (code3 13 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, 63, r2, r3, r4, r5]) - hH (keyL [13, 63, r2, r3, r4, r5]) +
      hV (keyT [13, 63, r2, r3, r4, r5]) - hV (keyB [13, 63, r2, r3, r4, r5]) + FzF zq [13, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB13_63 = true := by decide +kernel
  simp only [chkB13_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 13 satisfies the certificate inequality. -/
theorem chk13 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 13 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [13, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [13, r1, r2, r3, r4, r5]) - hH (keyL [13, r1, r2, r3, r4, r5]) +
      hV (keyT [13, r1, r2, r3, r4, r5]) - hV (keyB [13, r1, r2, r3, r4, r5]) + FzF zq [13, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk13_0
  · exact chk13_1
  · exact chk13_2
  · exact chk13_3
  · exact chk13_4
  · exact chk13_5
  · exact chk13_6
  · exact chk13_7
  · exact chk13_8
  · exact chk13_9
  · exact chk13_10
  · exact chk13_11
  · exact chk13_12
  · exact chk13_13
  · exact chk13_14
  · exact chk13_15
  · exact chk13_16
  · exact chk13_17
  · exact chk13_18
  · exact chk13_19
  · exact chk13_20
  · exact chk13_21
  · exact chk13_22
  · exact chk13_23
  · exact chk13_24
  · exact chk13_25
  · exact chk13_26
  · exact chk13_27
  · exact chk13_28
  · exact chk13_29
  · exact chk13_30
  · exact chk13_31
  · exact chk13_32
  · exact chk13_33
  · exact chk13_34
  · exact chk13_35
  · exact chk13_36
  · exact chk13_37
  · exact chk13_38
  · exact chk13_39
  · exact chk13_40
  · exact chk13_41
  · exact chk13_42
  · exact chk13_43
  · exact chk13_44
  · exact chk13_45
  · exact chk13_46
  · exact chk13_47
  · exact chk13_48
  · exact chk13_49
  · exact chk13_50
  · exact chk13_51
  · exact chk13_52
  · exact chk13_53
  · exact chk13_54
  · exact chk13_55
  · exact chk13_56
  · exact chk13_57
  · exact chk13_58
  · exact chk13_59
  · exact chk13_60
  · exact chk13_61
  · exact chk13_62
  · exact chk13_63

end ThinCoupled.Proto6
