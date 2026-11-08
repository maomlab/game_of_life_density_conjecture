import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB63_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 0, r2, r3, r4, r5]) - hH (keyL [63, 0, r2, r3, r4, r5]) +
      hV (keyT [63, 0, r2, r3, r4, r5]) - hV (keyB [63, 0, r2, r3, r4, r5]) + FzF zq [63, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_0 :
    ∀ r2, r2 < 64 → allowed (code3 63 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 0, r2, r3, r4, r5]) - hH (keyL [63, 0, r2, r3, r4, r5]) +
      hV (keyT [63, 0, r2, r3, r4, r5]) - hV (keyB [63, 0, r2, r3, r4, r5]) + FzF zq [63, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_0 = true := by decide +kernel
  simp only [chkB63_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 1, r2, r3, r4, r5]) - hH (keyL [63, 1, r2, r3, r4, r5]) +
      hV (keyT [63, 1, r2, r3, r4, r5]) - hV (keyB [63, 1, r2, r3, r4, r5]) + FzF zq [63, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_1 :
    ∀ r2, r2 < 64 → allowed (code3 63 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 1, r2, r3, r4, r5]) - hH (keyL [63, 1, r2, r3, r4, r5]) +
      hV (keyT [63, 1, r2, r3, r4, r5]) - hV (keyB [63, 1, r2, r3, r4, r5]) + FzF zq [63, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_1 = true := by decide +kernel
  simp only [chkB63_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 2, r2, r3, r4, r5]) - hH (keyL [63, 2, r2, r3, r4, r5]) +
      hV (keyT [63, 2, r2, r3, r4, r5]) - hV (keyB [63, 2, r2, r3, r4, r5]) + FzF zq [63, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_2 :
    ∀ r2, r2 < 64 → allowed (code3 63 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 2, r2, r3, r4, r5]) - hH (keyL [63, 2, r2, r3, r4, r5]) +
      hV (keyT [63, 2, r2, r3, r4, r5]) - hV (keyB [63, 2, r2, r3, r4, r5]) + FzF zq [63, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_2 = true := by decide +kernel
  simp only [chkB63_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 3, r2, r3, r4, r5]) - hH (keyL [63, 3, r2, r3, r4, r5]) +
      hV (keyT [63, 3, r2, r3, r4, r5]) - hV (keyB [63, 3, r2, r3, r4, r5]) + FzF zq [63, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_3 :
    ∀ r2, r2 < 64 → allowed (code3 63 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 3, r2, r3, r4, r5]) - hH (keyL [63, 3, r2, r3, r4, r5]) +
      hV (keyT [63, 3, r2, r3, r4, r5]) - hV (keyB [63, 3, r2, r3, r4, r5]) + FzF zq [63, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_3 = true := by decide +kernel
  simp only [chkB63_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 4, r2, r3, r4, r5]) - hH (keyL [63, 4, r2, r3, r4, r5]) +
      hV (keyT [63, 4, r2, r3, r4, r5]) - hV (keyB [63, 4, r2, r3, r4, r5]) + FzF zq [63, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_4 :
    ∀ r2, r2 < 64 → allowed (code3 63 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 4, r2, r3, r4, r5]) - hH (keyL [63, 4, r2, r3, r4, r5]) +
      hV (keyT [63, 4, r2, r3, r4, r5]) - hV (keyB [63, 4, r2, r3, r4, r5]) + FzF zq [63, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_4 = true := by decide +kernel
  simp only [chkB63_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 5, r2, r3, r4, r5]) - hH (keyL [63, 5, r2, r3, r4, r5]) +
      hV (keyT [63, 5, r2, r3, r4, r5]) - hV (keyB [63, 5, r2, r3, r4, r5]) + FzF zq [63, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_5 :
    ∀ r2, r2 < 64 → allowed (code3 63 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 5, r2, r3, r4, r5]) - hH (keyL [63, 5, r2, r3, r4, r5]) +
      hV (keyT [63, 5, r2, r3, r4, r5]) - hV (keyB [63, 5, r2, r3, r4, r5]) + FzF zq [63, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_5 = true := by decide +kernel
  simp only [chkB63_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 6, r2, r3, r4, r5]) - hH (keyL [63, 6, r2, r3, r4, r5]) +
      hV (keyT [63, 6, r2, r3, r4, r5]) - hV (keyB [63, 6, r2, r3, r4, r5]) + FzF zq [63, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_6 :
    ∀ r2, r2 < 64 → allowed (code3 63 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 6, r2, r3, r4, r5]) - hH (keyL [63, 6, r2, r3, r4, r5]) +
      hV (keyT [63, 6, r2, r3, r4, r5]) - hV (keyB [63, 6, r2, r3, r4, r5]) + FzF zq [63, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_6 = true := by decide +kernel
  simp only [chkB63_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 7, r2, r3, r4, r5]) - hH (keyL [63, 7, r2, r3, r4, r5]) +
      hV (keyT [63, 7, r2, r3, r4, r5]) - hV (keyB [63, 7, r2, r3, r4, r5]) + FzF zq [63, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_7 :
    ∀ r2, r2 < 64 → allowed (code3 63 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 7, r2, r3, r4, r5]) - hH (keyL [63, 7, r2, r3, r4, r5]) +
      hV (keyT [63, 7, r2, r3, r4, r5]) - hV (keyB [63, 7, r2, r3, r4, r5]) + FzF zq [63, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_7 = true := by decide +kernel
  simp only [chkB63_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 8, r2, r3, r4, r5]) - hH (keyL [63, 8, r2, r3, r4, r5]) +
      hV (keyT [63, 8, r2, r3, r4, r5]) - hV (keyB [63, 8, r2, r3, r4, r5]) + FzF zq [63, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_8 :
    ∀ r2, r2 < 64 → allowed (code3 63 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 8, r2, r3, r4, r5]) - hH (keyL [63, 8, r2, r3, r4, r5]) +
      hV (keyT [63, 8, r2, r3, r4, r5]) - hV (keyB [63, 8, r2, r3, r4, r5]) + FzF zq [63, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_8 = true := by decide +kernel
  simp only [chkB63_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 9, r2, r3, r4, r5]) - hH (keyL [63, 9, r2, r3, r4, r5]) +
      hV (keyT [63, 9, r2, r3, r4, r5]) - hV (keyB [63, 9, r2, r3, r4, r5]) + FzF zq [63, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_9 :
    ∀ r2, r2 < 64 → allowed (code3 63 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 9, r2, r3, r4, r5]) - hH (keyL [63, 9, r2, r3, r4, r5]) +
      hV (keyT [63, 9, r2, r3, r4, r5]) - hV (keyB [63, 9, r2, r3, r4, r5]) + FzF zq [63, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_9 = true := by decide +kernel
  simp only [chkB63_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 10, r2, r3, r4, r5]) - hH (keyL [63, 10, r2, r3, r4, r5]) +
      hV (keyT [63, 10, r2, r3, r4, r5]) - hV (keyB [63, 10, r2, r3, r4, r5]) + FzF zq [63, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_10 :
    ∀ r2, r2 < 64 → allowed (code3 63 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 10, r2, r3, r4, r5]) - hH (keyL [63, 10, r2, r3, r4, r5]) +
      hV (keyT [63, 10, r2, r3, r4, r5]) - hV (keyB [63, 10, r2, r3, r4, r5]) + FzF zq [63, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_10 = true := by decide +kernel
  simp only [chkB63_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 11, r2, r3, r4, r5]) - hH (keyL [63, 11, r2, r3, r4, r5]) +
      hV (keyT [63, 11, r2, r3, r4, r5]) - hV (keyB [63, 11, r2, r3, r4, r5]) + FzF zq [63, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_11 :
    ∀ r2, r2 < 64 → allowed (code3 63 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 11, r2, r3, r4, r5]) - hH (keyL [63, 11, r2, r3, r4, r5]) +
      hV (keyT [63, 11, r2, r3, r4, r5]) - hV (keyB [63, 11, r2, r3, r4, r5]) + FzF zq [63, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_11 = true := by decide +kernel
  simp only [chkB63_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 12, r2, r3, r4, r5]) - hH (keyL [63, 12, r2, r3, r4, r5]) +
      hV (keyT [63, 12, r2, r3, r4, r5]) - hV (keyB [63, 12, r2, r3, r4, r5]) + FzF zq [63, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_12 :
    ∀ r2, r2 < 64 → allowed (code3 63 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 12, r2, r3, r4, r5]) - hH (keyL [63, 12, r2, r3, r4, r5]) +
      hV (keyT [63, 12, r2, r3, r4, r5]) - hV (keyB [63, 12, r2, r3, r4, r5]) + FzF zq [63, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_12 = true := by decide +kernel
  simp only [chkB63_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 13, r2, r3, r4, r5]) - hH (keyL [63, 13, r2, r3, r4, r5]) +
      hV (keyT [63, 13, r2, r3, r4, r5]) - hV (keyB [63, 13, r2, r3, r4, r5]) + FzF zq [63, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_13 :
    ∀ r2, r2 < 64 → allowed (code3 63 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 13, r2, r3, r4, r5]) - hH (keyL [63, 13, r2, r3, r4, r5]) +
      hV (keyT [63, 13, r2, r3, r4, r5]) - hV (keyB [63, 13, r2, r3, r4, r5]) + FzF zq [63, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_13 = true := by decide +kernel
  simp only [chkB63_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 14, r2, r3, r4, r5]) - hH (keyL [63, 14, r2, r3, r4, r5]) +
      hV (keyT [63, 14, r2, r3, r4, r5]) - hV (keyB [63, 14, r2, r3, r4, r5]) + FzF zq [63, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_14 :
    ∀ r2, r2 < 64 → allowed (code3 63 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 14, r2, r3, r4, r5]) - hH (keyL [63, 14, r2, r3, r4, r5]) +
      hV (keyT [63, 14, r2, r3, r4, r5]) - hV (keyB [63, 14, r2, r3, r4, r5]) + FzF zq [63, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_14 = true := by decide +kernel
  simp only [chkB63_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 15, r2, r3, r4, r5]) - hH (keyL [63, 15, r2, r3, r4, r5]) +
      hV (keyT [63, 15, r2, r3, r4, r5]) - hV (keyB [63, 15, r2, r3, r4, r5]) + FzF zq [63, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_15 :
    ∀ r2, r2 < 64 → allowed (code3 63 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 15, r2, r3, r4, r5]) - hH (keyL [63, 15, r2, r3, r4, r5]) +
      hV (keyT [63, 15, r2, r3, r4, r5]) - hV (keyB [63, 15, r2, r3, r4, r5]) + FzF zq [63, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_15 = true := by decide +kernel
  simp only [chkB63_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 16, r2, r3, r4, r5]) - hH (keyL [63, 16, r2, r3, r4, r5]) +
      hV (keyT [63, 16, r2, r3, r4, r5]) - hV (keyB [63, 16, r2, r3, r4, r5]) + FzF zq [63, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_16 :
    ∀ r2, r2 < 64 → allowed (code3 63 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 16, r2, r3, r4, r5]) - hH (keyL [63, 16, r2, r3, r4, r5]) +
      hV (keyT [63, 16, r2, r3, r4, r5]) - hV (keyB [63, 16, r2, r3, r4, r5]) + FzF zq [63, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_16 = true := by decide +kernel
  simp only [chkB63_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 17, r2, r3, r4, r5]) - hH (keyL [63, 17, r2, r3, r4, r5]) +
      hV (keyT [63, 17, r2, r3, r4, r5]) - hV (keyB [63, 17, r2, r3, r4, r5]) + FzF zq [63, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_17 :
    ∀ r2, r2 < 64 → allowed (code3 63 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 17, r2, r3, r4, r5]) - hH (keyL [63, 17, r2, r3, r4, r5]) +
      hV (keyT [63, 17, r2, r3, r4, r5]) - hV (keyB [63, 17, r2, r3, r4, r5]) + FzF zq [63, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_17 = true := by decide +kernel
  simp only [chkB63_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 18, r2, r3, r4, r5]) - hH (keyL [63, 18, r2, r3, r4, r5]) +
      hV (keyT [63, 18, r2, r3, r4, r5]) - hV (keyB [63, 18, r2, r3, r4, r5]) + FzF zq [63, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_18 :
    ∀ r2, r2 < 64 → allowed (code3 63 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 18, r2, r3, r4, r5]) - hH (keyL [63, 18, r2, r3, r4, r5]) +
      hV (keyT [63, 18, r2, r3, r4, r5]) - hV (keyB [63, 18, r2, r3, r4, r5]) + FzF zq [63, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_18 = true := by decide +kernel
  simp only [chkB63_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 19, r2, r3, r4, r5]) - hH (keyL [63, 19, r2, r3, r4, r5]) +
      hV (keyT [63, 19, r2, r3, r4, r5]) - hV (keyB [63, 19, r2, r3, r4, r5]) + FzF zq [63, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_19 :
    ∀ r2, r2 < 64 → allowed (code3 63 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 19, r2, r3, r4, r5]) - hH (keyL [63, 19, r2, r3, r4, r5]) +
      hV (keyT [63, 19, r2, r3, r4, r5]) - hV (keyB [63, 19, r2, r3, r4, r5]) + FzF zq [63, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_19 = true := by decide +kernel
  simp only [chkB63_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 20, r2, r3, r4, r5]) - hH (keyL [63, 20, r2, r3, r4, r5]) +
      hV (keyT [63, 20, r2, r3, r4, r5]) - hV (keyB [63, 20, r2, r3, r4, r5]) + FzF zq [63, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_20 :
    ∀ r2, r2 < 64 → allowed (code3 63 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 20, r2, r3, r4, r5]) - hH (keyL [63, 20, r2, r3, r4, r5]) +
      hV (keyT [63, 20, r2, r3, r4, r5]) - hV (keyB [63, 20, r2, r3, r4, r5]) + FzF zq [63, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_20 = true := by decide +kernel
  simp only [chkB63_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 21, r2, r3, r4, r5]) - hH (keyL [63, 21, r2, r3, r4, r5]) +
      hV (keyT [63, 21, r2, r3, r4, r5]) - hV (keyB [63, 21, r2, r3, r4, r5]) + FzF zq [63, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_21 :
    ∀ r2, r2 < 64 → allowed (code3 63 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 21, r2, r3, r4, r5]) - hH (keyL [63, 21, r2, r3, r4, r5]) +
      hV (keyT [63, 21, r2, r3, r4, r5]) - hV (keyB [63, 21, r2, r3, r4, r5]) + FzF zq [63, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_21 = true := by decide +kernel
  simp only [chkB63_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 22, r2, r3, r4, r5]) - hH (keyL [63, 22, r2, r3, r4, r5]) +
      hV (keyT [63, 22, r2, r3, r4, r5]) - hV (keyB [63, 22, r2, r3, r4, r5]) + FzF zq [63, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_22 :
    ∀ r2, r2 < 64 → allowed (code3 63 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 22, r2, r3, r4, r5]) - hH (keyL [63, 22, r2, r3, r4, r5]) +
      hV (keyT [63, 22, r2, r3, r4, r5]) - hV (keyB [63, 22, r2, r3, r4, r5]) + FzF zq [63, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_22 = true := by decide +kernel
  simp only [chkB63_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 23, r2, r3, r4, r5]) - hH (keyL [63, 23, r2, r3, r4, r5]) +
      hV (keyT [63, 23, r2, r3, r4, r5]) - hV (keyB [63, 23, r2, r3, r4, r5]) + FzF zq [63, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_23 :
    ∀ r2, r2 < 64 → allowed (code3 63 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 23, r2, r3, r4, r5]) - hH (keyL [63, 23, r2, r3, r4, r5]) +
      hV (keyT [63, 23, r2, r3, r4, r5]) - hV (keyB [63, 23, r2, r3, r4, r5]) + FzF zq [63, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_23 = true := by decide +kernel
  simp only [chkB63_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 24, r2, r3, r4, r5]) - hH (keyL [63, 24, r2, r3, r4, r5]) +
      hV (keyT [63, 24, r2, r3, r4, r5]) - hV (keyB [63, 24, r2, r3, r4, r5]) + FzF zq [63, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_24 :
    ∀ r2, r2 < 64 → allowed (code3 63 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 24, r2, r3, r4, r5]) - hH (keyL [63, 24, r2, r3, r4, r5]) +
      hV (keyT [63, 24, r2, r3, r4, r5]) - hV (keyB [63, 24, r2, r3, r4, r5]) + FzF zq [63, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_24 = true := by decide +kernel
  simp only [chkB63_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 25, r2, r3, r4, r5]) - hH (keyL [63, 25, r2, r3, r4, r5]) +
      hV (keyT [63, 25, r2, r3, r4, r5]) - hV (keyB [63, 25, r2, r3, r4, r5]) + FzF zq [63, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_25 :
    ∀ r2, r2 < 64 → allowed (code3 63 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 25, r2, r3, r4, r5]) - hH (keyL [63, 25, r2, r3, r4, r5]) +
      hV (keyT [63, 25, r2, r3, r4, r5]) - hV (keyB [63, 25, r2, r3, r4, r5]) + FzF zq [63, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_25 = true := by decide +kernel
  simp only [chkB63_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 26, r2, r3, r4, r5]) - hH (keyL [63, 26, r2, r3, r4, r5]) +
      hV (keyT [63, 26, r2, r3, r4, r5]) - hV (keyB [63, 26, r2, r3, r4, r5]) + FzF zq [63, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_26 :
    ∀ r2, r2 < 64 → allowed (code3 63 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 26, r2, r3, r4, r5]) - hH (keyL [63, 26, r2, r3, r4, r5]) +
      hV (keyT [63, 26, r2, r3, r4, r5]) - hV (keyB [63, 26, r2, r3, r4, r5]) + FzF zq [63, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_26 = true := by decide +kernel
  simp only [chkB63_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 27, r2, r3, r4, r5]) - hH (keyL [63, 27, r2, r3, r4, r5]) +
      hV (keyT [63, 27, r2, r3, r4, r5]) - hV (keyB [63, 27, r2, r3, r4, r5]) + FzF zq [63, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_27 :
    ∀ r2, r2 < 64 → allowed (code3 63 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 27, r2, r3, r4, r5]) - hH (keyL [63, 27, r2, r3, r4, r5]) +
      hV (keyT [63, 27, r2, r3, r4, r5]) - hV (keyB [63, 27, r2, r3, r4, r5]) + FzF zq [63, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_27 = true := by decide +kernel
  simp only [chkB63_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 28, r2, r3, r4, r5]) - hH (keyL [63, 28, r2, r3, r4, r5]) +
      hV (keyT [63, 28, r2, r3, r4, r5]) - hV (keyB [63, 28, r2, r3, r4, r5]) + FzF zq [63, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_28 :
    ∀ r2, r2 < 64 → allowed (code3 63 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 28, r2, r3, r4, r5]) - hH (keyL [63, 28, r2, r3, r4, r5]) +
      hV (keyT [63, 28, r2, r3, r4, r5]) - hV (keyB [63, 28, r2, r3, r4, r5]) + FzF zq [63, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_28 = true := by decide +kernel
  simp only [chkB63_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 29, r2, r3, r4, r5]) - hH (keyL [63, 29, r2, r3, r4, r5]) +
      hV (keyT [63, 29, r2, r3, r4, r5]) - hV (keyB [63, 29, r2, r3, r4, r5]) + FzF zq [63, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_29 :
    ∀ r2, r2 < 64 → allowed (code3 63 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 29, r2, r3, r4, r5]) - hH (keyL [63, 29, r2, r3, r4, r5]) +
      hV (keyT [63, 29, r2, r3, r4, r5]) - hV (keyB [63, 29, r2, r3, r4, r5]) + FzF zq [63, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_29 = true := by decide +kernel
  simp only [chkB63_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 30, r2, r3, r4, r5]) - hH (keyL [63, 30, r2, r3, r4, r5]) +
      hV (keyT [63, 30, r2, r3, r4, r5]) - hV (keyB [63, 30, r2, r3, r4, r5]) + FzF zq [63, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_30 :
    ∀ r2, r2 < 64 → allowed (code3 63 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 30, r2, r3, r4, r5]) - hH (keyL [63, 30, r2, r3, r4, r5]) +
      hV (keyT [63, 30, r2, r3, r4, r5]) - hV (keyB [63, 30, r2, r3, r4, r5]) + FzF zq [63, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_30 = true := by decide +kernel
  simp only [chkB63_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 31, r2, r3, r4, r5]) - hH (keyL [63, 31, r2, r3, r4, r5]) +
      hV (keyT [63, 31, r2, r3, r4, r5]) - hV (keyB [63, 31, r2, r3, r4, r5]) + FzF zq [63, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_31 :
    ∀ r2, r2 < 64 → allowed (code3 63 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 31, r2, r3, r4, r5]) - hH (keyL [63, 31, r2, r3, r4, r5]) +
      hV (keyT [63, 31, r2, r3, r4, r5]) - hV (keyB [63, 31, r2, r3, r4, r5]) + FzF zq [63, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_31 = true := by decide +kernel
  simp only [chkB63_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 32, r2, r3, r4, r5]) - hH (keyL [63, 32, r2, r3, r4, r5]) +
      hV (keyT [63, 32, r2, r3, r4, r5]) - hV (keyB [63, 32, r2, r3, r4, r5]) + FzF zq [63, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_32 :
    ∀ r2, r2 < 64 → allowed (code3 63 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 32, r2, r3, r4, r5]) - hH (keyL [63, 32, r2, r3, r4, r5]) +
      hV (keyT [63, 32, r2, r3, r4, r5]) - hV (keyB [63, 32, r2, r3, r4, r5]) + FzF zq [63, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_32 = true := by decide +kernel
  simp only [chkB63_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 33, r2, r3, r4, r5]) - hH (keyL [63, 33, r2, r3, r4, r5]) +
      hV (keyT [63, 33, r2, r3, r4, r5]) - hV (keyB [63, 33, r2, r3, r4, r5]) + FzF zq [63, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_33 :
    ∀ r2, r2 < 64 → allowed (code3 63 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 33, r2, r3, r4, r5]) - hH (keyL [63, 33, r2, r3, r4, r5]) +
      hV (keyT [63, 33, r2, r3, r4, r5]) - hV (keyB [63, 33, r2, r3, r4, r5]) + FzF zq [63, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_33 = true := by decide +kernel
  simp only [chkB63_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 34, r2, r3, r4, r5]) - hH (keyL [63, 34, r2, r3, r4, r5]) +
      hV (keyT [63, 34, r2, r3, r4, r5]) - hV (keyB [63, 34, r2, r3, r4, r5]) + FzF zq [63, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_34 :
    ∀ r2, r2 < 64 → allowed (code3 63 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 34, r2, r3, r4, r5]) - hH (keyL [63, 34, r2, r3, r4, r5]) +
      hV (keyT [63, 34, r2, r3, r4, r5]) - hV (keyB [63, 34, r2, r3, r4, r5]) + FzF zq [63, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_34 = true := by decide +kernel
  simp only [chkB63_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 35, r2, r3, r4, r5]) - hH (keyL [63, 35, r2, r3, r4, r5]) +
      hV (keyT [63, 35, r2, r3, r4, r5]) - hV (keyB [63, 35, r2, r3, r4, r5]) + FzF zq [63, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_35 :
    ∀ r2, r2 < 64 → allowed (code3 63 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 35, r2, r3, r4, r5]) - hH (keyL [63, 35, r2, r3, r4, r5]) +
      hV (keyT [63, 35, r2, r3, r4, r5]) - hV (keyB [63, 35, r2, r3, r4, r5]) + FzF zq [63, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_35 = true := by decide +kernel
  simp only [chkB63_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 36, r2, r3, r4, r5]) - hH (keyL [63, 36, r2, r3, r4, r5]) +
      hV (keyT [63, 36, r2, r3, r4, r5]) - hV (keyB [63, 36, r2, r3, r4, r5]) + FzF zq [63, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_36 :
    ∀ r2, r2 < 64 → allowed (code3 63 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 36, r2, r3, r4, r5]) - hH (keyL [63, 36, r2, r3, r4, r5]) +
      hV (keyT [63, 36, r2, r3, r4, r5]) - hV (keyB [63, 36, r2, r3, r4, r5]) + FzF zq [63, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_36 = true := by decide +kernel
  simp only [chkB63_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 37, r2, r3, r4, r5]) - hH (keyL [63, 37, r2, r3, r4, r5]) +
      hV (keyT [63, 37, r2, r3, r4, r5]) - hV (keyB [63, 37, r2, r3, r4, r5]) + FzF zq [63, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_37 :
    ∀ r2, r2 < 64 → allowed (code3 63 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 37, r2, r3, r4, r5]) - hH (keyL [63, 37, r2, r3, r4, r5]) +
      hV (keyT [63, 37, r2, r3, r4, r5]) - hV (keyB [63, 37, r2, r3, r4, r5]) + FzF zq [63, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_37 = true := by decide +kernel
  simp only [chkB63_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 38, r2, r3, r4, r5]) - hH (keyL [63, 38, r2, r3, r4, r5]) +
      hV (keyT [63, 38, r2, r3, r4, r5]) - hV (keyB [63, 38, r2, r3, r4, r5]) + FzF zq [63, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_38 :
    ∀ r2, r2 < 64 → allowed (code3 63 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 38, r2, r3, r4, r5]) - hH (keyL [63, 38, r2, r3, r4, r5]) +
      hV (keyT [63, 38, r2, r3, r4, r5]) - hV (keyB [63, 38, r2, r3, r4, r5]) + FzF zq [63, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_38 = true := by decide +kernel
  simp only [chkB63_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 39, r2, r3, r4, r5]) - hH (keyL [63, 39, r2, r3, r4, r5]) +
      hV (keyT [63, 39, r2, r3, r4, r5]) - hV (keyB [63, 39, r2, r3, r4, r5]) + FzF zq [63, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_39 :
    ∀ r2, r2 < 64 → allowed (code3 63 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 39, r2, r3, r4, r5]) - hH (keyL [63, 39, r2, r3, r4, r5]) +
      hV (keyT [63, 39, r2, r3, r4, r5]) - hV (keyB [63, 39, r2, r3, r4, r5]) + FzF zq [63, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_39 = true := by decide +kernel
  simp only [chkB63_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 40, r2, r3, r4, r5]) - hH (keyL [63, 40, r2, r3, r4, r5]) +
      hV (keyT [63, 40, r2, r3, r4, r5]) - hV (keyB [63, 40, r2, r3, r4, r5]) + FzF zq [63, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_40 :
    ∀ r2, r2 < 64 → allowed (code3 63 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 40, r2, r3, r4, r5]) - hH (keyL [63, 40, r2, r3, r4, r5]) +
      hV (keyT [63, 40, r2, r3, r4, r5]) - hV (keyB [63, 40, r2, r3, r4, r5]) + FzF zq [63, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_40 = true := by decide +kernel
  simp only [chkB63_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 41, r2, r3, r4, r5]) - hH (keyL [63, 41, r2, r3, r4, r5]) +
      hV (keyT [63, 41, r2, r3, r4, r5]) - hV (keyB [63, 41, r2, r3, r4, r5]) + FzF zq [63, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_41 :
    ∀ r2, r2 < 64 → allowed (code3 63 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 41, r2, r3, r4, r5]) - hH (keyL [63, 41, r2, r3, r4, r5]) +
      hV (keyT [63, 41, r2, r3, r4, r5]) - hV (keyB [63, 41, r2, r3, r4, r5]) + FzF zq [63, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_41 = true := by decide +kernel
  simp only [chkB63_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 42, r2, r3, r4, r5]) - hH (keyL [63, 42, r2, r3, r4, r5]) +
      hV (keyT [63, 42, r2, r3, r4, r5]) - hV (keyB [63, 42, r2, r3, r4, r5]) + FzF zq [63, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_42 :
    ∀ r2, r2 < 64 → allowed (code3 63 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 42, r2, r3, r4, r5]) - hH (keyL [63, 42, r2, r3, r4, r5]) +
      hV (keyT [63, 42, r2, r3, r4, r5]) - hV (keyB [63, 42, r2, r3, r4, r5]) + FzF zq [63, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_42 = true := by decide +kernel
  simp only [chkB63_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 43, r2, r3, r4, r5]) - hH (keyL [63, 43, r2, r3, r4, r5]) +
      hV (keyT [63, 43, r2, r3, r4, r5]) - hV (keyB [63, 43, r2, r3, r4, r5]) + FzF zq [63, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_43 :
    ∀ r2, r2 < 64 → allowed (code3 63 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 43, r2, r3, r4, r5]) - hH (keyL [63, 43, r2, r3, r4, r5]) +
      hV (keyT [63, 43, r2, r3, r4, r5]) - hV (keyB [63, 43, r2, r3, r4, r5]) + FzF zq [63, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_43 = true := by decide +kernel
  simp only [chkB63_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 44, r2, r3, r4, r5]) - hH (keyL [63, 44, r2, r3, r4, r5]) +
      hV (keyT [63, 44, r2, r3, r4, r5]) - hV (keyB [63, 44, r2, r3, r4, r5]) + FzF zq [63, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_44 :
    ∀ r2, r2 < 64 → allowed (code3 63 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 44, r2, r3, r4, r5]) - hH (keyL [63, 44, r2, r3, r4, r5]) +
      hV (keyT [63, 44, r2, r3, r4, r5]) - hV (keyB [63, 44, r2, r3, r4, r5]) + FzF zq [63, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_44 = true := by decide +kernel
  simp only [chkB63_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 45, r2, r3, r4, r5]) - hH (keyL [63, 45, r2, r3, r4, r5]) +
      hV (keyT [63, 45, r2, r3, r4, r5]) - hV (keyB [63, 45, r2, r3, r4, r5]) + FzF zq [63, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_45 :
    ∀ r2, r2 < 64 → allowed (code3 63 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 45, r2, r3, r4, r5]) - hH (keyL [63, 45, r2, r3, r4, r5]) +
      hV (keyT [63, 45, r2, r3, r4, r5]) - hV (keyB [63, 45, r2, r3, r4, r5]) + FzF zq [63, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_45 = true := by decide +kernel
  simp only [chkB63_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 46, r2, r3, r4, r5]) - hH (keyL [63, 46, r2, r3, r4, r5]) +
      hV (keyT [63, 46, r2, r3, r4, r5]) - hV (keyB [63, 46, r2, r3, r4, r5]) + FzF zq [63, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_46 :
    ∀ r2, r2 < 64 → allowed (code3 63 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 46, r2, r3, r4, r5]) - hH (keyL [63, 46, r2, r3, r4, r5]) +
      hV (keyT [63, 46, r2, r3, r4, r5]) - hV (keyB [63, 46, r2, r3, r4, r5]) + FzF zq [63, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_46 = true := by decide +kernel
  simp only [chkB63_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 47, r2, r3, r4, r5]) - hH (keyL [63, 47, r2, r3, r4, r5]) +
      hV (keyT [63, 47, r2, r3, r4, r5]) - hV (keyB [63, 47, r2, r3, r4, r5]) + FzF zq [63, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_47 :
    ∀ r2, r2 < 64 → allowed (code3 63 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 47, r2, r3, r4, r5]) - hH (keyL [63, 47, r2, r3, r4, r5]) +
      hV (keyT [63, 47, r2, r3, r4, r5]) - hV (keyB [63, 47, r2, r3, r4, r5]) + FzF zq [63, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_47 = true := by decide +kernel
  simp only [chkB63_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 48, r2, r3, r4, r5]) - hH (keyL [63, 48, r2, r3, r4, r5]) +
      hV (keyT [63, 48, r2, r3, r4, r5]) - hV (keyB [63, 48, r2, r3, r4, r5]) + FzF zq [63, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_48 :
    ∀ r2, r2 < 64 → allowed (code3 63 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 48, r2, r3, r4, r5]) - hH (keyL [63, 48, r2, r3, r4, r5]) +
      hV (keyT [63, 48, r2, r3, r4, r5]) - hV (keyB [63, 48, r2, r3, r4, r5]) + FzF zq [63, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_48 = true := by decide +kernel
  simp only [chkB63_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 49, r2, r3, r4, r5]) - hH (keyL [63, 49, r2, r3, r4, r5]) +
      hV (keyT [63, 49, r2, r3, r4, r5]) - hV (keyB [63, 49, r2, r3, r4, r5]) + FzF zq [63, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_49 :
    ∀ r2, r2 < 64 → allowed (code3 63 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 49, r2, r3, r4, r5]) - hH (keyL [63, 49, r2, r3, r4, r5]) +
      hV (keyT [63, 49, r2, r3, r4, r5]) - hV (keyB [63, 49, r2, r3, r4, r5]) + FzF zq [63, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_49 = true := by decide +kernel
  simp only [chkB63_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 50, r2, r3, r4, r5]) - hH (keyL [63, 50, r2, r3, r4, r5]) +
      hV (keyT [63, 50, r2, r3, r4, r5]) - hV (keyB [63, 50, r2, r3, r4, r5]) + FzF zq [63, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_50 :
    ∀ r2, r2 < 64 → allowed (code3 63 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 50, r2, r3, r4, r5]) - hH (keyL [63, 50, r2, r3, r4, r5]) +
      hV (keyT [63, 50, r2, r3, r4, r5]) - hV (keyB [63, 50, r2, r3, r4, r5]) + FzF zq [63, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_50 = true := by decide +kernel
  simp only [chkB63_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 51, r2, r3, r4, r5]) - hH (keyL [63, 51, r2, r3, r4, r5]) +
      hV (keyT [63, 51, r2, r3, r4, r5]) - hV (keyB [63, 51, r2, r3, r4, r5]) + FzF zq [63, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_51 :
    ∀ r2, r2 < 64 → allowed (code3 63 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 51, r2, r3, r4, r5]) - hH (keyL [63, 51, r2, r3, r4, r5]) +
      hV (keyT [63, 51, r2, r3, r4, r5]) - hV (keyB [63, 51, r2, r3, r4, r5]) + FzF zq [63, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_51 = true := by decide +kernel
  simp only [chkB63_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 52, r2, r3, r4, r5]) - hH (keyL [63, 52, r2, r3, r4, r5]) +
      hV (keyT [63, 52, r2, r3, r4, r5]) - hV (keyB [63, 52, r2, r3, r4, r5]) + FzF zq [63, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_52 :
    ∀ r2, r2 < 64 → allowed (code3 63 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 52, r2, r3, r4, r5]) - hH (keyL [63, 52, r2, r3, r4, r5]) +
      hV (keyT [63, 52, r2, r3, r4, r5]) - hV (keyB [63, 52, r2, r3, r4, r5]) + FzF zq [63, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_52 = true := by decide +kernel
  simp only [chkB63_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 53, r2, r3, r4, r5]) - hH (keyL [63, 53, r2, r3, r4, r5]) +
      hV (keyT [63, 53, r2, r3, r4, r5]) - hV (keyB [63, 53, r2, r3, r4, r5]) + FzF zq [63, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_53 :
    ∀ r2, r2 < 64 → allowed (code3 63 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 53, r2, r3, r4, r5]) - hH (keyL [63, 53, r2, r3, r4, r5]) +
      hV (keyT [63, 53, r2, r3, r4, r5]) - hV (keyB [63, 53, r2, r3, r4, r5]) + FzF zq [63, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_53 = true := by decide +kernel
  simp only [chkB63_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 54, r2, r3, r4, r5]) - hH (keyL [63, 54, r2, r3, r4, r5]) +
      hV (keyT [63, 54, r2, r3, r4, r5]) - hV (keyB [63, 54, r2, r3, r4, r5]) + FzF zq [63, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_54 :
    ∀ r2, r2 < 64 → allowed (code3 63 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 54, r2, r3, r4, r5]) - hH (keyL [63, 54, r2, r3, r4, r5]) +
      hV (keyT [63, 54, r2, r3, r4, r5]) - hV (keyB [63, 54, r2, r3, r4, r5]) + FzF zq [63, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_54 = true := by decide +kernel
  simp only [chkB63_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 55, r2, r3, r4, r5]) - hH (keyL [63, 55, r2, r3, r4, r5]) +
      hV (keyT [63, 55, r2, r3, r4, r5]) - hV (keyB [63, 55, r2, r3, r4, r5]) + FzF zq [63, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_55 :
    ∀ r2, r2 < 64 → allowed (code3 63 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 55, r2, r3, r4, r5]) - hH (keyL [63, 55, r2, r3, r4, r5]) +
      hV (keyT [63, 55, r2, r3, r4, r5]) - hV (keyB [63, 55, r2, r3, r4, r5]) + FzF zq [63, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_55 = true := by decide +kernel
  simp only [chkB63_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 56, r2, r3, r4, r5]) - hH (keyL [63, 56, r2, r3, r4, r5]) +
      hV (keyT [63, 56, r2, r3, r4, r5]) - hV (keyB [63, 56, r2, r3, r4, r5]) + FzF zq [63, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_56 :
    ∀ r2, r2 < 64 → allowed (code3 63 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 56, r2, r3, r4, r5]) - hH (keyL [63, 56, r2, r3, r4, r5]) +
      hV (keyT [63, 56, r2, r3, r4, r5]) - hV (keyB [63, 56, r2, r3, r4, r5]) + FzF zq [63, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_56 = true := by decide +kernel
  simp only [chkB63_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 57, r2, r3, r4, r5]) - hH (keyL [63, 57, r2, r3, r4, r5]) +
      hV (keyT [63, 57, r2, r3, r4, r5]) - hV (keyB [63, 57, r2, r3, r4, r5]) + FzF zq [63, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_57 :
    ∀ r2, r2 < 64 → allowed (code3 63 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 57, r2, r3, r4, r5]) - hH (keyL [63, 57, r2, r3, r4, r5]) +
      hV (keyT [63, 57, r2, r3, r4, r5]) - hV (keyB [63, 57, r2, r3, r4, r5]) + FzF zq [63, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_57 = true := by decide +kernel
  simp only [chkB63_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 58, r2, r3, r4, r5]) - hH (keyL [63, 58, r2, r3, r4, r5]) +
      hV (keyT [63, 58, r2, r3, r4, r5]) - hV (keyB [63, 58, r2, r3, r4, r5]) + FzF zq [63, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_58 :
    ∀ r2, r2 < 64 → allowed (code3 63 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 58, r2, r3, r4, r5]) - hH (keyL [63, 58, r2, r3, r4, r5]) +
      hV (keyT [63, 58, r2, r3, r4, r5]) - hV (keyB [63, 58, r2, r3, r4, r5]) + FzF zq [63, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_58 = true := by decide +kernel
  simp only [chkB63_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 59, r2, r3, r4, r5]) - hH (keyL [63, 59, r2, r3, r4, r5]) +
      hV (keyT [63, 59, r2, r3, r4, r5]) - hV (keyB [63, 59, r2, r3, r4, r5]) + FzF zq [63, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_59 :
    ∀ r2, r2 < 64 → allowed (code3 63 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 59, r2, r3, r4, r5]) - hH (keyL [63, 59, r2, r3, r4, r5]) +
      hV (keyT [63, 59, r2, r3, r4, r5]) - hV (keyB [63, 59, r2, r3, r4, r5]) + FzF zq [63, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_59 = true := by decide +kernel
  simp only [chkB63_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 60, r2, r3, r4, r5]) - hH (keyL [63, 60, r2, r3, r4, r5]) +
      hV (keyT [63, 60, r2, r3, r4, r5]) - hV (keyB [63, 60, r2, r3, r4, r5]) + FzF zq [63, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_60 :
    ∀ r2, r2 < 64 → allowed (code3 63 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 60, r2, r3, r4, r5]) - hH (keyL [63, 60, r2, r3, r4, r5]) +
      hV (keyT [63, 60, r2, r3, r4, r5]) - hV (keyB [63, 60, r2, r3, r4, r5]) + FzF zq [63, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_60 = true := by decide +kernel
  simp only [chkB63_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 61, r2, r3, r4, r5]) - hH (keyL [63, 61, r2, r3, r4, r5]) +
      hV (keyT [63, 61, r2, r3, r4, r5]) - hV (keyB [63, 61, r2, r3, r4, r5]) + FzF zq [63, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_61 :
    ∀ r2, r2 < 64 → allowed (code3 63 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 61, r2, r3, r4, r5]) - hH (keyL [63, 61, r2, r3, r4, r5]) +
      hV (keyT [63, 61, r2, r3, r4, r5]) - hV (keyB [63, 61, r2, r3, r4, r5]) + FzF zq [63, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_61 = true := by decide +kernel
  simp only [chkB63_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 62, r2, r3, r4, r5]) - hH (keyL [63, 62, r2, r3, r4, r5]) +
      hV (keyT [63, 62, r2, r3, r4, r5]) - hV (keyB [63, 62, r2, r3, r4, r5]) + FzF zq [63, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_62 :
    ∀ r2, r2 < 64 → allowed (code3 63 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 62, r2, r3, r4, r5]) - hH (keyL [63, 62, r2, r3, r4, r5]) +
      hV (keyT [63, 62, r2, r3, r4, r5]) - hV (keyB [63, 62, r2, r3, r4, r5]) + FzF zq [63, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_62 = true := by decide +kernel
  simp only [chkB63_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB63_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 63 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [63, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 63, r2, r3, r4, r5]) - hH (keyL [63, 63, r2, r3, r4, r5]) +
      hV (keyT [63, 63, r2, r3, r4, r5]) - hV (keyB [63, 63, r2, r3, r4, r5]) + FzF zq [63, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk63_63 :
    ∀ r2, r2 < 64 → allowed (code3 63 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, 63, r2, r3, r4, r5]) - hH (keyL [63, 63, r2, r3, r4, r5]) +
      hV (keyT [63, 63, r2, r3, r4, r5]) - hV (keyB [63, 63, r2, r3, r4, r5]) + FzF zq [63, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB63_63 = true := by decide +kernel
  simp only [chkB63_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 63 satisfies the certificate inequality. -/
theorem chk63 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 63 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [63, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [63, r1, r2, r3, r4, r5]) - hH (keyL [63, r1, r2, r3, r4, r5]) +
      hV (keyT [63, r1, r2, r3, r4, r5]) - hV (keyB [63, r1, r2, r3, r4, r5]) + FzF zq [63, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk63_0
  · exact chk63_1
  · exact chk63_2
  · exact chk63_3
  · exact chk63_4
  · exact chk63_5
  · exact chk63_6
  · exact chk63_7
  · exact chk63_8
  · exact chk63_9
  · exact chk63_10
  · exact chk63_11
  · exact chk63_12
  · exact chk63_13
  · exact chk63_14
  · exact chk63_15
  · exact chk63_16
  · exact chk63_17
  · exact chk63_18
  · exact chk63_19
  · exact chk63_20
  · exact chk63_21
  · exact chk63_22
  · exact chk63_23
  · exact chk63_24
  · exact chk63_25
  · exact chk63_26
  · exact chk63_27
  · exact chk63_28
  · exact chk63_29
  · exact chk63_30
  · exact chk63_31
  · exact chk63_32
  · exact chk63_33
  · exact chk63_34
  · exact chk63_35
  · exact chk63_36
  · exact chk63_37
  · exact chk63_38
  · exact chk63_39
  · exact chk63_40
  · exact chk63_41
  · exact chk63_42
  · exact chk63_43
  · exact chk63_44
  · exact chk63_45
  · exact chk63_46
  · exact chk63_47
  · exact chk63_48
  · exact chk63_49
  · exact chk63_50
  · exact chk63_51
  · exact chk63_52
  · exact chk63_53
  · exact chk63_54
  · exact chk63_55
  · exact chk63_56
  · exact chk63_57
  · exact chk63_58
  · exact chk63_59
  · exact chk63_60
  · exact chk63_61
  · exact chk63_62
  · exact chk63_63

end ThinCoupled.Proto6
