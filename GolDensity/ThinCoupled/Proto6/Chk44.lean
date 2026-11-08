import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB44_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 0, r2, r3, r4, r5]) - hH (keyL [44, 0, r2, r3, r4, r5]) +
      hV (keyT [44, 0, r2, r3, r4, r5]) - hV (keyB [44, 0, r2, r3, r4, r5]) + FzF zq [44, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_0 :
    ∀ r2, r2 < 64 → allowed (code3 44 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 0, r2, r3, r4, r5]) - hH (keyL [44, 0, r2, r3, r4, r5]) +
      hV (keyT [44, 0, r2, r3, r4, r5]) - hV (keyB [44, 0, r2, r3, r4, r5]) + FzF zq [44, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_0 = true := by decide +kernel
  simp only [chkB44_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 1, r2, r3, r4, r5]) - hH (keyL [44, 1, r2, r3, r4, r5]) +
      hV (keyT [44, 1, r2, r3, r4, r5]) - hV (keyB [44, 1, r2, r3, r4, r5]) + FzF zq [44, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_1 :
    ∀ r2, r2 < 64 → allowed (code3 44 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 1, r2, r3, r4, r5]) - hH (keyL [44, 1, r2, r3, r4, r5]) +
      hV (keyT [44, 1, r2, r3, r4, r5]) - hV (keyB [44, 1, r2, r3, r4, r5]) + FzF zq [44, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_1 = true := by decide +kernel
  simp only [chkB44_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 2, r2, r3, r4, r5]) - hH (keyL [44, 2, r2, r3, r4, r5]) +
      hV (keyT [44, 2, r2, r3, r4, r5]) - hV (keyB [44, 2, r2, r3, r4, r5]) + FzF zq [44, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_2 :
    ∀ r2, r2 < 64 → allowed (code3 44 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 2, r2, r3, r4, r5]) - hH (keyL [44, 2, r2, r3, r4, r5]) +
      hV (keyT [44, 2, r2, r3, r4, r5]) - hV (keyB [44, 2, r2, r3, r4, r5]) + FzF zq [44, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_2 = true := by decide +kernel
  simp only [chkB44_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 3, r2, r3, r4, r5]) - hH (keyL [44, 3, r2, r3, r4, r5]) +
      hV (keyT [44, 3, r2, r3, r4, r5]) - hV (keyB [44, 3, r2, r3, r4, r5]) + FzF zq [44, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_3 :
    ∀ r2, r2 < 64 → allowed (code3 44 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 3, r2, r3, r4, r5]) - hH (keyL [44, 3, r2, r3, r4, r5]) +
      hV (keyT [44, 3, r2, r3, r4, r5]) - hV (keyB [44, 3, r2, r3, r4, r5]) + FzF zq [44, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_3 = true := by decide +kernel
  simp only [chkB44_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 4, r2, r3, r4, r5]) - hH (keyL [44, 4, r2, r3, r4, r5]) +
      hV (keyT [44, 4, r2, r3, r4, r5]) - hV (keyB [44, 4, r2, r3, r4, r5]) + FzF zq [44, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_4 :
    ∀ r2, r2 < 64 → allowed (code3 44 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 4, r2, r3, r4, r5]) - hH (keyL [44, 4, r2, r3, r4, r5]) +
      hV (keyT [44, 4, r2, r3, r4, r5]) - hV (keyB [44, 4, r2, r3, r4, r5]) + FzF zq [44, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_4 = true := by decide +kernel
  simp only [chkB44_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 5, r2, r3, r4, r5]) - hH (keyL [44, 5, r2, r3, r4, r5]) +
      hV (keyT [44, 5, r2, r3, r4, r5]) - hV (keyB [44, 5, r2, r3, r4, r5]) + FzF zq [44, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_5 :
    ∀ r2, r2 < 64 → allowed (code3 44 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 5, r2, r3, r4, r5]) - hH (keyL [44, 5, r2, r3, r4, r5]) +
      hV (keyT [44, 5, r2, r3, r4, r5]) - hV (keyB [44, 5, r2, r3, r4, r5]) + FzF zq [44, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_5 = true := by decide +kernel
  simp only [chkB44_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 6, r2, r3, r4, r5]) - hH (keyL [44, 6, r2, r3, r4, r5]) +
      hV (keyT [44, 6, r2, r3, r4, r5]) - hV (keyB [44, 6, r2, r3, r4, r5]) + FzF zq [44, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_6 :
    ∀ r2, r2 < 64 → allowed (code3 44 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 6, r2, r3, r4, r5]) - hH (keyL [44, 6, r2, r3, r4, r5]) +
      hV (keyT [44, 6, r2, r3, r4, r5]) - hV (keyB [44, 6, r2, r3, r4, r5]) + FzF zq [44, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_6 = true := by decide +kernel
  simp only [chkB44_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 7, r2, r3, r4, r5]) - hH (keyL [44, 7, r2, r3, r4, r5]) +
      hV (keyT [44, 7, r2, r3, r4, r5]) - hV (keyB [44, 7, r2, r3, r4, r5]) + FzF zq [44, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_7 :
    ∀ r2, r2 < 64 → allowed (code3 44 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 7, r2, r3, r4, r5]) - hH (keyL [44, 7, r2, r3, r4, r5]) +
      hV (keyT [44, 7, r2, r3, r4, r5]) - hV (keyB [44, 7, r2, r3, r4, r5]) + FzF zq [44, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_7 = true := by decide +kernel
  simp only [chkB44_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 8, r2, r3, r4, r5]) - hH (keyL [44, 8, r2, r3, r4, r5]) +
      hV (keyT [44, 8, r2, r3, r4, r5]) - hV (keyB [44, 8, r2, r3, r4, r5]) + FzF zq [44, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_8 :
    ∀ r2, r2 < 64 → allowed (code3 44 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 8, r2, r3, r4, r5]) - hH (keyL [44, 8, r2, r3, r4, r5]) +
      hV (keyT [44, 8, r2, r3, r4, r5]) - hV (keyB [44, 8, r2, r3, r4, r5]) + FzF zq [44, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_8 = true := by decide +kernel
  simp only [chkB44_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 9, r2, r3, r4, r5]) - hH (keyL [44, 9, r2, r3, r4, r5]) +
      hV (keyT [44, 9, r2, r3, r4, r5]) - hV (keyB [44, 9, r2, r3, r4, r5]) + FzF zq [44, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_9 :
    ∀ r2, r2 < 64 → allowed (code3 44 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 9, r2, r3, r4, r5]) - hH (keyL [44, 9, r2, r3, r4, r5]) +
      hV (keyT [44, 9, r2, r3, r4, r5]) - hV (keyB [44, 9, r2, r3, r4, r5]) + FzF zq [44, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_9 = true := by decide +kernel
  simp only [chkB44_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 10, r2, r3, r4, r5]) - hH (keyL [44, 10, r2, r3, r4, r5]) +
      hV (keyT [44, 10, r2, r3, r4, r5]) - hV (keyB [44, 10, r2, r3, r4, r5]) + FzF zq [44, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_10 :
    ∀ r2, r2 < 64 → allowed (code3 44 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 10, r2, r3, r4, r5]) - hH (keyL [44, 10, r2, r3, r4, r5]) +
      hV (keyT [44, 10, r2, r3, r4, r5]) - hV (keyB [44, 10, r2, r3, r4, r5]) + FzF zq [44, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_10 = true := by decide +kernel
  simp only [chkB44_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 11, r2, r3, r4, r5]) - hH (keyL [44, 11, r2, r3, r4, r5]) +
      hV (keyT [44, 11, r2, r3, r4, r5]) - hV (keyB [44, 11, r2, r3, r4, r5]) + FzF zq [44, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_11 :
    ∀ r2, r2 < 64 → allowed (code3 44 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 11, r2, r3, r4, r5]) - hH (keyL [44, 11, r2, r3, r4, r5]) +
      hV (keyT [44, 11, r2, r3, r4, r5]) - hV (keyB [44, 11, r2, r3, r4, r5]) + FzF zq [44, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_11 = true := by decide +kernel
  simp only [chkB44_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 12, r2, r3, r4, r5]) - hH (keyL [44, 12, r2, r3, r4, r5]) +
      hV (keyT [44, 12, r2, r3, r4, r5]) - hV (keyB [44, 12, r2, r3, r4, r5]) + FzF zq [44, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_12 :
    ∀ r2, r2 < 64 → allowed (code3 44 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 12, r2, r3, r4, r5]) - hH (keyL [44, 12, r2, r3, r4, r5]) +
      hV (keyT [44, 12, r2, r3, r4, r5]) - hV (keyB [44, 12, r2, r3, r4, r5]) + FzF zq [44, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_12 = true := by decide +kernel
  simp only [chkB44_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 13, r2, r3, r4, r5]) - hH (keyL [44, 13, r2, r3, r4, r5]) +
      hV (keyT [44, 13, r2, r3, r4, r5]) - hV (keyB [44, 13, r2, r3, r4, r5]) + FzF zq [44, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_13 :
    ∀ r2, r2 < 64 → allowed (code3 44 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 13, r2, r3, r4, r5]) - hH (keyL [44, 13, r2, r3, r4, r5]) +
      hV (keyT [44, 13, r2, r3, r4, r5]) - hV (keyB [44, 13, r2, r3, r4, r5]) + FzF zq [44, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_13 = true := by decide +kernel
  simp only [chkB44_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 14, r2, r3, r4, r5]) - hH (keyL [44, 14, r2, r3, r4, r5]) +
      hV (keyT [44, 14, r2, r3, r4, r5]) - hV (keyB [44, 14, r2, r3, r4, r5]) + FzF zq [44, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_14 :
    ∀ r2, r2 < 64 → allowed (code3 44 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 14, r2, r3, r4, r5]) - hH (keyL [44, 14, r2, r3, r4, r5]) +
      hV (keyT [44, 14, r2, r3, r4, r5]) - hV (keyB [44, 14, r2, r3, r4, r5]) + FzF zq [44, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_14 = true := by decide +kernel
  simp only [chkB44_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 15, r2, r3, r4, r5]) - hH (keyL [44, 15, r2, r3, r4, r5]) +
      hV (keyT [44, 15, r2, r3, r4, r5]) - hV (keyB [44, 15, r2, r3, r4, r5]) + FzF zq [44, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_15 :
    ∀ r2, r2 < 64 → allowed (code3 44 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 15, r2, r3, r4, r5]) - hH (keyL [44, 15, r2, r3, r4, r5]) +
      hV (keyT [44, 15, r2, r3, r4, r5]) - hV (keyB [44, 15, r2, r3, r4, r5]) + FzF zq [44, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_15 = true := by decide +kernel
  simp only [chkB44_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 16, r2, r3, r4, r5]) - hH (keyL [44, 16, r2, r3, r4, r5]) +
      hV (keyT [44, 16, r2, r3, r4, r5]) - hV (keyB [44, 16, r2, r3, r4, r5]) + FzF zq [44, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_16 :
    ∀ r2, r2 < 64 → allowed (code3 44 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 16, r2, r3, r4, r5]) - hH (keyL [44, 16, r2, r3, r4, r5]) +
      hV (keyT [44, 16, r2, r3, r4, r5]) - hV (keyB [44, 16, r2, r3, r4, r5]) + FzF zq [44, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_16 = true := by decide +kernel
  simp only [chkB44_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 17, r2, r3, r4, r5]) - hH (keyL [44, 17, r2, r3, r4, r5]) +
      hV (keyT [44, 17, r2, r3, r4, r5]) - hV (keyB [44, 17, r2, r3, r4, r5]) + FzF zq [44, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_17 :
    ∀ r2, r2 < 64 → allowed (code3 44 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 17, r2, r3, r4, r5]) - hH (keyL [44, 17, r2, r3, r4, r5]) +
      hV (keyT [44, 17, r2, r3, r4, r5]) - hV (keyB [44, 17, r2, r3, r4, r5]) + FzF zq [44, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_17 = true := by decide +kernel
  simp only [chkB44_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 18, r2, r3, r4, r5]) - hH (keyL [44, 18, r2, r3, r4, r5]) +
      hV (keyT [44, 18, r2, r3, r4, r5]) - hV (keyB [44, 18, r2, r3, r4, r5]) + FzF zq [44, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_18 :
    ∀ r2, r2 < 64 → allowed (code3 44 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 18, r2, r3, r4, r5]) - hH (keyL [44, 18, r2, r3, r4, r5]) +
      hV (keyT [44, 18, r2, r3, r4, r5]) - hV (keyB [44, 18, r2, r3, r4, r5]) + FzF zq [44, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_18 = true := by decide +kernel
  simp only [chkB44_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 19, r2, r3, r4, r5]) - hH (keyL [44, 19, r2, r3, r4, r5]) +
      hV (keyT [44, 19, r2, r3, r4, r5]) - hV (keyB [44, 19, r2, r3, r4, r5]) + FzF zq [44, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_19 :
    ∀ r2, r2 < 64 → allowed (code3 44 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 19, r2, r3, r4, r5]) - hH (keyL [44, 19, r2, r3, r4, r5]) +
      hV (keyT [44, 19, r2, r3, r4, r5]) - hV (keyB [44, 19, r2, r3, r4, r5]) + FzF zq [44, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_19 = true := by decide +kernel
  simp only [chkB44_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 20, r2, r3, r4, r5]) - hH (keyL [44, 20, r2, r3, r4, r5]) +
      hV (keyT [44, 20, r2, r3, r4, r5]) - hV (keyB [44, 20, r2, r3, r4, r5]) + FzF zq [44, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_20 :
    ∀ r2, r2 < 64 → allowed (code3 44 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 20, r2, r3, r4, r5]) - hH (keyL [44, 20, r2, r3, r4, r5]) +
      hV (keyT [44, 20, r2, r3, r4, r5]) - hV (keyB [44, 20, r2, r3, r4, r5]) + FzF zq [44, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_20 = true := by decide +kernel
  simp only [chkB44_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 21, r2, r3, r4, r5]) - hH (keyL [44, 21, r2, r3, r4, r5]) +
      hV (keyT [44, 21, r2, r3, r4, r5]) - hV (keyB [44, 21, r2, r3, r4, r5]) + FzF zq [44, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_21 :
    ∀ r2, r2 < 64 → allowed (code3 44 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 21, r2, r3, r4, r5]) - hH (keyL [44, 21, r2, r3, r4, r5]) +
      hV (keyT [44, 21, r2, r3, r4, r5]) - hV (keyB [44, 21, r2, r3, r4, r5]) + FzF zq [44, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_21 = true := by decide +kernel
  simp only [chkB44_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 22, r2, r3, r4, r5]) - hH (keyL [44, 22, r2, r3, r4, r5]) +
      hV (keyT [44, 22, r2, r3, r4, r5]) - hV (keyB [44, 22, r2, r3, r4, r5]) + FzF zq [44, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_22 :
    ∀ r2, r2 < 64 → allowed (code3 44 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 22, r2, r3, r4, r5]) - hH (keyL [44, 22, r2, r3, r4, r5]) +
      hV (keyT [44, 22, r2, r3, r4, r5]) - hV (keyB [44, 22, r2, r3, r4, r5]) + FzF zq [44, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_22 = true := by decide +kernel
  simp only [chkB44_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 23, r2, r3, r4, r5]) - hH (keyL [44, 23, r2, r3, r4, r5]) +
      hV (keyT [44, 23, r2, r3, r4, r5]) - hV (keyB [44, 23, r2, r3, r4, r5]) + FzF zq [44, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_23 :
    ∀ r2, r2 < 64 → allowed (code3 44 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 23, r2, r3, r4, r5]) - hH (keyL [44, 23, r2, r3, r4, r5]) +
      hV (keyT [44, 23, r2, r3, r4, r5]) - hV (keyB [44, 23, r2, r3, r4, r5]) + FzF zq [44, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_23 = true := by decide +kernel
  simp only [chkB44_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 24, r2, r3, r4, r5]) - hH (keyL [44, 24, r2, r3, r4, r5]) +
      hV (keyT [44, 24, r2, r3, r4, r5]) - hV (keyB [44, 24, r2, r3, r4, r5]) + FzF zq [44, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_24 :
    ∀ r2, r2 < 64 → allowed (code3 44 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 24, r2, r3, r4, r5]) - hH (keyL [44, 24, r2, r3, r4, r5]) +
      hV (keyT [44, 24, r2, r3, r4, r5]) - hV (keyB [44, 24, r2, r3, r4, r5]) + FzF zq [44, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_24 = true := by decide +kernel
  simp only [chkB44_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 25, r2, r3, r4, r5]) - hH (keyL [44, 25, r2, r3, r4, r5]) +
      hV (keyT [44, 25, r2, r3, r4, r5]) - hV (keyB [44, 25, r2, r3, r4, r5]) + FzF zq [44, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_25 :
    ∀ r2, r2 < 64 → allowed (code3 44 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 25, r2, r3, r4, r5]) - hH (keyL [44, 25, r2, r3, r4, r5]) +
      hV (keyT [44, 25, r2, r3, r4, r5]) - hV (keyB [44, 25, r2, r3, r4, r5]) + FzF zq [44, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_25 = true := by decide +kernel
  simp only [chkB44_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 26, r2, r3, r4, r5]) - hH (keyL [44, 26, r2, r3, r4, r5]) +
      hV (keyT [44, 26, r2, r3, r4, r5]) - hV (keyB [44, 26, r2, r3, r4, r5]) + FzF zq [44, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_26 :
    ∀ r2, r2 < 64 → allowed (code3 44 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 26, r2, r3, r4, r5]) - hH (keyL [44, 26, r2, r3, r4, r5]) +
      hV (keyT [44, 26, r2, r3, r4, r5]) - hV (keyB [44, 26, r2, r3, r4, r5]) + FzF zq [44, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_26 = true := by decide +kernel
  simp only [chkB44_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 27, r2, r3, r4, r5]) - hH (keyL [44, 27, r2, r3, r4, r5]) +
      hV (keyT [44, 27, r2, r3, r4, r5]) - hV (keyB [44, 27, r2, r3, r4, r5]) + FzF zq [44, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_27 :
    ∀ r2, r2 < 64 → allowed (code3 44 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 27, r2, r3, r4, r5]) - hH (keyL [44, 27, r2, r3, r4, r5]) +
      hV (keyT [44, 27, r2, r3, r4, r5]) - hV (keyB [44, 27, r2, r3, r4, r5]) + FzF zq [44, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_27 = true := by decide +kernel
  simp only [chkB44_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 28, r2, r3, r4, r5]) - hH (keyL [44, 28, r2, r3, r4, r5]) +
      hV (keyT [44, 28, r2, r3, r4, r5]) - hV (keyB [44, 28, r2, r3, r4, r5]) + FzF zq [44, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_28 :
    ∀ r2, r2 < 64 → allowed (code3 44 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 28, r2, r3, r4, r5]) - hH (keyL [44, 28, r2, r3, r4, r5]) +
      hV (keyT [44, 28, r2, r3, r4, r5]) - hV (keyB [44, 28, r2, r3, r4, r5]) + FzF zq [44, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_28 = true := by decide +kernel
  simp only [chkB44_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 29, r2, r3, r4, r5]) - hH (keyL [44, 29, r2, r3, r4, r5]) +
      hV (keyT [44, 29, r2, r3, r4, r5]) - hV (keyB [44, 29, r2, r3, r4, r5]) + FzF zq [44, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_29 :
    ∀ r2, r2 < 64 → allowed (code3 44 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 29, r2, r3, r4, r5]) - hH (keyL [44, 29, r2, r3, r4, r5]) +
      hV (keyT [44, 29, r2, r3, r4, r5]) - hV (keyB [44, 29, r2, r3, r4, r5]) + FzF zq [44, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_29 = true := by decide +kernel
  simp only [chkB44_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 30, r2, r3, r4, r5]) - hH (keyL [44, 30, r2, r3, r4, r5]) +
      hV (keyT [44, 30, r2, r3, r4, r5]) - hV (keyB [44, 30, r2, r3, r4, r5]) + FzF zq [44, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_30 :
    ∀ r2, r2 < 64 → allowed (code3 44 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 30, r2, r3, r4, r5]) - hH (keyL [44, 30, r2, r3, r4, r5]) +
      hV (keyT [44, 30, r2, r3, r4, r5]) - hV (keyB [44, 30, r2, r3, r4, r5]) + FzF zq [44, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_30 = true := by decide +kernel
  simp only [chkB44_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 31, r2, r3, r4, r5]) - hH (keyL [44, 31, r2, r3, r4, r5]) +
      hV (keyT [44, 31, r2, r3, r4, r5]) - hV (keyB [44, 31, r2, r3, r4, r5]) + FzF zq [44, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_31 :
    ∀ r2, r2 < 64 → allowed (code3 44 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 31, r2, r3, r4, r5]) - hH (keyL [44, 31, r2, r3, r4, r5]) +
      hV (keyT [44, 31, r2, r3, r4, r5]) - hV (keyB [44, 31, r2, r3, r4, r5]) + FzF zq [44, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_31 = true := by decide +kernel
  simp only [chkB44_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 32, r2, r3, r4, r5]) - hH (keyL [44, 32, r2, r3, r4, r5]) +
      hV (keyT [44, 32, r2, r3, r4, r5]) - hV (keyB [44, 32, r2, r3, r4, r5]) + FzF zq [44, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_32 :
    ∀ r2, r2 < 64 → allowed (code3 44 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 32, r2, r3, r4, r5]) - hH (keyL [44, 32, r2, r3, r4, r5]) +
      hV (keyT [44, 32, r2, r3, r4, r5]) - hV (keyB [44, 32, r2, r3, r4, r5]) + FzF zq [44, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_32 = true := by decide +kernel
  simp only [chkB44_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 33, r2, r3, r4, r5]) - hH (keyL [44, 33, r2, r3, r4, r5]) +
      hV (keyT [44, 33, r2, r3, r4, r5]) - hV (keyB [44, 33, r2, r3, r4, r5]) + FzF zq [44, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_33 :
    ∀ r2, r2 < 64 → allowed (code3 44 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 33, r2, r3, r4, r5]) - hH (keyL [44, 33, r2, r3, r4, r5]) +
      hV (keyT [44, 33, r2, r3, r4, r5]) - hV (keyB [44, 33, r2, r3, r4, r5]) + FzF zq [44, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_33 = true := by decide +kernel
  simp only [chkB44_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 34, r2, r3, r4, r5]) - hH (keyL [44, 34, r2, r3, r4, r5]) +
      hV (keyT [44, 34, r2, r3, r4, r5]) - hV (keyB [44, 34, r2, r3, r4, r5]) + FzF zq [44, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_34 :
    ∀ r2, r2 < 64 → allowed (code3 44 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 34, r2, r3, r4, r5]) - hH (keyL [44, 34, r2, r3, r4, r5]) +
      hV (keyT [44, 34, r2, r3, r4, r5]) - hV (keyB [44, 34, r2, r3, r4, r5]) + FzF zq [44, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_34 = true := by decide +kernel
  simp only [chkB44_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 35, r2, r3, r4, r5]) - hH (keyL [44, 35, r2, r3, r4, r5]) +
      hV (keyT [44, 35, r2, r3, r4, r5]) - hV (keyB [44, 35, r2, r3, r4, r5]) + FzF zq [44, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_35 :
    ∀ r2, r2 < 64 → allowed (code3 44 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 35, r2, r3, r4, r5]) - hH (keyL [44, 35, r2, r3, r4, r5]) +
      hV (keyT [44, 35, r2, r3, r4, r5]) - hV (keyB [44, 35, r2, r3, r4, r5]) + FzF zq [44, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_35 = true := by decide +kernel
  simp only [chkB44_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 36, r2, r3, r4, r5]) - hH (keyL [44, 36, r2, r3, r4, r5]) +
      hV (keyT [44, 36, r2, r3, r4, r5]) - hV (keyB [44, 36, r2, r3, r4, r5]) + FzF zq [44, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_36 :
    ∀ r2, r2 < 64 → allowed (code3 44 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 36, r2, r3, r4, r5]) - hH (keyL [44, 36, r2, r3, r4, r5]) +
      hV (keyT [44, 36, r2, r3, r4, r5]) - hV (keyB [44, 36, r2, r3, r4, r5]) + FzF zq [44, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_36 = true := by decide +kernel
  simp only [chkB44_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 37, r2, r3, r4, r5]) - hH (keyL [44, 37, r2, r3, r4, r5]) +
      hV (keyT [44, 37, r2, r3, r4, r5]) - hV (keyB [44, 37, r2, r3, r4, r5]) + FzF zq [44, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_37 :
    ∀ r2, r2 < 64 → allowed (code3 44 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 37, r2, r3, r4, r5]) - hH (keyL [44, 37, r2, r3, r4, r5]) +
      hV (keyT [44, 37, r2, r3, r4, r5]) - hV (keyB [44, 37, r2, r3, r4, r5]) + FzF zq [44, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_37 = true := by decide +kernel
  simp only [chkB44_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 38, r2, r3, r4, r5]) - hH (keyL [44, 38, r2, r3, r4, r5]) +
      hV (keyT [44, 38, r2, r3, r4, r5]) - hV (keyB [44, 38, r2, r3, r4, r5]) + FzF zq [44, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_38 :
    ∀ r2, r2 < 64 → allowed (code3 44 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 38, r2, r3, r4, r5]) - hH (keyL [44, 38, r2, r3, r4, r5]) +
      hV (keyT [44, 38, r2, r3, r4, r5]) - hV (keyB [44, 38, r2, r3, r4, r5]) + FzF zq [44, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_38 = true := by decide +kernel
  simp only [chkB44_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 39, r2, r3, r4, r5]) - hH (keyL [44, 39, r2, r3, r4, r5]) +
      hV (keyT [44, 39, r2, r3, r4, r5]) - hV (keyB [44, 39, r2, r3, r4, r5]) + FzF zq [44, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_39 :
    ∀ r2, r2 < 64 → allowed (code3 44 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 39, r2, r3, r4, r5]) - hH (keyL [44, 39, r2, r3, r4, r5]) +
      hV (keyT [44, 39, r2, r3, r4, r5]) - hV (keyB [44, 39, r2, r3, r4, r5]) + FzF zq [44, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_39 = true := by decide +kernel
  simp only [chkB44_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 40, r2, r3, r4, r5]) - hH (keyL [44, 40, r2, r3, r4, r5]) +
      hV (keyT [44, 40, r2, r3, r4, r5]) - hV (keyB [44, 40, r2, r3, r4, r5]) + FzF zq [44, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_40 :
    ∀ r2, r2 < 64 → allowed (code3 44 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 40, r2, r3, r4, r5]) - hH (keyL [44, 40, r2, r3, r4, r5]) +
      hV (keyT [44, 40, r2, r3, r4, r5]) - hV (keyB [44, 40, r2, r3, r4, r5]) + FzF zq [44, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_40 = true := by decide +kernel
  simp only [chkB44_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 41, r2, r3, r4, r5]) - hH (keyL [44, 41, r2, r3, r4, r5]) +
      hV (keyT [44, 41, r2, r3, r4, r5]) - hV (keyB [44, 41, r2, r3, r4, r5]) + FzF zq [44, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_41 :
    ∀ r2, r2 < 64 → allowed (code3 44 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 41, r2, r3, r4, r5]) - hH (keyL [44, 41, r2, r3, r4, r5]) +
      hV (keyT [44, 41, r2, r3, r4, r5]) - hV (keyB [44, 41, r2, r3, r4, r5]) + FzF zq [44, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_41 = true := by decide +kernel
  simp only [chkB44_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 42, r2, r3, r4, r5]) - hH (keyL [44, 42, r2, r3, r4, r5]) +
      hV (keyT [44, 42, r2, r3, r4, r5]) - hV (keyB [44, 42, r2, r3, r4, r5]) + FzF zq [44, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_42 :
    ∀ r2, r2 < 64 → allowed (code3 44 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 42, r2, r3, r4, r5]) - hH (keyL [44, 42, r2, r3, r4, r5]) +
      hV (keyT [44, 42, r2, r3, r4, r5]) - hV (keyB [44, 42, r2, r3, r4, r5]) + FzF zq [44, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_42 = true := by decide +kernel
  simp only [chkB44_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 43, r2, r3, r4, r5]) - hH (keyL [44, 43, r2, r3, r4, r5]) +
      hV (keyT [44, 43, r2, r3, r4, r5]) - hV (keyB [44, 43, r2, r3, r4, r5]) + FzF zq [44, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_43 :
    ∀ r2, r2 < 64 → allowed (code3 44 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 43, r2, r3, r4, r5]) - hH (keyL [44, 43, r2, r3, r4, r5]) +
      hV (keyT [44, 43, r2, r3, r4, r5]) - hV (keyB [44, 43, r2, r3, r4, r5]) + FzF zq [44, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_43 = true := by decide +kernel
  simp only [chkB44_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 44, r2, r3, r4, r5]) - hH (keyL [44, 44, r2, r3, r4, r5]) +
      hV (keyT [44, 44, r2, r3, r4, r5]) - hV (keyB [44, 44, r2, r3, r4, r5]) + FzF zq [44, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_44 :
    ∀ r2, r2 < 64 → allowed (code3 44 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 44, r2, r3, r4, r5]) - hH (keyL [44, 44, r2, r3, r4, r5]) +
      hV (keyT [44, 44, r2, r3, r4, r5]) - hV (keyB [44, 44, r2, r3, r4, r5]) + FzF zq [44, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_44 = true := by decide +kernel
  simp only [chkB44_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 45, r2, r3, r4, r5]) - hH (keyL [44, 45, r2, r3, r4, r5]) +
      hV (keyT [44, 45, r2, r3, r4, r5]) - hV (keyB [44, 45, r2, r3, r4, r5]) + FzF zq [44, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_45 :
    ∀ r2, r2 < 64 → allowed (code3 44 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 45, r2, r3, r4, r5]) - hH (keyL [44, 45, r2, r3, r4, r5]) +
      hV (keyT [44, 45, r2, r3, r4, r5]) - hV (keyB [44, 45, r2, r3, r4, r5]) + FzF zq [44, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_45 = true := by decide +kernel
  simp only [chkB44_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 46, r2, r3, r4, r5]) - hH (keyL [44, 46, r2, r3, r4, r5]) +
      hV (keyT [44, 46, r2, r3, r4, r5]) - hV (keyB [44, 46, r2, r3, r4, r5]) + FzF zq [44, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_46 :
    ∀ r2, r2 < 64 → allowed (code3 44 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 46, r2, r3, r4, r5]) - hH (keyL [44, 46, r2, r3, r4, r5]) +
      hV (keyT [44, 46, r2, r3, r4, r5]) - hV (keyB [44, 46, r2, r3, r4, r5]) + FzF zq [44, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_46 = true := by decide +kernel
  simp only [chkB44_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 47, r2, r3, r4, r5]) - hH (keyL [44, 47, r2, r3, r4, r5]) +
      hV (keyT [44, 47, r2, r3, r4, r5]) - hV (keyB [44, 47, r2, r3, r4, r5]) + FzF zq [44, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_47 :
    ∀ r2, r2 < 64 → allowed (code3 44 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 47, r2, r3, r4, r5]) - hH (keyL [44, 47, r2, r3, r4, r5]) +
      hV (keyT [44, 47, r2, r3, r4, r5]) - hV (keyB [44, 47, r2, r3, r4, r5]) + FzF zq [44, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_47 = true := by decide +kernel
  simp only [chkB44_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 48, r2, r3, r4, r5]) - hH (keyL [44, 48, r2, r3, r4, r5]) +
      hV (keyT [44, 48, r2, r3, r4, r5]) - hV (keyB [44, 48, r2, r3, r4, r5]) + FzF zq [44, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_48 :
    ∀ r2, r2 < 64 → allowed (code3 44 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 48, r2, r3, r4, r5]) - hH (keyL [44, 48, r2, r3, r4, r5]) +
      hV (keyT [44, 48, r2, r3, r4, r5]) - hV (keyB [44, 48, r2, r3, r4, r5]) + FzF zq [44, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_48 = true := by decide +kernel
  simp only [chkB44_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 49, r2, r3, r4, r5]) - hH (keyL [44, 49, r2, r3, r4, r5]) +
      hV (keyT [44, 49, r2, r3, r4, r5]) - hV (keyB [44, 49, r2, r3, r4, r5]) + FzF zq [44, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_49 :
    ∀ r2, r2 < 64 → allowed (code3 44 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 49, r2, r3, r4, r5]) - hH (keyL [44, 49, r2, r3, r4, r5]) +
      hV (keyT [44, 49, r2, r3, r4, r5]) - hV (keyB [44, 49, r2, r3, r4, r5]) + FzF zq [44, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_49 = true := by decide +kernel
  simp only [chkB44_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 50, r2, r3, r4, r5]) - hH (keyL [44, 50, r2, r3, r4, r5]) +
      hV (keyT [44, 50, r2, r3, r4, r5]) - hV (keyB [44, 50, r2, r3, r4, r5]) + FzF zq [44, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_50 :
    ∀ r2, r2 < 64 → allowed (code3 44 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 50, r2, r3, r4, r5]) - hH (keyL [44, 50, r2, r3, r4, r5]) +
      hV (keyT [44, 50, r2, r3, r4, r5]) - hV (keyB [44, 50, r2, r3, r4, r5]) + FzF zq [44, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_50 = true := by decide +kernel
  simp only [chkB44_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 51, r2, r3, r4, r5]) - hH (keyL [44, 51, r2, r3, r4, r5]) +
      hV (keyT [44, 51, r2, r3, r4, r5]) - hV (keyB [44, 51, r2, r3, r4, r5]) + FzF zq [44, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_51 :
    ∀ r2, r2 < 64 → allowed (code3 44 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 51, r2, r3, r4, r5]) - hH (keyL [44, 51, r2, r3, r4, r5]) +
      hV (keyT [44, 51, r2, r3, r4, r5]) - hV (keyB [44, 51, r2, r3, r4, r5]) + FzF zq [44, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_51 = true := by decide +kernel
  simp only [chkB44_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 52, r2, r3, r4, r5]) - hH (keyL [44, 52, r2, r3, r4, r5]) +
      hV (keyT [44, 52, r2, r3, r4, r5]) - hV (keyB [44, 52, r2, r3, r4, r5]) + FzF zq [44, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_52 :
    ∀ r2, r2 < 64 → allowed (code3 44 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 52, r2, r3, r4, r5]) - hH (keyL [44, 52, r2, r3, r4, r5]) +
      hV (keyT [44, 52, r2, r3, r4, r5]) - hV (keyB [44, 52, r2, r3, r4, r5]) + FzF zq [44, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_52 = true := by decide +kernel
  simp only [chkB44_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 53, r2, r3, r4, r5]) - hH (keyL [44, 53, r2, r3, r4, r5]) +
      hV (keyT [44, 53, r2, r3, r4, r5]) - hV (keyB [44, 53, r2, r3, r4, r5]) + FzF zq [44, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_53 :
    ∀ r2, r2 < 64 → allowed (code3 44 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 53, r2, r3, r4, r5]) - hH (keyL [44, 53, r2, r3, r4, r5]) +
      hV (keyT [44, 53, r2, r3, r4, r5]) - hV (keyB [44, 53, r2, r3, r4, r5]) + FzF zq [44, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_53 = true := by decide +kernel
  simp only [chkB44_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 54, r2, r3, r4, r5]) - hH (keyL [44, 54, r2, r3, r4, r5]) +
      hV (keyT [44, 54, r2, r3, r4, r5]) - hV (keyB [44, 54, r2, r3, r4, r5]) + FzF zq [44, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_54 :
    ∀ r2, r2 < 64 → allowed (code3 44 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 54, r2, r3, r4, r5]) - hH (keyL [44, 54, r2, r3, r4, r5]) +
      hV (keyT [44, 54, r2, r3, r4, r5]) - hV (keyB [44, 54, r2, r3, r4, r5]) + FzF zq [44, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_54 = true := by decide +kernel
  simp only [chkB44_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 55, r2, r3, r4, r5]) - hH (keyL [44, 55, r2, r3, r4, r5]) +
      hV (keyT [44, 55, r2, r3, r4, r5]) - hV (keyB [44, 55, r2, r3, r4, r5]) + FzF zq [44, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_55 :
    ∀ r2, r2 < 64 → allowed (code3 44 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 55, r2, r3, r4, r5]) - hH (keyL [44, 55, r2, r3, r4, r5]) +
      hV (keyT [44, 55, r2, r3, r4, r5]) - hV (keyB [44, 55, r2, r3, r4, r5]) + FzF zq [44, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_55 = true := by decide +kernel
  simp only [chkB44_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 56, r2, r3, r4, r5]) - hH (keyL [44, 56, r2, r3, r4, r5]) +
      hV (keyT [44, 56, r2, r3, r4, r5]) - hV (keyB [44, 56, r2, r3, r4, r5]) + FzF zq [44, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_56 :
    ∀ r2, r2 < 64 → allowed (code3 44 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 56, r2, r3, r4, r5]) - hH (keyL [44, 56, r2, r3, r4, r5]) +
      hV (keyT [44, 56, r2, r3, r4, r5]) - hV (keyB [44, 56, r2, r3, r4, r5]) + FzF zq [44, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_56 = true := by decide +kernel
  simp only [chkB44_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 57, r2, r3, r4, r5]) - hH (keyL [44, 57, r2, r3, r4, r5]) +
      hV (keyT [44, 57, r2, r3, r4, r5]) - hV (keyB [44, 57, r2, r3, r4, r5]) + FzF zq [44, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_57 :
    ∀ r2, r2 < 64 → allowed (code3 44 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 57, r2, r3, r4, r5]) - hH (keyL [44, 57, r2, r3, r4, r5]) +
      hV (keyT [44, 57, r2, r3, r4, r5]) - hV (keyB [44, 57, r2, r3, r4, r5]) + FzF zq [44, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_57 = true := by decide +kernel
  simp only [chkB44_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 58, r2, r3, r4, r5]) - hH (keyL [44, 58, r2, r3, r4, r5]) +
      hV (keyT [44, 58, r2, r3, r4, r5]) - hV (keyB [44, 58, r2, r3, r4, r5]) + FzF zq [44, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_58 :
    ∀ r2, r2 < 64 → allowed (code3 44 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 58, r2, r3, r4, r5]) - hH (keyL [44, 58, r2, r3, r4, r5]) +
      hV (keyT [44, 58, r2, r3, r4, r5]) - hV (keyB [44, 58, r2, r3, r4, r5]) + FzF zq [44, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_58 = true := by decide +kernel
  simp only [chkB44_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 59, r2, r3, r4, r5]) - hH (keyL [44, 59, r2, r3, r4, r5]) +
      hV (keyT [44, 59, r2, r3, r4, r5]) - hV (keyB [44, 59, r2, r3, r4, r5]) + FzF zq [44, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_59 :
    ∀ r2, r2 < 64 → allowed (code3 44 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 59, r2, r3, r4, r5]) - hH (keyL [44, 59, r2, r3, r4, r5]) +
      hV (keyT [44, 59, r2, r3, r4, r5]) - hV (keyB [44, 59, r2, r3, r4, r5]) + FzF zq [44, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_59 = true := by decide +kernel
  simp only [chkB44_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 60, r2, r3, r4, r5]) - hH (keyL [44, 60, r2, r3, r4, r5]) +
      hV (keyT [44, 60, r2, r3, r4, r5]) - hV (keyB [44, 60, r2, r3, r4, r5]) + FzF zq [44, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_60 :
    ∀ r2, r2 < 64 → allowed (code3 44 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 60, r2, r3, r4, r5]) - hH (keyL [44, 60, r2, r3, r4, r5]) +
      hV (keyT [44, 60, r2, r3, r4, r5]) - hV (keyB [44, 60, r2, r3, r4, r5]) + FzF zq [44, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_60 = true := by decide +kernel
  simp only [chkB44_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 61, r2, r3, r4, r5]) - hH (keyL [44, 61, r2, r3, r4, r5]) +
      hV (keyT [44, 61, r2, r3, r4, r5]) - hV (keyB [44, 61, r2, r3, r4, r5]) + FzF zq [44, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_61 :
    ∀ r2, r2 < 64 → allowed (code3 44 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 61, r2, r3, r4, r5]) - hH (keyL [44, 61, r2, r3, r4, r5]) +
      hV (keyT [44, 61, r2, r3, r4, r5]) - hV (keyB [44, 61, r2, r3, r4, r5]) + FzF zq [44, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_61 = true := by decide +kernel
  simp only [chkB44_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 62, r2, r3, r4, r5]) - hH (keyL [44, 62, r2, r3, r4, r5]) +
      hV (keyT [44, 62, r2, r3, r4, r5]) - hV (keyB [44, 62, r2, r3, r4, r5]) + FzF zq [44, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_62 :
    ∀ r2, r2 < 64 → allowed (code3 44 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 62, r2, r3, r4, r5]) - hH (keyL [44, 62, r2, r3, r4, r5]) +
      hV (keyT [44, 62, r2, r3, r4, r5]) - hV (keyB [44, 62, r2, r3, r4, r5]) + FzF zq [44, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_62 = true := by decide +kernel
  simp only [chkB44_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB44_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 44 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [44, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 63, r2, r3, r4, r5]) - hH (keyL [44, 63, r2, r3, r4, r5]) +
      hV (keyT [44, 63, r2, r3, r4, r5]) - hV (keyB [44, 63, r2, r3, r4, r5]) + FzF zq [44, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk44_63 :
    ∀ r2, r2 < 64 → allowed (code3 44 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, 63, r2, r3, r4, r5]) - hH (keyL [44, 63, r2, r3, r4, r5]) +
      hV (keyT [44, 63, r2, r3, r4, r5]) - hV (keyB [44, 63, r2, r3, r4, r5]) + FzF zq [44, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB44_63 = true := by decide +kernel
  simp only [chkB44_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 44 satisfies the certificate inequality. -/
theorem chk44 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 44 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [44, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [44, r1, r2, r3, r4, r5]) - hH (keyL [44, r1, r2, r3, r4, r5]) +
      hV (keyT [44, r1, r2, r3, r4, r5]) - hV (keyB [44, r1, r2, r3, r4, r5]) + FzF zq [44, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk44_0
  · exact chk44_1
  · exact chk44_2
  · exact chk44_3
  · exact chk44_4
  · exact chk44_5
  · exact chk44_6
  · exact chk44_7
  · exact chk44_8
  · exact chk44_9
  · exact chk44_10
  · exact chk44_11
  · exact chk44_12
  · exact chk44_13
  · exact chk44_14
  · exact chk44_15
  · exact chk44_16
  · exact chk44_17
  · exact chk44_18
  · exact chk44_19
  · exact chk44_20
  · exact chk44_21
  · exact chk44_22
  · exact chk44_23
  · exact chk44_24
  · exact chk44_25
  · exact chk44_26
  · exact chk44_27
  · exact chk44_28
  · exact chk44_29
  · exact chk44_30
  · exact chk44_31
  · exact chk44_32
  · exact chk44_33
  · exact chk44_34
  · exact chk44_35
  · exact chk44_36
  · exact chk44_37
  · exact chk44_38
  · exact chk44_39
  · exact chk44_40
  · exact chk44_41
  · exact chk44_42
  · exact chk44_43
  · exact chk44_44
  · exact chk44_45
  · exact chk44_46
  · exact chk44_47
  · exact chk44_48
  · exact chk44_49
  · exact chk44_50
  · exact chk44_51
  · exact chk44_52
  · exact chk44_53
  · exact chk44_54
  · exact chk44_55
  · exact chk44_56
  · exact chk44_57
  · exact chk44_58
  · exact chk44_59
  · exact chk44_60
  · exact chk44_61
  · exact chk44_62
  · exact chk44_63

end ThinCoupled.Proto6
