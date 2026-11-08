import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB56_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 0, r2, r3, r4, r5]) - hH (keyL [56, 0, r2, r3, r4, r5]) +
      hV (keyT [56, 0, r2, r3, r4, r5]) - hV (keyB [56, 0, r2, r3, r4, r5]) + FzF zq [56, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_0 :
    ∀ r2, r2 < 64 → allowed (code3 56 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 0, r2, r3, r4, r5]) - hH (keyL [56, 0, r2, r3, r4, r5]) +
      hV (keyT [56, 0, r2, r3, r4, r5]) - hV (keyB [56, 0, r2, r3, r4, r5]) + FzF zq [56, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_0 = true := by decide +kernel
  simp only [chkB56_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 1, r2, r3, r4, r5]) - hH (keyL [56, 1, r2, r3, r4, r5]) +
      hV (keyT [56, 1, r2, r3, r4, r5]) - hV (keyB [56, 1, r2, r3, r4, r5]) + FzF zq [56, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_1 :
    ∀ r2, r2 < 64 → allowed (code3 56 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 1, r2, r3, r4, r5]) - hH (keyL [56, 1, r2, r3, r4, r5]) +
      hV (keyT [56, 1, r2, r3, r4, r5]) - hV (keyB [56, 1, r2, r3, r4, r5]) + FzF zq [56, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_1 = true := by decide +kernel
  simp only [chkB56_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 2, r2, r3, r4, r5]) - hH (keyL [56, 2, r2, r3, r4, r5]) +
      hV (keyT [56, 2, r2, r3, r4, r5]) - hV (keyB [56, 2, r2, r3, r4, r5]) + FzF zq [56, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_2 :
    ∀ r2, r2 < 64 → allowed (code3 56 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 2, r2, r3, r4, r5]) - hH (keyL [56, 2, r2, r3, r4, r5]) +
      hV (keyT [56, 2, r2, r3, r4, r5]) - hV (keyB [56, 2, r2, r3, r4, r5]) + FzF zq [56, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_2 = true := by decide +kernel
  simp only [chkB56_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 3, r2, r3, r4, r5]) - hH (keyL [56, 3, r2, r3, r4, r5]) +
      hV (keyT [56, 3, r2, r3, r4, r5]) - hV (keyB [56, 3, r2, r3, r4, r5]) + FzF zq [56, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_3 :
    ∀ r2, r2 < 64 → allowed (code3 56 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 3, r2, r3, r4, r5]) - hH (keyL [56, 3, r2, r3, r4, r5]) +
      hV (keyT [56, 3, r2, r3, r4, r5]) - hV (keyB [56, 3, r2, r3, r4, r5]) + FzF zq [56, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_3 = true := by decide +kernel
  simp only [chkB56_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 4, r2, r3, r4, r5]) - hH (keyL [56, 4, r2, r3, r4, r5]) +
      hV (keyT [56, 4, r2, r3, r4, r5]) - hV (keyB [56, 4, r2, r3, r4, r5]) + FzF zq [56, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_4 :
    ∀ r2, r2 < 64 → allowed (code3 56 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 4, r2, r3, r4, r5]) - hH (keyL [56, 4, r2, r3, r4, r5]) +
      hV (keyT [56, 4, r2, r3, r4, r5]) - hV (keyB [56, 4, r2, r3, r4, r5]) + FzF zq [56, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_4 = true := by decide +kernel
  simp only [chkB56_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 5, r2, r3, r4, r5]) - hH (keyL [56, 5, r2, r3, r4, r5]) +
      hV (keyT [56, 5, r2, r3, r4, r5]) - hV (keyB [56, 5, r2, r3, r4, r5]) + FzF zq [56, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_5 :
    ∀ r2, r2 < 64 → allowed (code3 56 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 5, r2, r3, r4, r5]) - hH (keyL [56, 5, r2, r3, r4, r5]) +
      hV (keyT [56, 5, r2, r3, r4, r5]) - hV (keyB [56, 5, r2, r3, r4, r5]) + FzF zq [56, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_5 = true := by decide +kernel
  simp only [chkB56_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 6, r2, r3, r4, r5]) - hH (keyL [56, 6, r2, r3, r4, r5]) +
      hV (keyT [56, 6, r2, r3, r4, r5]) - hV (keyB [56, 6, r2, r3, r4, r5]) + FzF zq [56, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_6 :
    ∀ r2, r2 < 64 → allowed (code3 56 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 6, r2, r3, r4, r5]) - hH (keyL [56, 6, r2, r3, r4, r5]) +
      hV (keyT [56, 6, r2, r3, r4, r5]) - hV (keyB [56, 6, r2, r3, r4, r5]) + FzF zq [56, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_6 = true := by decide +kernel
  simp only [chkB56_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 7, r2, r3, r4, r5]) - hH (keyL [56, 7, r2, r3, r4, r5]) +
      hV (keyT [56, 7, r2, r3, r4, r5]) - hV (keyB [56, 7, r2, r3, r4, r5]) + FzF zq [56, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_7 :
    ∀ r2, r2 < 64 → allowed (code3 56 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 7, r2, r3, r4, r5]) - hH (keyL [56, 7, r2, r3, r4, r5]) +
      hV (keyT [56, 7, r2, r3, r4, r5]) - hV (keyB [56, 7, r2, r3, r4, r5]) + FzF zq [56, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_7 = true := by decide +kernel
  simp only [chkB56_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 8, r2, r3, r4, r5]) - hH (keyL [56, 8, r2, r3, r4, r5]) +
      hV (keyT [56, 8, r2, r3, r4, r5]) - hV (keyB [56, 8, r2, r3, r4, r5]) + FzF zq [56, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_8 :
    ∀ r2, r2 < 64 → allowed (code3 56 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 8, r2, r3, r4, r5]) - hH (keyL [56, 8, r2, r3, r4, r5]) +
      hV (keyT [56, 8, r2, r3, r4, r5]) - hV (keyB [56, 8, r2, r3, r4, r5]) + FzF zq [56, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_8 = true := by decide +kernel
  simp only [chkB56_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 9, r2, r3, r4, r5]) - hH (keyL [56, 9, r2, r3, r4, r5]) +
      hV (keyT [56, 9, r2, r3, r4, r5]) - hV (keyB [56, 9, r2, r3, r4, r5]) + FzF zq [56, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_9 :
    ∀ r2, r2 < 64 → allowed (code3 56 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 9, r2, r3, r4, r5]) - hH (keyL [56, 9, r2, r3, r4, r5]) +
      hV (keyT [56, 9, r2, r3, r4, r5]) - hV (keyB [56, 9, r2, r3, r4, r5]) + FzF zq [56, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_9 = true := by decide +kernel
  simp only [chkB56_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 10, r2, r3, r4, r5]) - hH (keyL [56, 10, r2, r3, r4, r5]) +
      hV (keyT [56, 10, r2, r3, r4, r5]) - hV (keyB [56, 10, r2, r3, r4, r5]) + FzF zq [56, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_10 :
    ∀ r2, r2 < 64 → allowed (code3 56 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 10, r2, r3, r4, r5]) - hH (keyL [56, 10, r2, r3, r4, r5]) +
      hV (keyT [56, 10, r2, r3, r4, r5]) - hV (keyB [56, 10, r2, r3, r4, r5]) + FzF zq [56, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_10 = true := by decide +kernel
  simp only [chkB56_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 11, r2, r3, r4, r5]) - hH (keyL [56, 11, r2, r3, r4, r5]) +
      hV (keyT [56, 11, r2, r3, r4, r5]) - hV (keyB [56, 11, r2, r3, r4, r5]) + FzF zq [56, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_11 :
    ∀ r2, r2 < 64 → allowed (code3 56 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 11, r2, r3, r4, r5]) - hH (keyL [56, 11, r2, r3, r4, r5]) +
      hV (keyT [56, 11, r2, r3, r4, r5]) - hV (keyB [56, 11, r2, r3, r4, r5]) + FzF zq [56, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_11 = true := by decide +kernel
  simp only [chkB56_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 12, r2, r3, r4, r5]) - hH (keyL [56, 12, r2, r3, r4, r5]) +
      hV (keyT [56, 12, r2, r3, r4, r5]) - hV (keyB [56, 12, r2, r3, r4, r5]) + FzF zq [56, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_12 :
    ∀ r2, r2 < 64 → allowed (code3 56 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 12, r2, r3, r4, r5]) - hH (keyL [56, 12, r2, r3, r4, r5]) +
      hV (keyT [56, 12, r2, r3, r4, r5]) - hV (keyB [56, 12, r2, r3, r4, r5]) + FzF zq [56, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_12 = true := by decide +kernel
  simp only [chkB56_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 13, r2, r3, r4, r5]) - hH (keyL [56, 13, r2, r3, r4, r5]) +
      hV (keyT [56, 13, r2, r3, r4, r5]) - hV (keyB [56, 13, r2, r3, r4, r5]) + FzF zq [56, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_13 :
    ∀ r2, r2 < 64 → allowed (code3 56 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 13, r2, r3, r4, r5]) - hH (keyL [56, 13, r2, r3, r4, r5]) +
      hV (keyT [56, 13, r2, r3, r4, r5]) - hV (keyB [56, 13, r2, r3, r4, r5]) + FzF zq [56, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_13 = true := by decide +kernel
  simp only [chkB56_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 14, r2, r3, r4, r5]) - hH (keyL [56, 14, r2, r3, r4, r5]) +
      hV (keyT [56, 14, r2, r3, r4, r5]) - hV (keyB [56, 14, r2, r3, r4, r5]) + FzF zq [56, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_14 :
    ∀ r2, r2 < 64 → allowed (code3 56 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 14, r2, r3, r4, r5]) - hH (keyL [56, 14, r2, r3, r4, r5]) +
      hV (keyT [56, 14, r2, r3, r4, r5]) - hV (keyB [56, 14, r2, r3, r4, r5]) + FzF zq [56, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_14 = true := by decide +kernel
  simp only [chkB56_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 15, r2, r3, r4, r5]) - hH (keyL [56, 15, r2, r3, r4, r5]) +
      hV (keyT [56, 15, r2, r3, r4, r5]) - hV (keyB [56, 15, r2, r3, r4, r5]) + FzF zq [56, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_15 :
    ∀ r2, r2 < 64 → allowed (code3 56 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 15, r2, r3, r4, r5]) - hH (keyL [56, 15, r2, r3, r4, r5]) +
      hV (keyT [56, 15, r2, r3, r4, r5]) - hV (keyB [56, 15, r2, r3, r4, r5]) + FzF zq [56, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_15 = true := by decide +kernel
  simp only [chkB56_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 16, r2, r3, r4, r5]) - hH (keyL [56, 16, r2, r3, r4, r5]) +
      hV (keyT [56, 16, r2, r3, r4, r5]) - hV (keyB [56, 16, r2, r3, r4, r5]) + FzF zq [56, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_16 :
    ∀ r2, r2 < 64 → allowed (code3 56 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 16, r2, r3, r4, r5]) - hH (keyL [56, 16, r2, r3, r4, r5]) +
      hV (keyT [56, 16, r2, r3, r4, r5]) - hV (keyB [56, 16, r2, r3, r4, r5]) + FzF zq [56, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_16 = true := by decide +kernel
  simp only [chkB56_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 17, r2, r3, r4, r5]) - hH (keyL [56, 17, r2, r3, r4, r5]) +
      hV (keyT [56, 17, r2, r3, r4, r5]) - hV (keyB [56, 17, r2, r3, r4, r5]) + FzF zq [56, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_17 :
    ∀ r2, r2 < 64 → allowed (code3 56 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 17, r2, r3, r4, r5]) - hH (keyL [56, 17, r2, r3, r4, r5]) +
      hV (keyT [56, 17, r2, r3, r4, r5]) - hV (keyB [56, 17, r2, r3, r4, r5]) + FzF zq [56, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_17 = true := by decide +kernel
  simp only [chkB56_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 18, r2, r3, r4, r5]) - hH (keyL [56, 18, r2, r3, r4, r5]) +
      hV (keyT [56, 18, r2, r3, r4, r5]) - hV (keyB [56, 18, r2, r3, r4, r5]) + FzF zq [56, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_18 :
    ∀ r2, r2 < 64 → allowed (code3 56 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 18, r2, r3, r4, r5]) - hH (keyL [56, 18, r2, r3, r4, r5]) +
      hV (keyT [56, 18, r2, r3, r4, r5]) - hV (keyB [56, 18, r2, r3, r4, r5]) + FzF zq [56, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_18 = true := by decide +kernel
  simp only [chkB56_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 19, r2, r3, r4, r5]) - hH (keyL [56, 19, r2, r3, r4, r5]) +
      hV (keyT [56, 19, r2, r3, r4, r5]) - hV (keyB [56, 19, r2, r3, r4, r5]) + FzF zq [56, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_19 :
    ∀ r2, r2 < 64 → allowed (code3 56 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 19, r2, r3, r4, r5]) - hH (keyL [56, 19, r2, r3, r4, r5]) +
      hV (keyT [56, 19, r2, r3, r4, r5]) - hV (keyB [56, 19, r2, r3, r4, r5]) + FzF zq [56, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_19 = true := by decide +kernel
  simp only [chkB56_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 20, r2, r3, r4, r5]) - hH (keyL [56, 20, r2, r3, r4, r5]) +
      hV (keyT [56, 20, r2, r3, r4, r5]) - hV (keyB [56, 20, r2, r3, r4, r5]) + FzF zq [56, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_20 :
    ∀ r2, r2 < 64 → allowed (code3 56 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 20, r2, r3, r4, r5]) - hH (keyL [56, 20, r2, r3, r4, r5]) +
      hV (keyT [56, 20, r2, r3, r4, r5]) - hV (keyB [56, 20, r2, r3, r4, r5]) + FzF zq [56, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_20 = true := by decide +kernel
  simp only [chkB56_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 21, r2, r3, r4, r5]) - hH (keyL [56, 21, r2, r3, r4, r5]) +
      hV (keyT [56, 21, r2, r3, r4, r5]) - hV (keyB [56, 21, r2, r3, r4, r5]) + FzF zq [56, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_21 :
    ∀ r2, r2 < 64 → allowed (code3 56 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 21, r2, r3, r4, r5]) - hH (keyL [56, 21, r2, r3, r4, r5]) +
      hV (keyT [56, 21, r2, r3, r4, r5]) - hV (keyB [56, 21, r2, r3, r4, r5]) + FzF zq [56, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_21 = true := by decide +kernel
  simp only [chkB56_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 22, r2, r3, r4, r5]) - hH (keyL [56, 22, r2, r3, r4, r5]) +
      hV (keyT [56, 22, r2, r3, r4, r5]) - hV (keyB [56, 22, r2, r3, r4, r5]) + FzF zq [56, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_22 :
    ∀ r2, r2 < 64 → allowed (code3 56 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 22, r2, r3, r4, r5]) - hH (keyL [56, 22, r2, r3, r4, r5]) +
      hV (keyT [56, 22, r2, r3, r4, r5]) - hV (keyB [56, 22, r2, r3, r4, r5]) + FzF zq [56, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_22 = true := by decide +kernel
  simp only [chkB56_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 23, r2, r3, r4, r5]) - hH (keyL [56, 23, r2, r3, r4, r5]) +
      hV (keyT [56, 23, r2, r3, r4, r5]) - hV (keyB [56, 23, r2, r3, r4, r5]) + FzF zq [56, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_23 :
    ∀ r2, r2 < 64 → allowed (code3 56 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 23, r2, r3, r4, r5]) - hH (keyL [56, 23, r2, r3, r4, r5]) +
      hV (keyT [56, 23, r2, r3, r4, r5]) - hV (keyB [56, 23, r2, r3, r4, r5]) + FzF zq [56, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_23 = true := by decide +kernel
  simp only [chkB56_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 24, r2, r3, r4, r5]) - hH (keyL [56, 24, r2, r3, r4, r5]) +
      hV (keyT [56, 24, r2, r3, r4, r5]) - hV (keyB [56, 24, r2, r3, r4, r5]) + FzF zq [56, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_24 :
    ∀ r2, r2 < 64 → allowed (code3 56 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 24, r2, r3, r4, r5]) - hH (keyL [56, 24, r2, r3, r4, r5]) +
      hV (keyT [56, 24, r2, r3, r4, r5]) - hV (keyB [56, 24, r2, r3, r4, r5]) + FzF zq [56, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_24 = true := by decide +kernel
  simp only [chkB56_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 25, r2, r3, r4, r5]) - hH (keyL [56, 25, r2, r3, r4, r5]) +
      hV (keyT [56, 25, r2, r3, r4, r5]) - hV (keyB [56, 25, r2, r3, r4, r5]) + FzF zq [56, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_25 :
    ∀ r2, r2 < 64 → allowed (code3 56 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 25, r2, r3, r4, r5]) - hH (keyL [56, 25, r2, r3, r4, r5]) +
      hV (keyT [56, 25, r2, r3, r4, r5]) - hV (keyB [56, 25, r2, r3, r4, r5]) + FzF zq [56, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_25 = true := by decide +kernel
  simp only [chkB56_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 26, r2, r3, r4, r5]) - hH (keyL [56, 26, r2, r3, r4, r5]) +
      hV (keyT [56, 26, r2, r3, r4, r5]) - hV (keyB [56, 26, r2, r3, r4, r5]) + FzF zq [56, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_26 :
    ∀ r2, r2 < 64 → allowed (code3 56 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 26, r2, r3, r4, r5]) - hH (keyL [56, 26, r2, r3, r4, r5]) +
      hV (keyT [56, 26, r2, r3, r4, r5]) - hV (keyB [56, 26, r2, r3, r4, r5]) + FzF zq [56, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_26 = true := by decide +kernel
  simp only [chkB56_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 27, r2, r3, r4, r5]) - hH (keyL [56, 27, r2, r3, r4, r5]) +
      hV (keyT [56, 27, r2, r3, r4, r5]) - hV (keyB [56, 27, r2, r3, r4, r5]) + FzF zq [56, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_27 :
    ∀ r2, r2 < 64 → allowed (code3 56 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 27, r2, r3, r4, r5]) - hH (keyL [56, 27, r2, r3, r4, r5]) +
      hV (keyT [56, 27, r2, r3, r4, r5]) - hV (keyB [56, 27, r2, r3, r4, r5]) + FzF zq [56, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_27 = true := by decide +kernel
  simp only [chkB56_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 28, r2, r3, r4, r5]) - hH (keyL [56, 28, r2, r3, r4, r5]) +
      hV (keyT [56, 28, r2, r3, r4, r5]) - hV (keyB [56, 28, r2, r3, r4, r5]) + FzF zq [56, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_28 :
    ∀ r2, r2 < 64 → allowed (code3 56 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 28, r2, r3, r4, r5]) - hH (keyL [56, 28, r2, r3, r4, r5]) +
      hV (keyT [56, 28, r2, r3, r4, r5]) - hV (keyB [56, 28, r2, r3, r4, r5]) + FzF zq [56, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_28 = true := by decide +kernel
  simp only [chkB56_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 29, r2, r3, r4, r5]) - hH (keyL [56, 29, r2, r3, r4, r5]) +
      hV (keyT [56, 29, r2, r3, r4, r5]) - hV (keyB [56, 29, r2, r3, r4, r5]) + FzF zq [56, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_29 :
    ∀ r2, r2 < 64 → allowed (code3 56 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 29, r2, r3, r4, r5]) - hH (keyL [56, 29, r2, r3, r4, r5]) +
      hV (keyT [56, 29, r2, r3, r4, r5]) - hV (keyB [56, 29, r2, r3, r4, r5]) + FzF zq [56, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_29 = true := by decide +kernel
  simp only [chkB56_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 30, r2, r3, r4, r5]) - hH (keyL [56, 30, r2, r3, r4, r5]) +
      hV (keyT [56, 30, r2, r3, r4, r5]) - hV (keyB [56, 30, r2, r3, r4, r5]) + FzF zq [56, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_30 :
    ∀ r2, r2 < 64 → allowed (code3 56 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 30, r2, r3, r4, r5]) - hH (keyL [56, 30, r2, r3, r4, r5]) +
      hV (keyT [56, 30, r2, r3, r4, r5]) - hV (keyB [56, 30, r2, r3, r4, r5]) + FzF zq [56, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_30 = true := by decide +kernel
  simp only [chkB56_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 31, r2, r3, r4, r5]) - hH (keyL [56, 31, r2, r3, r4, r5]) +
      hV (keyT [56, 31, r2, r3, r4, r5]) - hV (keyB [56, 31, r2, r3, r4, r5]) + FzF zq [56, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_31 :
    ∀ r2, r2 < 64 → allowed (code3 56 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 31, r2, r3, r4, r5]) - hH (keyL [56, 31, r2, r3, r4, r5]) +
      hV (keyT [56, 31, r2, r3, r4, r5]) - hV (keyB [56, 31, r2, r3, r4, r5]) + FzF zq [56, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_31 = true := by decide +kernel
  simp only [chkB56_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 32, r2, r3, r4, r5]) - hH (keyL [56, 32, r2, r3, r4, r5]) +
      hV (keyT [56, 32, r2, r3, r4, r5]) - hV (keyB [56, 32, r2, r3, r4, r5]) + FzF zq [56, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_32 :
    ∀ r2, r2 < 64 → allowed (code3 56 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 32, r2, r3, r4, r5]) - hH (keyL [56, 32, r2, r3, r4, r5]) +
      hV (keyT [56, 32, r2, r3, r4, r5]) - hV (keyB [56, 32, r2, r3, r4, r5]) + FzF zq [56, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_32 = true := by decide +kernel
  simp only [chkB56_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 33, r2, r3, r4, r5]) - hH (keyL [56, 33, r2, r3, r4, r5]) +
      hV (keyT [56, 33, r2, r3, r4, r5]) - hV (keyB [56, 33, r2, r3, r4, r5]) + FzF zq [56, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_33 :
    ∀ r2, r2 < 64 → allowed (code3 56 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 33, r2, r3, r4, r5]) - hH (keyL [56, 33, r2, r3, r4, r5]) +
      hV (keyT [56, 33, r2, r3, r4, r5]) - hV (keyB [56, 33, r2, r3, r4, r5]) + FzF zq [56, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_33 = true := by decide +kernel
  simp only [chkB56_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 34, r2, r3, r4, r5]) - hH (keyL [56, 34, r2, r3, r4, r5]) +
      hV (keyT [56, 34, r2, r3, r4, r5]) - hV (keyB [56, 34, r2, r3, r4, r5]) + FzF zq [56, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_34 :
    ∀ r2, r2 < 64 → allowed (code3 56 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 34, r2, r3, r4, r5]) - hH (keyL [56, 34, r2, r3, r4, r5]) +
      hV (keyT [56, 34, r2, r3, r4, r5]) - hV (keyB [56, 34, r2, r3, r4, r5]) + FzF zq [56, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_34 = true := by decide +kernel
  simp only [chkB56_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 35, r2, r3, r4, r5]) - hH (keyL [56, 35, r2, r3, r4, r5]) +
      hV (keyT [56, 35, r2, r3, r4, r5]) - hV (keyB [56, 35, r2, r3, r4, r5]) + FzF zq [56, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_35 :
    ∀ r2, r2 < 64 → allowed (code3 56 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 35, r2, r3, r4, r5]) - hH (keyL [56, 35, r2, r3, r4, r5]) +
      hV (keyT [56, 35, r2, r3, r4, r5]) - hV (keyB [56, 35, r2, r3, r4, r5]) + FzF zq [56, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_35 = true := by decide +kernel
  simp only [chkB56_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 36, r2, r3, r4, r5]) - hH (keyL [56, 36, r2, r3, r4, r5]) +
      hV (keyT [56, 36, r2, r3, r4, r5]) - hV (keyB [56, 36, r2, r3, r4, r5]) + FzF zq [56, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_36 :
    ∀ r2, r2 < 64 → allowed (code3 56 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 36, r2, r3, r4, r5]) - hH (keyL [56, 36, r2, r3, r4, r5]) +
      hV (keyT [56, 36, r2, r3, r4, r5]) - hV (keyB [56, 36, r2, r3, r4, r5]) + FzF zq [56, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_36 = true := by decide +kernel
  simp only [chkB56_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 37, r2, r3, r4, r5]) - hH (keyL [56, 37, r2, r3, r4, r5]) +
      hV (keyT [56, 37, r2, r3, r4, r5]) - hV (keyB [56, 37, r2, r3, r4, r5]) + FzF zq [56, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_37 :
    ∀ r2, r2 < 64 → allowed (code3 56 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 37, r2, r3, r4, r5]) - hH (keyL [56, 37, r2, r3, r4, r5]) +
      hV (keyT [56, 37, r2, r3, r4, r5]) - hV (keyB [56, 37, r2, r3, r4, r5]) + FzF zq [56, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_37 = true := by decide +kernel
  simp only [chkB56_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 38, r2, r3, r4, r5]) - hH (keyL [56, 38, r2, r3, r4, r5]) +
      hV (keyT [56, 38, r2, r3, r4, r5]) - hV (keyB [56, 38, r2, r3, r4, r5]) + FzF zq [56, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_38 :
    ∀ r2, r2 < 64 → allowed (code3 56 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 38, r2, r3, r4, r5]) - hH (keyL [56, 38, r2, r3, r4, r5]) +
      hV (keyT [56, 38, r2, r3, r4, r5]) - hV (keyB [56, 38, r2, r3, r4, r5]) + FzF zq [56, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_38 = true := by decide +kernel
  simp only [chkB56_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 39, r2, r3, r4, r5]) - hH (keyL [56, 39, r2, r3, r4, r5]) +
      hV (keyT [56, 39, r2, r3, r4, r5]) - hV (keyB [56, 39, r2, r3, r4, r5]) + FzF zq [56, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_39 :
    ∀ r2, r2 < 64 → allowed (code3 56 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 39, r2, r3, r4, r5]) - hH (keyL [56, 39, r2, r3, r4, r5]) +
      hV (keyT [56, 39, r2, r3, r4, r5]) - hV (keyB [56, 39, r2, r3, r4, r5]) + FzF zq [56, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_39 = true := by decide +kernel
  simp only [chkB56_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 40, r2, r3, r4, r5]) - hH (keyL [56, 40, r2, r3, r4, r5]) +
      hV (keyT [56, 40, r2, r3, r4, r5]) - hV (keyB [56, 40, r2, r3, r4, r5]) + FzF zq [56, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_40 :
    ∀ r2, r2 < 64 → allowed (code3 56 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 40, r2, r3, r4, r5]) - hH (keyL [56, 40, r2, r3, r4, r5]) +
      hV (keyT [56, 40, r2, r3, r4, r5]) - hV (keyB [56, 40, r2, r3, r4, r5]) + FzF zq [56, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_40 = true := by decide +kernel
  simp only [chkB56_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 41, r2, r3, r4, r5]) - hH (keyL [56, 41, r2, r3, r4, r5]) +
      hV (keyT [56, 41, r2, r3, r4, r5]) - hV (keyB [56, 41, r2, r3, r4, r5]) + FzF zq [56, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_41 :
    ∀ r2, r2 < 64 → allowed (code3 56 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 41, r2, r3, r4, r5]) - hH (keyL [56, 41, r2, r3, r4, r5]) +
      hV (keyT [56, 41, r2, r3, r4, r5]) - hV (keyB [56, 41, r2, r3, r4, r5]) + FzF zq [56, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_41 = true := by decide +kernel
  simp only [chkB56_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 42, r2, r3, r4, r5]) - hH (keyL [56, 42, r2, r3, r4, r5]) +
      hV (keyT [56, 42, r2, r3, r4, r5]) - hV (keyB [56, 42, r2, r3, r4, r5]) + FzF zq [56, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_42 :
    ∀ r2, r2 < 64 → allowed (code3 56 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 42, r2, r3, r4, r5]) - hH (keyL [56, 42, r2, r3, r4, r5]) +
      hV (keyT [56, 42, r2, r3, r4, r5]) - hV (keyB [56, 42, r2, r3, r4, r5]) + FzF zq [56, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_42 = true := by decide +kernel
  simp only [chkB56_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 43, r2, r3, r4, r5]) - hH (keyL [56, 43, r2, r3, r4, r5]) +
      hV (keyT [56, 43, r2, r3, r4, r5]) - hV (keyB [56, 43, r2, r3, r4, r5]) + FzF zq [56, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_43 :
    ∀ r2, r2 < 64 → allowed (code3 56 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 43, r2, r3, r4, r5]) - hH (keyL [56, 43, r2, r3, r4, r5]) +
      hV (keyT [56, 43, r2, r3, r4, r5]) - hV (keyB [56, 43, r2, r3, r4, r5]) + FzF zq [56, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_43 = true := by decide +kernel
  simp only [chkB56_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 44, r2, r3, r4, r5]) - hH (keyL [56, 44, r2, r3, r4, r5]) +
      hV (keyT [56, 44, r2, r3, r4, r5]) - hV (keyB [56, 44, r2, r3, r4, r5]) + FzF zq [56, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_44 :
    ∀ r2, r2 < 64 → allowed (code3 56 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 44, r2, r3, r4, r5]) - hH (keyL [56, 44, r2, r3, r4, r5]) +
      hV (keyT [56, 44, r2, r3, r4, r5]) - hV (keyB [56, 44, r2, r3, r4, r5]) + FzF zq [56, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_44 = true := by decide +kernel
  simp only [chkB56_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 45, r2, r3, r4, r5]) - hH (keyL [56, 45, r2, r3, r4, r5]) +
      hV (keyT [56, 45, r2, r3, r4, r5]) - hV (keyB [56, 45, r2, r3, r4, r5]) + FzF zq [56, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_45 :
    ∀ r2, r2 < 64 → allowed (code3 56 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 45, r2, r3, r4, r5]) - hH (keyL [56, 45, r2, r3, r4, r5]) +
      hV (keyT [56, 45, r2, r3, r4, r5]) - hV (keyB [56, 45, r2, r3, r4, r5]) + FzF zq [56, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_45 = true := by decide +kernel
  simp only [chkB56_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 46, r2, r3, r4, r5]) - hH (keyL [56, 46, r2, r3, r4, r5]) +
      hV (keyT [56, 46, r2, r3, r4, r5]) - hV (keyB [56, 46, r2, r3, r4, r5]) + FzF zq [56, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_46 :
    ∀ r2, r2 < 64 → allowed (code3 56 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 46, r2, r3, r4, r5]) - hH (keyL [56, 46, r2, r3, r4, r5]) +
      hV (keyT [56, 46, r2, r3, r4, r5]) - hV (keyB [56, 46, r2, r3, r4, r5]) + FzF zq [56, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_46 = true := by decide +kernel
  simp only [chkB56_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 47, r2, r3, r4, r5]) - hH (keyL [56, 47, r2, r3, r4, r5]) +
      hV (keyT [56, 47, r2, r3, r4, r5]) - hV (keyB [56, 47, r2, r3, r4, r5]) + FzF zq [56, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_47 :
    ∀ r2, r2 < 64 → allowed (code3 56 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 47, r2, r3, r4, r5]) - hH (keyL [56, 47, r2, r3, r4, r5]) +
      hV (keyT [56, 47, r2, r3, r4, r5]) - hV (keyB [56, 47, r2, r3, r4, r5]) + FzF zq [56, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_47 = true := by decide +kernel
  simp only [chkB56_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 48, r2, r3, r4, r5]) - hH (keyL [56, 48, r2, r3, r4, r5]) +
      hV (keyT [56, 48, r2, r3, r4, r5]) - hV (keyB [56, 48, r2, r3, r4, r5]) + FzF zq [56, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_48 :
    ∀ r2, r2 < 64 → allowed (code3 56 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 48, r2, r3, r4, r5]) - hH (keyL [56, 48, r2, r3, r4, r5]) +
      hV (keyT [56, 48, r2, r3, r4, r5]) - hV (keyB [56, 48, r2, r3, r4, r5]) + FzF zq [56, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_48 = true := by decide +kernel
  simp only [chkB56_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 49, r2, r3, r4, r5]) - hH (keyL [56, 49, r2, r3, r4, r5]) +
      hV (keyT [56, 49, r2, r3, r4, r5]) - hV (keyB [56, 49, r2, r3, r4, r5]) + FzF zq [56, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_49 :
    ∀ r2, r2 < 64 → allowed (code3 56 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 49, r2, r3, r4, r5]) - hH (keyL [56, 49, r2, r3, r4, r5]) +
      hV (keyT [56, 49, r2, r3, r4, r5]) - hV (keyB [56, 49, r2, r3, r4, r5]) + FzF zq [56, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_49 = true := by decide +kernel
  simp only [chkB56_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 50, r2, r3, r4, r5]) - hH (keyL [56, 50, r2, r3, r4, r5]) +
      hV (keyT [56, 50, r2, r3, r4, r5]) - hV (keyB [56, 50, r2, r3, r4, r5]) + FzF zq [56, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_50 :
    ∀ r2, r2 < 64 → allowed (code3 56 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 50, r2, r3, r4, r5]) - hH (keyL [56, 50, r2, r3, r4, r5]) +
      hV (keyT [56, 50, r2, r3, r4, r5]) - hV (keyB [56, 50, r2, r3, r4, r5]) + FzF zq [56, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_50 = true := by decide +kernel
  simp only [chkB56_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 51, r2, r3, r4, r5]) - hH (keyL [56, 51, r2, r3, r4, r5]) +
      hV (keyT [56, 51, r2, r3, r4, r5]) - hV (keyB [56, 51, r2, r3, r4, r5]) + FzF zq [56, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_51 :
    ∀ r2, r2 < 64 → allowed (code3 56 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 51, r2, r3, r4, r5]) - hH (keyL [56, 51, r2, r3, r4, r5]) +
      hV (keyT [56, 51, r2, r3, r4, r5]) - hV (keyB [56, 51, r2, r3, r4, r5]) + FzF zq [56, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_51 = true := by decide +kernel
  simp only [chkB56_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 52, r2, r3, r4, r5]) - hH (keyL [56, 52, r2, r3, r4, r5]) +
      hV (keyT [56, 52, r2, r3, r4, r5]) - hV (keyB [56, 52, r2, r3, r4, r5]) + FzF zq [56, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_52 :
    ∀ r2, r2 < 64 → allowed (code3 56 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 52, r2, r3, r4, r5]) - hH (keyL [56, 52, r2, r3, r4, r5]) +
      hV (keyT [56, 52, r2, r3, r4, r5]) - hV (keyB [56, 52, r2, r3, r4, r5]) + FzF zq [56, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_52 = true := by decide +kernel
  simp only [chkB56_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 53, r2, r3, r4, r5]) - hH (keyL [56, 53, r2, r3, r4, r5]) +
      hV (keyT [56, 53, r2, r3, r4, r5]) - hV (keyB [56, 53, r2, r3, r4, r5]) + FzF zq [56, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_53 :
    ∀ r2, r2 < 64 → allowed (code3 56 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 53, r2, r3, r4, r5]) - hH (keyL [56, 53, r2, r3, r4, r5]) +
      hV (keyT [56, 53, r2, r3, r4, r5]) - hV (keyB [56, 53, r2, r3, r4, r5]) + FzF zq [56, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_53 = true := by decide +kernel
  simp only [chkB56_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 54, r2, r3, r4, r5]) - hH (keyL [56, 54, r2, r3, r4, r5]) +
      hV (keyT [56, 54, r2, r3, r4, r5]) - hV (keyB [56, 54, r2, r3, r4, r5]) + FzF zq [56, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_54 :
    ∀ r2, r2 < 64 → allowed (code3 56 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 54, r2, r3, r4, r5]) - hH (keyL [56, 54, r2, r3, r4, r5]) +
      hV (keyT [56, 54, r2, r3, r4, r5]) - hV (keyB [56, 54, r2, r3, r4, r5]) + FzF zq [56, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_54 = true := by decide +kernel
  simp only [chkB56_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 55, r2, r3, r4, r5]) - hH (keyL [56, 55, r2, r3, r4, r5]) +
      hV (keyT [56, 55, r2, r3, r4, r5]) - hV (keyB [56, 55, r2, r3, r4, r5]) + FzF zq [56, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_55 :
    ∀ r2, r2 < 64 → allowed (code3 56 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 55, r2, r3, r4, r5]) - hH (keyL [56, 55, r2, r3, r4, r5]) +
      hV (keyT [56, 55, r2, r3, r4, r5]) - hV (keyB [56, 55, r2, r3, r4, r5]) + FzF zq [56, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_55 = true := by decide +kernel
  simp only [chkB56_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 56, r2, r3, r4, r5]) - hH (keyL [56, 56, r2, r3, r4, r5]) +
      hV (keyT [56, 56, r2, r3, r4, r5]) - hV (keyB [56, 56, r2, r3, r4, r5]) + FzF zq [56, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_56 :
    ∀ r2, r2 < 64 → allowed (code3 56 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 56, r2, r3, r4, r5]) - hH (keyL [56, 56, r2, r3, r4, r5]) +
      hV (keyT [56, 56, r2, r3, r4, r5]) - hV (keyB [56, 56, r2, r3, r4, r5]) + FzF zq [56, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_56 = true := by decide +kernel
  simp only [chkB56_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 57, r2, r3, r4, r5]) - hH (keyL [56, 57, r2, r3, r4, r5]) +
      hV (keyT [56, 57, r2, r3, r4, r5]) - hV (keyB [56, 57, r2, r3, r4, r5]) + FzF zq [56, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_57 :
    ∀ r2, r2 < 64 → allowed (code3 56 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 57, r2, r3, r4, r5]) - hH (keyL [56, 57, r2, r3, r4, r5]) +
      hV (keyT [56, 57, r2, r3, r4, r5]) - hV (keyB [56, 57, r2, r3, r4, r5]) + FzF zq [56, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_57 = true := by decide +kernel
  simp only [chkB56_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 58, r2, r3, r4, r5]) - hH (keyL [56, 58, r2, r3, r4, r5]) +
      hV (keyT [56, 58, r2, r3, r4, r5]) - hV (keyB [56, 58, r2, r3, r4, r5]) + FzF zq [56, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_58 :
    ∀ r2, r2 < 64 → allowed (code3 56 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 58, r2, r3, r4, r5]) - hH (keyL [56, 58, r2, r3, r4, r5]) +
      hV (keyT [56, 58, r2, r3, r4, r5]) - hV (keyB [56, 58, r2, r3, r4, r5]) + FzF zq [56, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_58 = true := by decide +kernel
  simp only [chkB56_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 59, r2, r3, r4, r5]) - hH (keyL [56, 59, r2, r3, r4, r5]) +
      hV (keyT [56, 59, r2, r3, r4, r5]) - hV (keyB [56, 59, r2, r3, r4, r5]) + FzF zq [56, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_59 :
    ∀ r2, r2 < 64 → allowed (code3 56 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 59, r2, r3, r4, r5]) - hH (keyL [56, 59, r2, r3, r4, r5]) +
      hV (keyT [56, 59, r2, r3, r4, r5]) - hV (keyB [56, 59, r2, r3, r4, r5]) + FzF zq [56, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_59 = true := by decide +kernel
  simp only [chkB56_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 60, r2, r3, r4, r5]) - hH (keyL [56, 60, r2, r3, r4, r5]) +
      hV (keyT [56, 60, r2, r3, r4, r5]) - hV (keyB [56, 60, r2, r3, r4, r5]) + FzF zq [56, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_60 :
    ∀ r2, r2 < 64 → allowed (code3 56 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 60, r2, r3, r4, r5]) - hH (keyL [56, 60, r2, r3, r4, r5]) +
      hV (keyT [56, 60, r2, r3, r4, r5]) - hV (keyB [56, 60, r2, r3, r4, r5]) + FzF zq [56, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_60 = true := by decide +kernel
  simp only [chkB56_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 61, r2, r3, r4, r5]) - hH (keyL [56, 61, r2, r3, r4, r5]) +
      hV (keyT [56, 61, r2, r3, r4, r5]) - hV (keyB [56, 61, r2, r3, r4, r5]) + FzF zq [56, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_61 :
    ∀ r2, r2 < 64 → allowed (code3 56 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 61, r2, r3, r4, r5]) - hH (keyL [56, 61, r2, r3, r4, r5]) +
      hV (keyT [56, 61, r2, r3, r4, r5]) - hV (keyB [56, 61, r2, r3, r4, r5]) + FzF zq [56, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_61 = true := by decide +kernel
  simp only [chkB56_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 62, r2, r3, r4, r5]) - hH (keyL [56, 62, r2, r3, r4, r5]) +
      hV (keyT [56, 62, r2, r3, r4, r5]) - hV (keyB [56, 62, r2, r3, r4, r5]) + FzF zq [56, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_62 :
    ∀ r2, r2 < 64 → allowed (code3 56 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 62, r2, r3, r4, r5]) - hH (keyL [56, 62, r2, r3, r4, r5]) +
      hV (keyT [56, 62, r2, r3, r4, r5]) - hV (keyB [56, 62, r2, r3, r4, r5]) + FzF zq [56, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_62 = true := by decide +kernel
  simp only [chkB56_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB56_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 56 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [56, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 63, r2, r3, r4, r5]) - hH (keyL [56, 63, r2, r3, r4, r5]) +
      hV (keyT [56, 63, r2, r3, r4, r5]) - hV (keyB [56, 63, r2, r3, r4, r5]) + FzF zq [56, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk56_63 :
    ∀ r2, r2 < 64 → allowed (code3 56 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, 63, r2, r3, r4, r5]) - hH (keyL [56, 63, r2, r3, r4, r5]) +
      hV (keyT [56, 63, r2, r3, r4, r5]) - hV (keyB [56, 63, r2, r3, r4, r5]) + FzF zq [56, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB56_63 = true := by decide +kernel
  simp only [chkB56_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 56 satisfies the certificate inequality. -/
theorem chk56 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 56 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [56, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [56, r1, r2, r3, r4, r5]) - hH (keyL [56, r1, r2, r3, r4, r5]) +
      hV (keyT [56, r1, r2, r3, r4, r5]) - hV (keyB [56, r1, r2, r3, r4, r5]) + FzF zq [56, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk56_0
  · exact chk56_1
  · exact chk56_2
  · exact chk56_3
  · exact chk56_4
  · exact chk56_5
  · exact chk56_6
  · exact chk56_7
  · exact chk56_8
  · exact chk56_9
  · exact chk56_10
  · exact chk56_11
  · exact chk56_12
  · exact chk56_13
  · exact chk56_14
  · exact chk56_15
  · exact chk56_16
  · exact chk56_17
  · exact chk56_18
  · exact chk56_19
  · exact chk56_20
  · exact chk56_21
  · exact chk56_22
  · exact chk56_23
  · exact chk56_24
  · exact chk56_25
  · exact chk56_26
  · exact chk56_27
  · exact chk56_28
  · exact chk56_29
  · exact chk56_30
  · exact chk56_31
  · exact chk56_32
  · exact chk56_33
  · exact chk56_34
  · exact chk56_35
  · exact chk56_36
  · exact chk56_37
  · exact chk56_38
  · exact chk56_39
  · exact chk56_40
  · exact chk56_41
  · exact chk56_42
  · exact chk56_43
  · exact chk56_44
  · exact chk56_45
  · exact chk56_46
  · exact chk56_47
  · exact chk56_48
  · exact chk56_49
  · exact chk56_50
  · exact chk56_51
  · exact chk56_52
  · exact chk56_53
  · exact chk56_54
  · exact chk56_55
  · exact chk56_56
  · exact chk56_57
  · exact chk56_58
  · exact chk56_59
  · exact chk56_60
  · exact chk56_61
  · exact chk56_62
  · exact chk56_63

end ThinCoupled.Proto6
