import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB50_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 0, r2, r3, r4, r5]) - hH (keyL [50, 0, r2, r3, r4, r5]) +
      hV (keyT [50, 0, r2, r3, r4, r5]) - hV (keyB [50, 0, r2, r3, r4, r5]) + FzF zq [50, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_0 :
    ∀ r2, r2 < 64 → allowed (code3 50 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 0, r2, r3, r4, r5]) - hH (keyL [50, 0, r2, r3, r4, r5]) +
      hV (keyT [50, 0, r2, r3, r4, r5]) - hV (keyB [50, 0, r2, r3, r4, r5]) + FzF zq [50, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_0 = true := by decide +kernel
  simp only [chkB50_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 1, r2, r3, r4, r5]) - hH (keyL [50, 1, r2, r3, r4, r5]) +
      hV (keyT [50, 1, r2, r3, r4, r5]) - hV (keyB [50, 1, r2, r3, r4, r5]) + FzF zq [50, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_1 :
    ∀ r2, r2 < 64 → allowed (code3 50 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 1, r2, r3, r4, r5]) - hH (keyL [50, 1, r2, r3, r4, r5]) +
      hV (keyT [50, 1, r2, r3, r4, r5]) - hV (keyB [50, 1, r2, r3, r4, r5]) + FzF zq [50, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_1 = true := by decide +kernel
  simp only [chkB50_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 2, r2, r3, r4, r5]) - hH (keyL [50, 2, r2, r3, r4, r5]) +
      hV (keyT [50, 2, r2, r3, r4, r5]) - hV (keyB [50, 2, r2, r3, r4, r5]) + FzF zq [50, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_2 :
    ∀ r2, r2 < 64 → allowed (code3 50 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 2, r2, r3, r4, r5]) - hH (keyL [50, 2, r2, r3, r4, r5]) +
      hV (keyT [50, 2, r2, r3, r4, r5]) - hV (keyB [50, 2, r2, r3, r4, r5]) + FzF zq [50, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_2 = true := by decide +kernel
  simp only [chkB50_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 3, r2, r3, r4, r5]) - hH (keyL [50, 3, r2, r3, r4, r5]) +
      hV (keyT [50, 3, r2, r3, r4, r5]) - hV (keyB [50, 3, r2, r3, r4, r5]) + FzF zq [50, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_3 :
    ∀ r2, r2 < 64 → allowed (code3 50 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 3, r2, r3, r4, r5]) - hH (keyL [50, 3, r2, r3, r4, r5]) +
      hV (keyT [50, 3, r2, r3, r4, r5]) - hV (keyB [50, 3, r2, r3, r4, r5]) + FzF zq [50, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_3 = true := by decide +kernel
  simp only [chkB50_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 4, r2, r3, r4, r5]) - hH (keyL [50, 4, r2, r3, r4, r5]) +
      hV (keyT [50, 4, r2, r3, r4, r5]) - hV (keyB [50, 4, r2, r3, r4, r5]) + FzF zq [50, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_4 :
    ∀ r2, r2 < 64 → allowed (code3 50 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 4, r2, r3, r4, r5]) - hH (keyL [50, 4, r2, r3, r4, r5]) +
      hV (keyT [50, 4, r2, r3, r4, r5]) - hV (keyB [50, 4, r2, r3, r4, r5]) + FzF zq [50, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_4 = true := by decide +kernel
  simp only [chkB50_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 5, r2, r3, r4, r5]) - hH (keyL [50, 5, r2, r3, r4, r5]) +
      hV (keyT [50, 5, r2, r3, r4, r5]) - hV (keyB [50, 5, r2, r3, r4, r5]) + FzF zq [50, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_5 :
    ∀ r2, r2 < 64 → allowed (code3 50 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 5, r2, r3, r4, r5]) - hH (keyL [50, 5, r2, r3, r4, r5]) +
      hV (keyT [50, 5, r2, r3, r4, r5]) - hV (keyB [50, 5, r2, r3, r4, r5]) + FzF zq [50, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_5 = true := by decide +kernel
  simp only [chkB50_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 6, r2, r3, r4, r5]) - hH (keyL [50, 6, r2, r3, r4, r5]) +
      hV (keyT [50, 6, r2, r3, r4, r5]) - hV (keyB [50, 6, r2, r3, r4, r5]) + FzF zq [50, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_6 :
    ∀ r2, r2 < 64 → allowed (code3 50 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 6, r2, r3, r4, r5]) - hH (keyL [50, 6, r2, r3, r4, r5]) +
      hV (keyT [50, 6, r2, r3, r4, r5]) - hV (keyB [50, 6, r2, r3, r4, r5]) + FzF zq [50, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_6 = true := by decide +kernel
  simp only [chkB50_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 7, r2, r3, r4, r5]) - hH (keyL [50, 7, r2, r3, r4, r5]) +
      hV (keyT [50, 7, r2, r3, r4, r5]) - hV (keyB [50, 7, r2, r3, r4, r5]) + FzF zq [50, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_7 :
    ∀ r2, r2 < 64 → allowed (code3 50 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 7, r2, r3, r4, r5]) - hH (keyL [50, 7, r2, r3, r4, r5]) +
      hV (keyT [50, 7, r2, r3, r4, r5]) - hV (keyB [50, 7, r2, r3, r4, r5]) + FzF zq [50, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_7 = true := by decide +kernel
  simp only [chkB50_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 8, r2, r3, r4, r5]) - hH (keyL [50, 8, r2, r3, r4, r5]) +
      hV (keyT [50, 8, r2, r3, r4, r5]) - hV (keyB [50, 8, r2, r3, r4, r5]) + FzF zq [50, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_8 :
    ∀ r2, r2 < 64 → allowed (code3 50 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 8, r2, r3, r4, r5]) - hH (keyL [50, 8, r2, r3, r4, r5]) +
      hV (keyT [50, 8, r2, r3, r4, r5]) - hV (keyB [50, 8, r2, r3, r4, r5]) + FzF zq [50, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_8 = true := by decide +kernel
  simp only [chkB50_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 9, r2, r3, r4, r5]) - hH (keyL [50, 9, r2, r3, r4, r5]) +
      hV (keyT [50, 9, r2, r3, r4, r5]) - hV (keyB [50, 9, r2, r3, r4, r5]) + FzF zq [50, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_9 :
    ∀ r2, r2 < 64 → allowed (code3 50 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 9, r2, r3, r4, r5]) - hH (keyL [50, 9, r2, r3, r4, r5]) +
      hV (keyT [50, 9, r2, r3, r4, r5]) - hV (keyB [50, 9, r2, r3, r4, r5]) + FzF zq [50, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_9 = true := by decide +kernel
  simp only [chkB50_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 10, r2, r3, r4, r5]) - hH (keyL [50, 10, r2, r3, r4, r5]) +
      hV (keyT [50, 10, r2, r3, r4, r5]) - hV (keyB [50, 10, r2, r3, r4, r5]) + FzF zq [50, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_10 :
    ∀ r2, r2 < 64 → allowed (code3 50 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 10, r2, r3, r4, r5]) - hH (keyL [50, 10, r2, r3, r4, r5]) +
      hV (keyT [50, 10, r2, r3, r4, r5]) - hV (keyB [50, 10, r2, r3, r4, r5]) + FzF zq [50, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_10 = true := by decide +kernel
  simp only [chkB50_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 11, r2, r3, r4, r5]) - hH (keyL [50, 11, r2, r3, r4, r5]) +
      hV (keyT [50, 11, r2, r3, r4, r5]) - hV (keyB [50, 11, r2, r3, r4, r5]) + FzF zq [50, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_11 :
    ∀ r2, r2 < 64 → allowed (code3 50 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 11, r2, r3, r4, r5]) - hH (keyL [50, 11, r2, r3, r4, r5]) +
      hV (keyT [50, 11, r2, r3, r4, r5]) - hV (keyB [50, 11, r2, r3, r4, r5]) + FzF zq [50, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_11 = true := by decide +kernel
  simp only [chkB50_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 12, r2, r3, r4, r5]) - hH (keyL [50, 12, r2, r3, r4, r5]) +
      hV (keyT [50, 12, r2, r3, r4, r5]) - hV (keyB [50, 12, r2, r3, r4, r5]) + FzF zq [50, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_12 :
    ∀ r2, r2 < 64 → allowed (code3 50 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 12, r2, r3, r4, r5]) - hH (keyL [50, 12, r2, r3, r4, r5]) +
      hV (keyT [50, 12, r2, r3, r4, r5]) - hV (keyB [50, 12, r2, r3, r4, r5]) + FzF zq [50, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_12 = true := by decide +kernel
  simp only [chkB50_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 13, r2, r3, r4, r5]) - hH (keyL [50, 13, r2, r3, r4, r5]) +
      hV (keyT [50, 13, r2, r3, r4, r5]) - hV (keyB [50, 13, r2, r3, r4, r5]) + FzF zq [50, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_13 :
    ∀ r2, r2 < 64 → allowed (code3 50 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 13, r2, r3, r4, r5]) - hH (keyL [50, 13, r2, r3, r4, r5]) +
      hV (keyT [50, 13, r2, r3, r4, r5]) - hV (keyB [50, 13, r2, r3, r4, r5]) + FzF zq [50, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_13 = true := by decide +kernel
  simp only [chkB50_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 14, r2, r3, r4, r5]) - hH (keyL [50, 14, r2, r3, r4, r5]) +
      hV (keyT [50, 14, r2, r3, r4, r5]) - hV (keyB [50, 14, r2, r3, r4, r5]) + FzF zq [50, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_14 :
    ∀ r2, r2 < 64 → allowed (code3 50 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 14, r2, r3, r4, r5]) - hH (keyL [50, 14, r2, r3, r4, r5]) +
      hV (keyT [50, 14, r2, r3, r4, r5]) - hV (keyB [50, 14, r2, r3, r4, r5]) + FzF zq [50, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_14 = true := by decide +kernel
  simp only [chkB50_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 15, r2, r3, r4, r5]) - hH (keyL [50, 15, r2, r3, r4, r5]) +
      hV (keyT [50, 15, r2, r3, r4, r5]) - hV (keyB [50, 15, r2, r3, r4, r5]) + FzF zq [50, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_15 :
    ∀ r2, r2 < 64 → allowed (code3 50 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 15, r2, r3, r4, r5]) - hH (keyL [50, 15, r2, r3, r4, r5]) +
      hV (keyT [50, 15, r2, r3, r4, r5]) - hV (keyB [50, 15, r2, r3, r4, r5]) + FzF zq [50, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_15 = true := by decide +kernel
  simp only [chkB50_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 16, r2, r3, r4, r5]) - hH (keyL [50, 16, r2, r3, r4, r5]) +
      hV (keyT [50, 16, r2, r3, r4, r5]) - hV (keyB [50, 16, r2, r3, r4, r5]) + FzF zq [50, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_16 :
    ∀ r2, r2 < 64 → allowed (code3 50 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 16, r2, r3, r4, r5]) - hH (keyL [50, 16, r2, r3, r4, r5]) +
      hV (keyT [50, 16, r2, r3, r4, r5]) - hV (keyB [50, 16, r2, r3, r4, r5]) + FzF zq [50, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_16 = true := by decide +kernel
  simp only [chkB50_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 17, r2, r3, r4, r5]) - hH (keyL [50, 17, r2, r3, r4, r5]) +
      hV (keyT [50, 17, r2, r3, r4, r5]) - hV (keyB [50, 17, r2, r3, r4, r5]) + FzF zq [50, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_17 :
    ∀ r2, r2 < 64 → allowed (code3 50 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 17, r2, r3, r4, r5]) - hH (keyL [50, 17, r2, r3, r4, r5]) +
      hV (keyT [50, 17, r2, r3, r4, r5]) - hV (keyB [50, 17, r2, r3, r4, r5]) + FzF zq [50, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_17 = true := by decide +kernel
  simp only [chkB50_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 18, r2, r3, r4, r5]) - hH (keyL [50, 18, r2, r3, r4, r5]) +
      hV (keyT [50, 18, r2, r3, r4, r5]) - hV (keyB [50, 18, r2, r3, r4, r5]) + FzF zq [50, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_18 :
    ∀ r2, r2 < 64 → allowed (code3 50 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 18, r2, r3, r4, r5]) - hH (keyL [50, 18, r2, r3, r4, r5]) +
      hV (keyT [50, 18, r2, r3, r4, r5]) - hV (keyB [50, 18, r2, r3, r4, r5]) + FzF zq [50, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_18 = true := by decide +kernel
  simp only [chkB50_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 19, r2, r3, r4, r5]) - hH (keyL [50, 19, r2, r3, r4, r5]) +
      hV (keyT [50, 19, r2, r3, r4, r5]) - hV (keyB [50, 19, r2, r3, r4, r5]) + FzF zq [50, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_19 :
    ∀ r2, r2 < 64 → allowed (code3 50 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 19, r2, r3, r4, r5]) - hH (keyL [50, 19, r2, r3, r4, r5]) +
      hV (keyT [50, 19, r2, r3, r4, r5]) - hV (keyB [50, 19, r2, r3, r4, r5]) + FzF zq [50, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_19 = true := by decide +kernel
  simp only [chkB50_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 20, r2, r3, r4, r5]) - hH (keyL [50, 20, r2, r3, r4, r5]) +
      hV (keyT [50, 20, r2, r3, r4, r5]) - hV (keyB [50, 20, r2, r3, r4, r5]) + FzF zq [50, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_20 :
    ∀ r2, r2 < 64 → allowed (code3 50 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 20, r2, r3, r4, r5]) - hH (keyL [50, 20, r2, r3, r4, r5]) +
      hV (keyT [50, 20, r2, r3, r4, r5]) - hV (keyB [50, 20, r2, r3, r4, r5]) + FzF zq [50, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_20 = true := by decide +kernel
  simp only [chkB50_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 21, r2, r3, r4, r5]) - hH (keyL [50, 21, r2, r3, r4, r5]) +
      hV (keyT [50, 21, r2, r3, r4, r5]) - hV (keyB [50, 21, r2, r3, r4, r5]) + FzF zq [50, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_21 :
    ∀ r2, r2 < 64 → allowed (code3 50 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 21, r2, r3, r4, r5]) - hH (keyL [50, 21, r2, r3, r4, r5]) +
      hV (keyT [50, 21, r2, r3, r4, r5]) - hV (keyB [50, 21, r2, r3, r4, r5]) + FzF zq [50, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_21 = true := by decide +kernel
  simp only [chkB50_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 22, r2, r3, r4, r5]) - hH (keyL [50, 22, r2, r3, r4, r5]) +
      hV (keyT [50, 22, r2, r3, r4, r5]) - hV (keyB [50, 22, r2, r3, r4, r5]) + FzF zq [50, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_22 :
    ∀ r2, r2 < 64 → allowed (code3 50 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 22, r2, r3, r4, r5]) - hH (keyL [50, 22, r2, r3, r4, r5]) +
      hV (keyT [50, 22, r2, r3, r4, r5]) - hV (keyB [50, 22, r2, r3, r4, r5]) + FzF zq [50, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_22 = true := by decide +kernel
  simp only [chkB50_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 23, r2, r3, r4, r5]) - hH (keyL [50, 23, r2, r3, r4, r5]) +
      hV (keyT [50, 23, r2, r3, r4, r5]) - hV (keyB [50, 23, r2, r3, r4, r5]) + FzF zq [50, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_23 :
    ∀ r2, r2 < 64 → allowed (code3 50 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 23, r2, r3, r4, r5]) - hH (keyL [50, 23, r2, r3, r4, r5]) +
      hV (keyT [50, 23, r2, r3, r4, r5]) - hV (keyB [50, 23, r2, r3, r4, r5]) + FzF zq [50, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_23 = true := by decide +kernel
  simp only [chkB50_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 24, r2, r3, r4, r5]) - hH (keyL [50, 24, r2, r3, r4, r5]) +
      hV (keyT [50, 24, r2, r3, r4, r5]) - hV (keyB [50, 24, r2, r3, r4, r5]) + FzF zq [50, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_24 :
    ∀ r2, r2 < 64 → allowed (code3 50 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 24, r2, r3, r4, r5]) - hH (keyL [50, 24, r2, r3, r4, r5]) +
      hV (keyT [50, 24, r2, r3, r4, r5]) - hV (keyB [50, 24, r2, r3, r4, r5]) + FzF zq [50, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_24 = true := by decide +kernel
  simp only [chkB50_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 25, r2, r3, r4, r5]) - hH (keyL [50, 25, r2, r3, r4, r5]) +
      hV (keyT [50, 25, r2, r3, r4, r5]) - hV (keyB [50, 25, r2, r3, r4, r5]) + FzF zq [50, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_25 :
    ∀ r2, r2 < 64 → allowed (code3 50 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 25, r2, r3, r4, r5]) - hH (keyL [50, 25, r2, r3, r4, r5]) +
      hV (keyT [50, 25, r2, r3, r4, r5]) - hV (keyB [50, 25, r2, r3, r4, r5]) + FzF zq [50, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_25 = true := by decide +kernel
  simp only [chkB50_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 26, r2, r3, r4, r5]) - hH (keyL [50, 26, r2, r3, r4, r5]) +
      hV (keyT [50, 26, r2, r3, r4, r5]) - hV (keyB [50, 26, r2, r3, r4, r5]) + FzF zq [50, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_26 :
    ∀ r2, r2 < 64 → allowed (code3 50 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 26, r2, r3, r4, r5]) - hH (keyL [50, 26, r2, r3, r4, r5]) +
      hV (keyT [50, 26, r2, r3, r4, r5]) - hV (keyB [50, 26, r2, r3, r4, r5]) + FzF zq [50, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_26 = true := by decide +kernel
  simp only [chkB50_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 27, r2, r3, r4, r5]) - hH (keyL [50, 27, r2, r3, r4, r5]) +
      hV (keyT [50, 27, r2, r3, r4, r5]) - hV (keyB [50, 27, r2, r3, r4, r5]) + FzF zq [50, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_27 :
    ∀ r2, r2 < 64 → allowed (code3 50 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 27, r2, r3, r4, r5]) - hH (keyL [50, 27, r2, r3, r4, r5]) +
      hV (keyT [50, 27, r2, r3, r4, r5]) - hV (keyB [50, 27, r2, r3, r4, r5]) + FzF zq [50, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_27 = true := by decide +kernel
  simp only [chkB50_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 28, r2, r3, r4, r5]) - hH (keyL [50, 28, r2, r3, r4, r5]) +
      hV (keyT [50, 28, r2, r3, r4, r5]) - hV (keyB [50, 28, r2, r3, r4, r5]) + FzF zq [50, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_28 :
    ∀ r2, r2 < 64 → allowed (code3 50 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 28, r2, r3, r4, r5]) - hH (keyL [50, 28, r2, r3, r4, r5]) +
      hV (keyT [50, 28, r2, r3, r4, r5]) - hV (keyB [50, 28, r2, r3, r4, r5]) + FzF zq [50, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_28 = true := by decide +kernel
  simp only [chkB50_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 29, r2, r3, r4, r5]) - hH (keyL [50, 29, r2, r3, r4, r5]) +
      hV (keyT [50, 29, r2, r3, r4, r5]) - hV (keyB [50, 29, r2, r3, r4, r5]) + FzF zq [50, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_29 :
    ∀ r2, r2 < 64 → allowed (code3 50 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 29, r2, r3, r4, r5]) - hH (keyL [50, 29, r2, r3, r4, r5]) +
      hV (keyT [50, 29, r2, r3, r4, r5]) - hV (keyB [50, 29, r2, r3, r4, r5]) + FzF zq [50, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_29 = true := by decide +kernel
  simp only [chkB50_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 30, r2, r3, r4, r5]) - hH (keyL [50, 30, r2, r3, r4, r5]) +
      hV (keyT [50, 30, r2, r3, r4, r5]) - hV (keyB [50, 30, r2, r3, r4, r5]) + FzF zq [50, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_30 :
    ∀ r2, r2 < 64 → allowed (code3 50 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 30, r2, r3, r4, r5]) - hH (keyL [50, 30, r2, r3, r4, r5]) +
      hV (keyT [50, 30, r2, r3, r4, r5]) - hV (keyB [50, 30, r2, r3, r4, r5]) + FzF zq [50, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_30 = true := by decide +kernel
  simp only [chkB50_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 31, r2, r3, r4, r5]) - hH (keyL [50, 31, r2, r3, r4, r5]) +
      hV (keyT [50, 31, r2, r3, r4, r5]) - hV (keyB [50, 31, r2, r3, r4, r5]) + FzF zq [50, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_31 :
    ∀ r2, r2 < 64 → allowed (code3 50 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 31, r2, r3, r4, r5]) - hH (keyL [50, 31, r2, r3, r4, r5]) +
      hV (keyT [50, 31, r2, r3, r4, r5]) - hV (keyB [50, 31, r2, r3, r4, r5]) + FzF zq [50, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_31 = true := by decide +kernel
  simp only [chkB50_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 32, r2, r3, r4, r5]) - hH (keyL [50, 32, r2, r3, r4, r5]) +
      hV (keyT [50, 32, r2, r3, r4, r5]) - hV (keyB [50, 32, r2, r3, r4, r5]) + FzF zq [50, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_32 :
    ∀ r2, r2 < 64 → allowed (code3 50 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 32, r2, r3, r4, r5]) - hH (keyL [50, 32, r2, r3, r4, r5]) +
      hV (keyT [50, 32, r2, r3, r4, r5]) - hV (keyB [50, 32, r2, r3, r4, r5]) + FzF zq [50, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_32 = true := by decide +kernel
  simp only [chkB50_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 33, r2, r3, r4, r5]) - hH (keyL [50, 33, r2, r3, r4, r5]) +
      hV (keyT [50, 33, r2, r3, r4, r5]) - hV (keyB [50, 33, r2, r3, r4, r5]) + FzF zq [50, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_33 :
    ∀ r2, r2 < 64 → allowed (code3 50 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 33, r2, r3, r4, r5]) - hH (keyL [50, 33, r2, r3, r4, r5]) +
      hV (keyT [50, 33, r2, r3, r4, r5]) - hV (keyB [50, 33, r2, r3, r4, r5]) + FzF zq [50, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_33 = true := by decide +kernel
  simp only [chkB50_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 34, r2, r3, r4, r5]) - hH (keyL [50, 34, r2, r3, r4, r5]) +
      hV (keyT [50, 34, r2, r3, r4, r5]) - hV (keyB [50, 34, r2, r3, r4, r5]) + FzF zq [50, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_34 :
    ∀ r2, r2 < 64 → allowed (code3 50 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 34, r2, r3, r4, r5]) - hH (keyL [50, 34, r2, r3, r4, r5]) +
      hV (keyT [50, 34, r2, r3, r4, r5]) - hV (keyB [50, 34, r2, r3, r4, r5]) + FzF zq [50, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_34 = true := by decide +kernel
  simp only [chkB50_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 35, r2, r3, r4, r5]) - hH (keyL [50, 35, r2, r3, r4, r5]) +
      hV (keyT [50, 35, r2, r3, r4, r5]) - hV (keyB [50, 35, r2, r3, r4, r5]) + FzF zq [50, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_35 :
    ∀ r2, r2 < 64 → allowed (code3 50 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 35, r2, r3, r4, r5]) - hH (keyL [50, 35, r2, r3, r4, r5]) +
      hV (keyT [50, 35, r2, r3, r4, r5]) - hV (keyB [50, 35, r2, r3, r4, r5]) + FzF zq [50, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_35 = true := by decide +kernel
  simp only [chkB50_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 36, r2, r3, r4, r5]) - hH (keyL [50, 36, r2, r3, r4, r5]) +
      hV (keyT [50, 36, r2, r3, r4, r5]) - hV (keyB [50, 36, r2, r3, r4, r5]) + FzF zq [50, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_36 :
    ∀ r2, r2 < 64 → allowed (code3 50 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 36, r2, r3, r4, r5]) - hH (keyL [50, 36, r2, r3, r4, r5]) +
      hV (keyT [50, 36, r2, r3, r4, r5]) - hV (keyB [50, 36, r2, r3, r4, r5]) + FzF zq [50, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_36 = true := by decide +kernel
  simp only [chkB50_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 37, r2, r3, r4, r5]) - hH (keyL [50, 37, r2, r3, r4, r5]) +
      hV (keyT [50, 37, r2, r3, r4, r5]) - hV (keyB [50, 37, r2, r3, r4, r5]) + FzF zq [50, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_37 :
    ∀ r2, r2 < 64 → allowed (code3 50 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 37, r2, r3, r4, r5]) - hH (keyL [50, 37, r2, r3, r4, r5]) +
      hV (keyT [50, 37, r2, r3, r4, r5]) - hV (keyB [50, 37, r2, r3, r4, r5]) + FzF zq [50, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_37 = true := by decide +kernel
  simp only [chkB50_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 38, r2, r3, r4, r5]) - hH (keyL [50, 38, r2, r3, r4, r5]) +
      hV (keyT [50, 38, r2, r3, r4, r5]) - hV (keyB [50, 38, r2, r3, r4, r5]) + FzF zq [50, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_38 :
    ∀ r2, r2 < 64 → allowed (code3 50 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 38, r2, r3, r4, r5]) - hH (keyL [50, 38, r2, r3, r4, r5]) +
      hV (keyT [50, 38, r2, r3, r4, r5]) - hV (keyB [50, 38, r2, r3, r4, r5]) + FzF zq [50, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_38 = true := by decide +kernel
  simp only [chkB50_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 39, r2, r3, r4, r5]) - hH (keyL [50, 39, r2, r3, r4, r5]) +
      hV (keyT [50, 39, r2, r3, r4, r5]) - hV (keyB [50, 39, r2, r3, r4, r5]) + FzF zq [50, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_39 :
    ∀ r2, r2 < 64 → allowed (code3 50 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 39, r2, r3, r4, r5]) - hH (keyL [50, 39, r2, r3, r4, r5]) +
      hV (keyT [50, 39, r2, r3, r4, r5]) - hV (keyB [50, 39, r2, r3, r4, r5]) + FzF zq [50, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_39 = true := by decide +kernel
  simp only [chkB50_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 40, r2, r3, r4, r5]) - hH (keyL [50, 40, r2, r3, r4, r5]) +
      hV (keyT [50, 40, r2, r3, r4, r5]) - hV (keyB [50, 40, r2, r3, r4, r5]) + FzF zq [50, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_40 :
    ∀ r2, r2 < 64 → allowed (code3 50 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 40, r2, r3, r4, r5]) - hH (keyL [50, 40, r2, r3, r4, r5]) +
      hV (keyT [50, 40, r2, r3, r4, r5]) - hV (keyB [50, 40, r2, r3, r4, r5]) + FzF zq [50, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_40 = true := by decide +kernel
  simp only [chkB50_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 41, r2, r3, r4, r5]) - hH (keyL [50, 41, r2, r3, r4, r5]) +
      hV (keyT [50, 41, r2, r3, r4, r5]) - hV (keyB [50, 41, r2, r3, r4, r5]) + FzF zq [50, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_41 :
    ∀ r2, r2 < 64 → allowed (code3 50 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 41, r2, r3, r4, r5]) - hH (keyL [50, 41, r2, r3, r4, r5]) +
      hV (keyT [50, 41, r2, r3, r4, r5]) - hV (keyB [50, 41, r2, r3, r4, r5]) + FzF zq [50, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_41 = true := by decide +kernel
  simp only [chkB50_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 42, r2, r3, r4, r5]) - hH (keyL [50, 42, r2, r3, r4, r5]) +
      hV (keyT [50, 42, r2, r3, r4, r5]) - hV (keyB [50, 42, r2, r3, r4, r5]) + FzF zq [50, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_42 :
    ∀ r2, r2 < 64 → allowed (code3 50 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 42, r2, r3, r4, r5]) - hH (keyL [50, 42, r2, r3, r4, r5]) +
      hV (keyT [50, 42, r2, r3, r4, r5]) - hV (keyB [50, 42, r2, r3, r4, r5]) + FzF zq [50, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_42 = true := by decide +kernel
  simp only [chkB50_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 43, r2, r3, r4, r5]) - hH (keyL [50, 43, r2, r3, r4, r5]) +
      hV (keyT [50, 43, r2, r3, r4, r5]) - hV (keyB [50, 43, r2, r3, r4, r5]) + FzF zq [50, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_43 :
    ∀ r2, r2 < 64 → allowed (code3 50 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 43, r2, r3, r4, r5]) - hH (keyL [50, 43, r2, r3, r4, r5]) +
      hV (keyT [50, 43, r2, r3, r4, r5]) - hV (keyB [50, 43, r2, r3, r4, r5]) + FzF zq [50, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_43 = true := by decide +kernel
  simp only [chkB50_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 44, r2, r3, r4, r5]) - hH (keyL [50, 44, r2, r3, r4, r5]) +
      hV (keyT [50, 44, r2, r3, r4, r5]) - hV (keyB [50, 44, r2, r3, r4, r5]) + FzF zq [50, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_44 :
    ∀ r2, r2 < 64 → allowed (code3 50 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 44, r2, r3, r4, r5]) - hH (keyL [50, 44, r2, r3, r4, r5]) +
      hV (keyT [50, 44, r2, r3, r4, r5]) - hV (keyB [50, 44, r2, r3, r4, r5]) + FzF zq [50, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_44 = true := by decide +kernel
  simp only [chkB50_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 45, r2, r3, r4, r5]) - hH (keyL [50, 45, r2, r3, r4, r5]) +
      hV (keyT [50, 45, r2, r3, r4, r5]) - hV (keyB [50, 45, r2, r3, r4, r5]) + FzF zq [50, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_45 :
    ∀ r2, r2 < 64 → allowed (code3 50 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 45, r2, r3, r4, r5]) - hH (keyL [50, 45, r2, r3, r4, r5]) +
      hV (keyT [50, 45, r2, r3, r4, r5]) - hV (keyB [50, 45, r2, r3, r4, r5]) + FzF zq [50, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_45 = true := by decide +kernel
  simp only [chkB50_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 46, r2, r3, r4, r5]) - hH (keyL [50, 46, r2, r3, r4, r5]) +
      hV (keyT [50, 46, r2, r3, r4, r5]) - hV (keyB [50, 46, r2, r3, r4, r5]) + FzF zq [50, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_46 :
    ∀ r2, r2 < 64 → allowed (code3 50 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 46, r2, r3, r4, r5]) - hH (keyL [50, 46, r2, r3, r4, r5]) +
      hV (keyT [50, 46, r2, r3, r4, r5]) - hV (keyB [50, 46, r2, r3, r4, r5]) + FzF zq [50, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_46 = true := by decide +kernel
  simp only [chkB50_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 47, r2, r3, r4, r5]) - hH (keyL [50, 47, r2, r3, r4, r5]) +
      hV (keyT [50, 47, r2, r3, r4, r5]) - hV (keyB [50, 47, r2, r3, r4, r5]) + FzF zq [50, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_47 :
    ∀ r2, r2 < 64 → allowed (code3 50 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 47, r2, r3, r4, r5]) - hH (keyL [50, 47, r2, r3, r4, r5]) +
      hV (keyT [50, 47, r2, r3, r4, r5]) - hV (keyB [50, 47, r2, r3, r4, r5]) + FzF zq [50, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_47 = true := by decide +kernel
  simp only [chkB50_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 48, r2, r3, r4, r5]) - hH (keyL [50, 48, r2, r3, r4, r5]) +
      hV (keyT [50, 48, r2, r3, r4, r5]) - hV (keyB [50, 48, r2, r3, r4, r5]) + FzF zq [50, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_48 :
    ∀ r2, r2 < 64 → allowed (code3 50 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 48, r2, r3, r4, r5]) - hH (keyL [50, 48, r2, r3, r4, r5]) +
      hV (keyT [50, 48, r2, r3, r4, r5]) - hV (keyB [50, 48, r2, r3, r4, r5]) + FzF zq [50, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_48 = true := by decide +kernel
  simp only [chkB50_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 49, r2, r3, r4, r5]) - hH (keyL [50, 49, r2, r3, r4, r5]) +
      hV (keyT [50, 49, r2, r3, r4, r5]) - hV (keyB [50, 49, r2, r3, r4, r5]) + FzF zq [50, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_49 :
    ∀ r2, r2 < 64 → allowed (code3 50 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 49, r2, r3, r4, r5]) - hH (keyL [50, 49, r2, r3, r4, r5]) +
      hV (keyT [50, 49, r2, r3, r4, r5]) - hV (keyB [50, 49, r2, r3, r4, r5]) + FzF zq [50, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_49 = true := by decide +kernel
  simp only [chkB50_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 50, r2, r3, r4, r5]) - hH (keyL [50, 50, r2, r3, r4, r5]) +
      hV (keyT [50, 50, r2, r3, r4, r5]) - hV (keyB [50, 50, r2, r3, r4, r5]) + FzF zq [50, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_50 :
    ∀ r2, r2 < 64 → allowed (code3 50 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 50, r2, r3, r4, r5]) - hH (keyL [50, 50, r2, r3, r4, r5]) +
      hV (keyT [50, 50, r2, r3, r4, r5]) - hV (keyB [50, 50, r2, r3, r4, r5]) + FzF zq [50, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_50 = true := by decide +kernel
  simp only [chkB50_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 51, r2, r3, r4, r5]) - hH (keyL [50, 51, r2, r3, r4, r5]) +
      hV (keyT [50, 51, r2, r3, r4, r5]) - hV (keyB [50, 51, r2, r3, r4, r5]) + FzF zq [50, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_51 :
    ∀ r2, r2 < 64 → allowed (code3 50 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 51, r2, r3, r4, r5]) - hH (keyL [50, 51, r2, r3, r4, r5]) +
      hV (keyT [50, 51, r2, r3, r4, r5]) - hV (keyB [50, 51, r2, r3, r4, r5]) + FzF zq [50, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_51 = true := by decide +kernel
  simp only [chkB50_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 52, r2, r3, r4, r5]) - hH (keyL [50, 52, r2, r3, r4, r5]) +
      hV (keyT [50, 52, r2, r3, r4, r5]) - hV (keyB [50, 52, r2, r3, r4, r5]) + FzF zq [50, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_52 :
    ∀ r2, r2 < 64 → allowed (code3 50 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 52, r2, r3, r4, r5]) - hH (keyL [50, 52, r2, r3, r4, r5]) +
      hV (keyT [50, 52, r2, r3, r4, r5]) - hV (keyB [50, 52, r2, r3, r4, r5]) + FzF zq [50, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_52 = true := by decide +kernel
  simp only [chkB50_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 53, r2, r3, r4, r5]) - hH (keyL [50, 53, r2, r3, r4, r5]) +
      hV (keyT [50, 53, r2, r3, r4, r5]) - hV (keyB [50, 53, r2, r3, r4, r5]) + FzF zq [50, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_53 :
    ∀ r2, r2 < 64 → allowed (code3 50 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 53, r2, r3, r4, r5]) - hH (keyL [50, 53, r2, r3, r4, r5]) +
      hV (keyT [50, 53, r2, r3, r4, r5]) - hV (keyB [50, 53, r2, r3, r4, r5]) + FzF zq [50, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_53 = true := by decide +kernel
  simp only [chkB50_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 54, r2, r3, r4, r5]) - hH (keyL [50, 54, r2, r3, r4, r5]) +
      hV (keyT [50, 54, r2, r3, r4, r5]) - hV (keyB [50, 54, r2, r3, r4, r5]) + FzF zq [50, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_54 :
    ∀ r2, r2 < 64 → allowed (code3 50 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 54, r2, r3, r4, r5]) - hH (keyL [50, 54, r2, r3, r4, r5]) +
      hV (keyT [50, 54, r2, r3, r4, r5]) - hV (keyB [50, 54, r2, r3, r4, r5]) + FzF zq [50, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_54 = true := by decide +kernel
  simp only [chkB50_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 55, r2, r3, r4, r5]) - hH (keyL [50, 55, r2, r3, r4, r5]) +
      hV (keyT [50, 55, r2, r3, r4, r5]) - hV (keyB [50, 55, r2, r3, r4, r5]) + FzF zq [50, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_55 :
    ∀ r2, r2 < 64 → allowed (code3 50 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 55, r2, r3, r4, r5]) - hH (keyL [50, 55, r2, r3, r4, r5]) +
      hV (keyT [50, 55, r2, r3, r4, r5]) - hV (keyB [50, 55, r2, r3, r4, r5]) + FzF zq [50, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_55 = true := by decide +kernel
  simp only [chkB50_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 56, r2, r3, r4, r5]) - hH (keyL [50, 56, r2, r3, r4, r5]) +
      hV (keyT [50, 56, r2, r3, r4, r5]) - hV (keyB [50, 56, r2, r3, r4, r5]) + FzF zq [50, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_56 :
    ∀ r2, r2 < 64 → allowed (code3 50 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 56, r2, r3, r4, r5]) - hH (keyL [50, 56, r2, r3, r4, r5]) +
      hV (keyT [50, 56, r2, r3, r4, r5]) - hV (keyB [50, 56, r2, r3, r4, r5]) + FzF zq [50, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_56 = true := by decide +kernel
  simp only [chkB50_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 57, r2, r3, r4, r5]) - hH (keyL [50, 57, r2, r3, r4, r5]) +
      hV (keyT [50, 57, r2, r3, r4, r5]) - hV (keyB [50, 57, r2, r3, r4, r5]) + FzF zq [50, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_57 :
    ∀ r2, r2 < 64 → allowed (code3 50 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 57, r2, r3, r4, r5]) - hH (keyL [50, 57, r2, r3, r4, r5]) +
      hV (keyT [50, 57, r2, r3, r4, r5]) - hV (keyB [50, 57, r2, r3, r4, r5]) + FzF zq [50, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_57 = true := by decide +kernel
  simp only [chkB50_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 58, r2, r3, r4, r5]) - hH (keyL [50, 58, r2, r3, r4, r5]) +
      hV (keyT [50, 58, r2, r3, r4, r5]) - hV (keyB [50, 58, r2, r3, r4, r5]) + FzF zq [50, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_58 :
    ∀ r2, r2 < 64 → allowed (code3 50 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 58, r2, r3, r4, r5]) - hH (keyL [50, 58, r2, r3, r4, r5]) +
      hV (keyT [50, 58, r2, r3, r4, r5]) - hV (keyB [50, 58, r2, r3, r4, r5]) + FzF zq [50, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_58 = true := by decide +kernel
  simp only [chkB50_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 59, r2, r3, r4, r5]) - hH (keyL [50, 59, r2, r3, r4, r5]) +
      hV (keyT [50, 59, r2, r3, r4, r5]) - hV (keyB [50, 59, r2, r3, r4, r5]) + FzF zq [50, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_59 :
    ∀ r2, r2 < 64 → allowed (code3 50 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 59, r2, r3, r4, r5]) - hH (keyL [50, 59, r2, r3, r4, r5]) +
      hV (keyT [50, 59, r2, r3, r4, r5]) - hV (keyB [50, 59, r2, r3, r4, r5]) + FzF zq [50, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_59 = true := by decide +kernel
  simp only [chkB50_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 60, r2, r3, r4, r5]) - hH (keyL [50, 60, r2, r3, r4, r5]) +
      hV (keyT [50, 60, r2, r3, r4, r5]) - hV (keyB [50, 60, r2, r3, r4, r5]) + FzF zq [50, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_60 :
    ∀ r2, r2 < 64 → allowed (code3 50 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 60, r2, r3, r4, r5]) - hH (keyL [50, 60, r2, r3, r4, r5]) +
      hV (keyT [50, 60, r2, r3, r4, r5]) - hV (keyB [50, 60, r2, r3, r4, r5]) + FzF zq [50, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_60 = true := by decide +kernel
  simp only [chkB50_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 61, r2, r3, r4, r5]) - hH (keyL [50, 61, r2, r3, r4, r5]) +
      hV (keyT [50, 61, r2, r3, r4, r5]) - hV (keyB [50, 61, r2, r3, r4, r5]) + FzF zq [50, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_61 :
    ∀ r2, r2 < 64 → allowed (code3 50 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 61, r2, r3, r4, r5]) - hH (keyL [50, 61, r2, r3, r4, r5]) +
      hV (keyT [50, 61, r2, r3, r4, r5]) - hV (keyB [50, 61, r2, r3, r4, r5]) + FzF zq [50, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_61 = true := by decide +kernel
  simp only [chkB50_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 62, r2, r3, r4, r5]) - hH (keyL [50, 62, r2, r3, r4, r5]) +
      hV (keyT [50, 62, r2, r3, r4, r5]) - hV (keyB [50, 62, r2, r3, r4, r5]) + FzF zq [50, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_62 :
    ∀ r2, r2 < 64 → allowed (code3 50 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 62, r2, r3, r4, r5]) - hH (keyL [50, 62, r2, r3, r4, r5]) +
      hV (keyT [50, 62, r2, r3, r4, r5]) - hV (keyB [50, 62, r2, r3, r4, r5]) + FzF zq [50, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_62 = true := by decide +kernel
  simp only [chkB50_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB50_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 50 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [50, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 63, r2, r3, r4, r5]) - hH (keyL [50, 63, r2, r3, r4, r5]) +
      hV (keyT [50, 63, r2, r3, r4, r5]) - hV (keyB [50, 63, r2, r3, r4, r5]) + FzF zq [50, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk50_63 :
    ∀ r2, r2 < 64 → allowed (code3 50 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, 63, r2, r3, r4, r5]) - hH (keyL [50, 63, r2, r3, r4, r5]) +
      hV (keyT [50, 63, r2, r3, r4, r5]) - hV (keyB [50, 63, r2, r3, r4, r5]) + FzF zq [50, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB50_63 = true := by decide +kernel
  simp only [chkB50_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 50 satisfies the certificate inequality. -/
theorem chk50 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 50 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [50, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [50, r1, r2, r3, r4, r5]) - hH (keyL [50, r1, r2, r3, r4, r5]) +
      hV (keyT [50, r1, r2, r3, r4, r5]) - hV (keyB [50, r1, r2, r3, r4, r5]) + FzF zq [50, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk50_0
  · exact chk50_1
  · exact chk50_2
  · exact chk50_3
  · exact chk50_4
  · exact chk50_5
  · exact chk50_6
  · exact chk50_7
  · exact chk50_8
  · exact chk50_9
  · exact chk50_10
  · exact chk50_11
  · exact chk50_12
  · exact chk50_13
  · exact chk50_14
  · exact chk50_15
  · exact chk50_16
  · exact chk50_17
  · exact chk50_18
  · exact chk50_19
  · exact chk50_20
  · exact chk50_21
  · exact chk50_22
  · exact chk50_23
  · exact chk50_24
  · exact chk50_25
  · exact chk50_26
  · exact chk50_27
  · exact chk50_28
  · exact chk50_29
  · exact chk50_30
  · exact chk50_31
  · exact chk50_32
  · exact chk50_33
  · exact chk50_34
  · exact chk50_35
  · exact chk50_36
  · exact chk50_37
  · exact chk50_38
  · exact chk50_39
  · exact chk50_40
  · exact chk50_41
  · exact chk50_42
  · exact chk50_43
  · exact chk50_44
  · exact chk50_45
  · exact chk50_46
  · exact chk50_47
  · exact chk50_48
  · exact chk50_49
  · exact chk50_50
  · exact chk50_51
  · exact chk50_52
  · exact chk50_53
  · exact chk50_54
  · exact chk50_55
  · exact chk50_56
  · exact chk50_57
  · exact chk50_58
  · exact chk50_59
  · exact chk50_60
  · exact chk50_61
  · exact chk50_62
  · exact chk50_63

end ThinCoupled.Proto6
