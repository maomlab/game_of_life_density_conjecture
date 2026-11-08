import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB45_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 0, r2, r3, r4, r5]) - hH (keyL [45, 0, r2, r3, r4, r5]) +
      hV (keyT [45, 0, r2, r3, r4, r5]) - hV (keyB [45, 0, r2, r3, r4, r5]) + FzF zq [45, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_0 :
    ∀ r2, r2 < 64 → allowed (code3 45 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 0, r2, r3, r4, r5]) - hH (keyL [45, 0, r2, r3, r4, r5]) +
      hV (keyT [45, 0, r2, r3, r4, r5]) - hV (keyB [45, 0, r2, r3, r4, r5]) + FzF zq [45, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_0 = true := by decide +kernel
  simp only [chkB45_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 1, r2, r3, r4, r5]) - hH (keyL [45, 1, r2, r3, r4, r5]) +
      hV (keyT [45, 1, r2, r3, r4, r5]) - hV (keyB [45, 1, r2, r3, r4, r5]) + FzF zq [45, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_1 :
    ∀ r2, r2 < 64 → allowed (code3 45 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 1, r2, r3, r4, r5]) - hH (keyL [45, 1, r2, r3, r4, r5]) +
      hV (keyT [45, 1, r2, r3, r4, r5]) - hV (keyB [45, 1, r2, r3, r4, r5]) + FzF zq [45, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_1 = true := by decide +kernel
  simp only [chkB45_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 2, r2, r3, r4, r5]) - hH (keyL [45, 2, r2, r3, r4, r5]) +
      hV (keyT [45, 2, r2, r3, r4, r5]) - hV (keyB [45, 2, r2, r3, r4, r5]) + FzF zq [45, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_2 :
    ∀ r2, r2 < 64 → allowed (code3 45 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 2, r2, r3, r4, r5]) - hH (keyL [45, 2, r2, r3, r4, r5]) +
      hV (keyT [45, 2, r2, r3, r4, r5]) - hV (keyB [45, 2, r2, r3, r4, r5]) + FzF zq [45, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_2 = true := by decide +kernel
  simp only [chkB45_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 3, r2, r3, r4, r5]) - hH (keyL [45, 3, r2, r3, r4, r5]) +
      hV (keyT [45, 3, r2, r3, r4, r5]) - hV (keyB [45, 3, r2, r3, r4, r5]) + FzF zq [45, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_3 :
    ∀ r2, r2 < 64 → allowed (code3 45 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 3, r2, r3, r4, r5]) - hH (keyL [45, 3, r2, r3, r4, r5]) +
      hV (keyT [45, 3, r2, r3, r4, r5]) - hV (keyB [45, 3, r2, r3, r4, r5]) + FzF zq [45, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_3 = true := by decide +kernel
  simp only [chkB45_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 4, r2, r3, r4, r5]) - hH (keyL [45, 4, r2, r3, r4, r5]) +
      hV (keyT [45, 4, r2, r3, r4, r5]) - hV (keyB [45, 4, r2, r3, r4, r5]) + FzF zq [45, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_4 :
    ∀ r2, r2 < 64 → allowed (code3 45 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 4, r2, r3, r4, r5]) - hH (keyL [45, 4, r2, r3, r4, r5]) +
      hV (keyT [45, 4, r2, r3, r4, r5]) - hV (keyB [45, 4, r2, r3, r4, r5]) + FzF zq [45, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_4 = true := by decide +kernel
  simp only [chkB45_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 5, r2, r3, r4, r5]) - hH (keyL [45, 5, r2, r3, r4, r5]) +
      hV (keyT [45, 5, r2, r3, r4, r5]) - hV (keyB [45, 5, r2, r3, r4, r5]) + FzF zq [45, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_5 :
    ∀ r2, r2 < 64 → allowed (code3 45 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 5, r2, r3, r4, r5]) - hH (keyL [45, 5, r2, r3, r4, r5]) +
      hV (keyT [45, 5, r2, r3, r4, r5]) - hV (keyB [45, 5, r2, r3, r4, r5]) + FzF zq [45, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_5 = true := by decide +kernel
  simp only [chkB45_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 6, r2, r3, r4, r5]) - hH (keyL [45, 6, r2, r3, r4, r5]) +
      hV (keyT [45, 6, r2, r3, r4, r5]) - hV (keyB [45, 6, r2, r3, r4, r5]) + FzF zq [45, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_6 :
    ∀ r2, r2 < 64 → allowed (code3 45 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 6, r2, r3, r4, r5]) - hH (keyL [45, 6, r2, r3, r4, r5]) +
      hV (keyT [45, 6, r2, r3, r4, r5]) - hV (keyB [45, 6, r2, r3, r4, r5]) + FzF zq [45, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_6 = true := by decide +kernel
  simp only [chkB45_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 7, r2, r3, r4, r5]) - hH (keyL [45, 7, r2, r3, r4, r5]) +
      hV (keyT [45, 7, r2, r3, r4, r5]) - hV (keyB [45, 7, r2, r3, r4, r5]) + FzF zq [45, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_7 :
    ∀ r2, r2 < 64 → allowed (code3 45 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 7, r2, r3, r4, r5]) - hH (keyL [45, 7, r2, r3, r4, r5]) +
      hV (keyT [45, 7, r2, r3, r4, r5]) - hV (keyB [45, 7, r2, r3, r4, r5]) + FzF zq [45, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_7 = true := by decide +kernel
  simp only [chkB45_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 8, r2, r3, r4, r5]) - hH (keyL [45, 8, r2, r3, r4, r5]) +
      hV (keyT [45, 8, r2, r3, r4, r5]) - hV (keyB [45, 8, r2, r3, r4, r5]) + FzF zq [45, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_8 :
    ∀ r2, r2 < 64 → allowed (code3 45 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 8, r2, r3, r4, r5]) - hH (keyL [45, 8, r2, r3, r4, r5]) +
      hV (keyT [45, 8, r2, r3, r4, r5]) - hV (keyB [45, 8, r2, r3, r4, r5]) + FzF zq [45, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_8 = true := by decide +kernel
  simp only [chkB45_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 9, r2, r3, r4, r5]) - hH (keyL [45, 9, r2, r3, r4, r5]) +
      hV (keyT [45, 9, r2, r3, r4, r5]) - hV (keyB [45, 9, r2, r3, r4, r5]) + FzF zq [45, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_9 :
    ∀ r2, r2 < 64 → allowed (code3 45 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 9, r2, r3, r4, r5]) - hH (keyL [45, 9, r2, r3, r4, r5]) +
      hV (keyT [45, 9, r2, r3, r4, r5]) - hV (keyB [45, 9, r2, r3, r4, r5]) + FzF zq [45, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_9 = true := by decide +kernel
  simp only [chkB45_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 10, r2, r3, r4, r5]) - hH (keyL [45, 10, r2, r3, r4, r5]) +
      hV (keyT [45, 10, r2, r3, r4, r5]) - hV (keyB [45, 10, r2, r3, r4, r5]) + FzF zq [45, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_10 :
    ∀ r2, r2 < 64 → allowed (code3 45 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 10, r2, r3, r4, r5]) - hH (keyL [45, 10, r2, r3, r4, r5]) +
      hV (keyT [45, 10, r2, r3, r4, r5]) - hV (keyB [45, 10, r2, r3, r4, r5]) + FzF zq [45, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_10 = true := by decide +kernel
  simp only [chkB45_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 11, r2, r3, r4, r5]) - hH (keyL [45, 11, r2, r3, r4, r5]) +
      hV (keyT [45, 11, r2, r3, r4, r5]) - hV (keyB [45, 11, r2, r3, r4, r5]) + FzF zq [45, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_11 :
    ∀ r2, r2 < 64 → allowed (code3 45 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 11, r2, r3, r4, r5]) - hH (keyL [45, 11, r2, r3, r4, r5]) +
      hV (keyT [45, 11, r2, r3, r4, r5]) - hV (keyB [45, 11, r2, r3, r4, r5]) + FzF zq [45, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_11 = true := by decide +kernel
  simp only [chkB45_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 12, r2, r3, r4, r5]) - hH (keyL [45, 12, r2, r3, r4, r5]) +
      hV (keyT [45, 12, r2, r3, r4, r5]) - hV (keyB [45, 12, r2, r3, r4, r5]) + FzF zq [45, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_12 :
    ∀ r2, r2 < 64 → allowed (code3 45 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 12, r2, r3, r4, r5]) - hH (keyL [45, 12, r2, r3, r4, r5]) +
      hV (keyT [45, 12, r2, r3, r4, r5]) - hV (keyB [45, 12, r2, r3, r4, r5]) + FzF zq [45, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_12 = true := by decide +kernel
  simp only [chkB45_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 13, r2, r3, r4, r5]) - hH (keyL [45, 13, r2, r3, r4, r5]) +
      hV (keyT [45, 13, r2, r3, r4, r5]) - hV (keyB [45, 13, r2, r3, r4, r5]) + FzF zq [45, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_13 :
    ∀ r2, r2 < 64 → allowed (code3 45 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 13, r2, r3, r4, r5]) - hH (keyL [45, 13, r2, r3, r4, r5]) +
      hV (keyT [45, 13, r2, r3, r4, r5]) - hV (keyB [45, 13, r2, r3, r4, r5]) + FzF zq [45, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_13 = true := by decide +kernel
  simp only [chkB45_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 14, r2, r3, r4, r5]) - hH (keyL [45, 14, r2, r3, r4, r5]) +
      hV (keyT [45, 14, r2, r3, r4, r5]) - hV (keyB [45, 14, r2, r3, r4, r5]) + FzF zq [45, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_14 :
    ∀ r2, r2 < 64 → allowed (code3 45 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 14, r2, r3, r4, r5]) - hH (keyL [45, 14, r2, r3, r4, r5]) +
      hV (keyT [45, 14, r2, r3, r4, r5]) - hV (keyB [45, 14, r2, r3, r4, r5]) + FzF zq [45, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_14 = true := by decide +kernel
  simp only [chkB45_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 15, r2, r3, r4, r5]) - hH (keyL [45, 15, r2, r3, r4, r5]) +
      hV (keyT [45, 15, r2, r3, r4, r5]) - hV (keyB [45, 15, r2, r3, r4, r5]) + FzF zq [45, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_15 :
    ∀ r2, r2 < 64 → allowed (code3 45 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 15, r2, r3, r4, r5]) - hH (keyL [45, 15, r2, r3, r4, r5]) +
      hV (keyT [45, 15, r2, r3, r4, r5]) - hV (keyB [45, 15, r2, r3, r4, r5]) + FzF zq [45, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_15 = true := by decide +kernel
  simp only [chkB45_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 16, r2, r3, r4, r5]) - hH (keyL [45, 16, r2, r3, r4, r5]) +
      hV (keyT [45, 16, r2, r3, r4, r5]) - hV (keyB [45, 16, r2, r3, r4, r5]) + FzF zq [45, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_16 :
    ∀ r2, r2 < 64 → allowed (code3 45 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 16, r2, r3, r4, r5]) - hH (keyL [45, 16, r2, r3, r4, r5]) +
      hV (keyT [45, 16, r2, r3, r4, r5]) - hV (keyB [45, 16, r2, r3, r4, r5]) + FzF zq [45, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_16 = true := by decide +kernel
  simp only [chkB45_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 17, r2, r3, r4, r5]) - hH (keyL [45, 17, r2, r3, r4, r5]) +
      hV (keyT [45, 17, r2, r3, r4, r5]) - hV (keyB [45, 17, r2, r3, r4, r5]) + FzF zq [45, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_17 :
    ∀ r2, r2 < 64 → allowed (code3 45 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 17, r2, r3, r4, r5]) - hH (keyL [45, 17, r2, r3, r4, r5]) +
      hV (keyT [45, 17, r2, r3, r4, r5]) - hV (keyB [45, 17, r2, r3, r4, r5]) + FzF zq [45, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_17 = true := by decide +kernel
  simp only [chkB45_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 18, r2, r3, r4, r5]) - hH (keyL [45, 18, r2, r3, r4, r5]) +
      hV (keyT [45, 18, r2, r3, r4, r5]) - hV (keyB [45, 18, r2, r3, r4, r5]) + FzF zq [45, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_18 :
    ∀ r2, r2 < 64 → allowed (code3 45 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 18, r2, r3, r4, r5]) - hH (keyL [45, 18, r2, r3, r4, r5]) +
      hV (keyT [45, 18, r2, r3, r4, r5]) - hV (keyB [45, 18, r2, r3, r4, r5]) + FzF zq [45, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_18 = true := by decide +kernel
  simp only [chkB45_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 19, r2, r3, r4, r5]) - hH (keyL [45, 19, r2, r3, r4, r5]) +
      hV (keyT [45, 19, r2, r3, r4, r5]) - hV (keyB [45, 19, r2, r3, r4, r5]) + FzF zq [45, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_19 :
    ∀ r2, r2 < 64 → allowed (code3 45 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 19, r2, r3, r4, r5]) - hH (keyL [45, 19, r2, r3, r4, r5]) +
      hV (keyT [45, 19, r2, r3, r4, r5]) - hV (keyB [45, 19, r2, r3, r4, r5]) + FzF zq [45, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_19 = true := by decide +kernel
  simp only [chkB45_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 20, r2, r3, r4, r5]) - hH (keyL [45, 20, r2, r3, r4, r5]) +
      hV (keyT [45, 20, r2, r3, r4, r5]) - hV (keyB [45, 20, r2, r3, r4, r5]) + FzF zq [45, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_20 :
    ∀ r2, r2 < 64 → allowed (code3 45 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 20, r2, r3, r4, r5]) - hH (keyL [45, 20, r2, r3, r4, r5]) +
      hV (keyT [45, 20, r2, r3, r4, r5]) - hV (keyB [45, 20, r2, r3, r4, r5]) + FzF zq [45, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_20 = true := by decide +kernel
  simp only [chkB45_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 21, r2, r3, r4, r5]) - hH (keyL [45, 21, r2, r3, r4, r5]) +
      hV (keyT [45, 21, r2, r3, r4, r5]) - hV (keyB [45, 21, r2, r3, r4, r5]) + FzF zq [45, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_21 :
    ∀ r2, r2 < 64 → allowed (code3 45 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 21, r2, r3, r4, r5]) - hH (keyL [45, 21, r2, r3, r4, r5]) +
      hV (keyT [45, 21, r2, r3, r4, r5]) - hV (keyB [45, 21, r2, r3, r4, r5]) + FzF zq [45, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_21 = true := by decide +kernel
  simp only [chkB45_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 22, r2, r3, r4, r5]) - hH (keyL [45, 22, r2, r3, r4, r5]) +
      hV (keyT [45, 22, r2, r3, r4, r5]) - hV (keyB [45, 22, r2, r3, r4, r5]) + FzF zq [45, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_22 :
    ∀ r2, r2 < 64 → allowed (code3 45 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 22, r2, r3, r4, r5]) - hH (keyL [45, 22, r2, r3, r4, r5]) +
      hV (keyT [45, 22, r2, r3, r4, r5]) - hV (keyB [45, 22, r2, r3, r4, r5]) + FzF zq [45, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_22 = true := by decide +kernel
  simp only [chkB45_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 23, r2, r3, r4, r5]) - hH (keyL [45, 23, r2, r3, r4, r5]) +
      hV (keyT [45, 23, r2, r3, r4, r5]) - hV (keyB [45, 23, r2, r3, r4, r5]) + FzF zq [45, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_23 :
    ∀ r2, r2 < 64 → allowed (code3 45 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 23, r2, r3, r4, r5]) - hH (keyL [45, 23, r2, r3, r4, r5]) +
      hV (keyT [45, 23, r2, r3, r4, r5]) - hV (keyB [45, 23, r2, r3, r4, r5]) + FzF zq [45, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_23 = true := by decide +kernel
  simp only [chkB45_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 24, r2, r3, r4, r5]) - hH (keyL [45, 24, r2, r3, r4, r5]) +
      hV (keyT [45, 24, r2, r3, r4, r5]) - hV (keyB [45, 24, r2, r3, r4, r5]) + FzF zq [45, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_24 :
    ∀ r2, r2 < 64 → allowed (code3 45 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 24, r2, r3, r4, r5]) - hH (keyL [45, 24, r2, r3, r4, r5]) +
      hV (keyT [45, 24, r2, r3, r4, r5]) - hV (keyB [45, 24, r2, r3, r4, r5]) + FzF zq [45, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_24 = true := by decide +kernel
  simp only [chkB45_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 25, r2, r3, r4, r5]) - hH (keyL [45, 25, r2, r3, r4, r5]) +
      hV (keyT [45, 25, r2, r3, r4, r5]) - hV (keyB [45, 25, r2, r3, r4, r5]) + FzF zq [45, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_25 :
    ∀ r2, r2 < 64 → allowed (code3 45 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 25, r2, r3, r4, r5]) - hH (keyL [45, 25, r2, r3, r4, r5]) +
      hV (keyT [45, 25, r2, r3, r4, r5]) - hV (keyB [45, 25, r2, r3, r4, r5]) + FzF zq [45, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_25 = true := by decide +kernel
  simp only [chkB45_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 26, r2, r3, r4, r5]) - hH (keyL [45, 26, r2, r3, r4, r5]) +
      hV (keyT [45, 26, r2, r3, r4, r5]) - hV (keyB [45, 26, r2, r3, r4, r5]) + FzF zq [45, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_26 :
    ∀ r2, r2 < 64 → allowed (code3 45 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 26, r2, r3, r4, r5]) - hH (keyL [45, 26, r2, r3, r4, r5]) +
      hV (keyT [45, 26, r2, r3, r4, r5]) - hV (keyB [45, 26, r2, r3, r4, r5]) + FzF zq [45, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_26 = true := by decide +kernel
  simp only [chkB45_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 27, r2, r3, r4, r5]) - hH (keyL [45, 27, r2, r3, r4, r5]) +
      hV (keyT [45, 27, r2, r3, r4, r5]) - hV (keyB [45, 27, r2, r3, r4, r5]) + FzF zq [45, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_27 :
    ∀ r2, r2 < 64 → allowed (code3 45 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 27, r2, r3, r4, r5]) - hH (keyL [45, 27, r2, r3, r4, r5]) +
      hV (keyT [45, 27, r2, r3, r4, r5]) - hV (keyB [45, 27, r2, r3, r4, r5]) + FzF zq [45, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_27 = true := by decide +kernel
  simp only [chkB45_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 28, r2, r3, r4, r5]) - hH (keyL [45, 28, r2, r3, r4, r5]) +
      hV (keyT [45, 28, r2, r3, r4, r5]) - hV (keyB [45, 28, r2, r3, r4, r5]) + FzF zq [45, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_28 :
    ∀ r2, r2 < 64 → allowed (code3 45 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 28, r2, r3, r4, r5]) - hH (keyL [45, 28, r2, r3, r4, r5]) +
      hV (keyT [45, 28, r2, r3, r4, r5]) - hV (keyB [45, 28, r2, r3, r4, r5]) + FzF zq [45, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_28 = true := by decide +kernel
  simp only [chkB45_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 29, r2, r3, r4, r5]) - hH (keyL [45, 29, r2, r3, r4, r5]) +
      hV (keyT [45, 29, r2, r3, r4, r5]) - hV (keyB [45, 29, r2, r3, r4, r5]) + FzF zq [45, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_29 :
    ∀ r2, r2 < 64 → allowed (code3 45 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 29, r2, r3, r4, r5]) - hH (keyL [45, 29, r2, r3, r4, r5]) +
      hV (keyT [45, 29, r2, r3, r4, r5]) - hV (keyB [45, 29, r2, r3, r4, r5]) + FzF zq [45, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_29 = true := by decide +kernel
  simp only [chkB45_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 30, r2, r3, r4, r5]) - hH (keyL [45, 30, r2, r3, r4, r5]) +
      hV (keyT [45, 30, r2, r3, r4, r5]) - hV (keyB [45, 30, r2, r3, r4, r5]) + FzF zq [45, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_30 :
    ∀ r2, r2 < 64 → allowed (code3 45 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 30, r2, r3, r4, r5]) - hH (keyL [45, 30, r2, r3, r4, r5]) +
      hV (keyT [45, 30, r2, r3, r4, r5]) - hV (keyB [45, 30, r2, r3, r4, r5]) + FzF zq [45, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_30 = true := by decide +kernel
  simp only [chkB45_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 31, r2, r3, r4, r5]) - hH (keyL [45, 31, r2, r3, r4, r5]) +
      hV (keyT [45, 31, r2, r3, r4, r5]) - hV (keyB [45, 31, r2, r3, r4, r5]) + FzF zq [45, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_31 :
    ∀ r2, r2 < 64 → allowed (code3 45 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 31, r2, r3, r4, r5]) - hH (keyL [45, 31, r2, r3, r4, r5]) +
      hV (keyT [45, 31, r2, r3, r4, r5]) - hV (keyB [45, 31, r2, r3, r4, r5]) + FzF zq [45, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_31 = true := by decide +kernel
  simp only [chkB45_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 32, r2, r3, r4, r5]) - hH (keyL [45, 32, r2, r3, r4, r5]) +
      hV (keyT [45, 32, r2, r3, r4, r5]) - hV (keyB [45, 32, r2, r3, r4, r5]) + FzF zq [45, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_32 :
    ∀ r2, r2 < 64 → allowed (code3 45 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 32, r2, r3, r4, r5]) - hH (keyL [45, 32, r2, r3, r4, r5]) +
      hV (keyT [45, 32, r2, r3, r4, r5]) - hV (keyB [45, 32, r2, r3, r4, r5]) + FzF zq [45, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_32 = true := by decide +kernel
  simp only [chkB45_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 33, r2, r3, r4, r5]) - hH (keyL [45, 33, r2, r3, r4, r5]) +
      hV (keyT [45, 33, r2, r3, r4, r5]) - hV (keyB [45, 33, r2, r3, r4, r5]) + FzF zq [45, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_33 :
    ∀ r2, r2 < 64 → allowed (code3 45 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 33, r2, r3, r4, r5]) - hH (keyL [45, 33, r2, r3, r4, r5]) +
      hV (keyT [45, 33, r2, r3, r4, r5]) - hV (keyB [45, 33, r2, r3, r4, r5]) + FzF zq [45, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_33 = true := by decide +kernel
  simp only [chkB45_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 34, r2, r3, r4, r5]) - hH (keyL [45, 34, r2, r3, r4, r5]) +
      hV (keyT [45, 34, r2, r3, r4, r5]) - hV (keyB [45, 34, r2, r3, r4, r5]) + FzF zq [45, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_34 :
    ∀ r2, r2 < 64 → allowed (code3 45 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 34, r2, r3, r4, r5]) - hH (keyL [45, 34, r2, r3, r4, r5]) +
      hV (keyT [45, 34, r2, r3, r4, r5]) - hV (keyB [45, 34, r2, r3, r4, r5]) + FzF zq [45, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_34 = true := by decide +kernel
  simp only [chkB45_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 35, r2, r3, r4, r5]) - hH (keyL [45, 35, r2, r3, r4, r5]) +
      hV (keyT [45, 35, r2, r3, r4, r5]) - hV (keyB [45, 35, r2, r3, r4, r5]) + FzF zq [45, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_35 :
    ∀ r2, r2 < 64 → allowed (code3 45 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 35, r2, r3, r4, r5]) - hH (keyL [45, 35, r2, r3, r4, r5]) +
      hV (keyT [45, 35, r2, r3, r4, r5]) - hV (keyB [45, 35, r2, r3, r4, r5]) + FzF zq [45, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_35 = true := by decide +kernel
  simp only [chkB45_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 36, r2, r3, r4, r5]) - hH (keyL [45, 36, r2, r3, r4, r5]) +
      hV (keyT [45, 36, r2, r3, r4, r5]) - hV (keyB [45, 36, r2, r3, r4, r5]) + FzF zq [45, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_36 :
    ∀ r2, r2 < 64 → allowed (code3 45 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 36, r2, r3, r4, r5]) - hH (keyL [45, 36, r2, r3, r4, r5]) +
      hV (keyT [45, 36, r2, r3, r4, r5]) - hV (keyB [45, 36, r2, r3, r4, r5]) + FzF zq [45, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_36 = true := by decide +kernel
  simp only [chkB45_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 37, r2, r3, r4, r5]) - hH (keyL [45, 37, r2, r3, r4, r5]) +
      hV (keyT [45, 37, r2, r3, r4, r5]) - hV (keyB [45, 37, r2, r3, r4, r5]) + FzF zq [45, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_37 :
    ∀ r2, r2 < 64 → allowed (code3 45 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 37, r2, r3, r4, r5]) - hH (keyL [45, 37, r2, r3, r4, r5]) +
      hV (keyT [45, 37, r2, r3, r4, r5]) - hV (keyB [45, 37, r2, r3, r4, r5]) + FzF zq [45, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_37 = true := by decide +kernel
  simp only [chkB45_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 38, r2, r3, r4, r5]) - hH (keyL [45, 38, r2, r3, r4, r5]) +
      hV (keyT [45, 38, r2, r3, r4, r5]) - hV (keyB [45, 38, r2, r3, r4, r5]) + FzF zq [45, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_38 :
    ∀ r2, r2 < 64 → allowed (code3 45 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 38, r2, r3, r4, r5]) - hH (keyL [45, 38, r2, r3, r4, r5]) +
      hV (keyT [45, 38, r2, r3, r4, r5]) - hV (keyB [45, 38, r2, r3, r4, r5]) + FzF zq [45, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_38 = true := by decide +kernel
  simp only [chkB45_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 39, r2, r3, r4, r5]) - hH (keyL [45, 39, r2, r3, r4, r5]) +
      hV (keyT [45, 39, r2, r3, r4, r5]) - hV (keyB [45, 39, r2, r3, r4, r5]) + FzF zq [45, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_39 :
    ∀ r2, r2 < 64 → allowed (code3 45 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 39, r2, r3, r4, r5]) - hH (keyL [45, 39, r2, r3, r4, r5]) +
      hV (keyT [45, 39, r2, r3, r4, r5]) - hV (keyB [45, 39, r2, r3, r4, r5]) + FzF zq [45, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_39 = true := by decide +kernel
  simp only [chkB45_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 40, r2, r3, r4, r5]) - hH (keyL [45, 40, r2, r3, r4, r5]) +
      hV (keyT [45, 40, r2, r3, r4, r5]) - hV (keyB [45, 40, r2, r3, r4, r5]) + FzF zq [45, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_40 :
    ∀ r2, r2 < 64 → allowed (code3 45 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 40, r2, r3, r4, r5]) - hH (keyL [45, 40, r2, r3, r4, r5]) +
      hV (keyT [45, 40, r2, r3, r4, r5]) - hV (keyB [45, 40, r2, r3, r4, r5]) + FzF zq [45, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_40 = true := by decide +kernel
  simp only [chkB45_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 41, r2, r3, r4, r5]) - hH (keyL [45, 41, r2, r3, r4, r5]) +
      hV (keyT [45, 41, r2, r3, r4, r5]) - hV (keyB [45, 41, r2, r3, r4, r5]) + FzF zq [45, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_41 :
    ∀ r2, r2 < 64 → allowed (code3 45 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 41, r2, r3, r4, r5]) - hH (keyL [45, 41, r2, r3, r4, r5]) +
      hV (keyT [45, 41, r2, r3, r4, r5]) - hV (keyB [45, 41, r2, r3, r4, r5]) + FzF zq [45, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_41 = true := by decide +kernel
  simp only [chkB45_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 42, r2, r3, r4, r5]) - hH (keyL [45, 42, r2, r3, r4, r5]) +
      hV (keyT [45, 42, r2, r3, r4, r5]) - hV (keyB [45, 42, r2, r3, r4, r5]) + FzF zq [45, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_42 :
    ∀ r2, r2 < 64 → allowed (code3 45 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 42, r2, r3, r4, r5]) - hH (keyL [45, 42, r2, r3, r4, r5]) +
      hV (keyT [45, 42, r2, r3, r4, r5]) - hV (keyB [45, 42, r2, r3, r4, r5]) + FzF zq [45, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_42 = true := by decide +kernel
  simp only [chkB45_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 43, r2, r3, r4, r5]) - hH (keyL [45, 43, r2, r3, r4, r5]) +
      hV (keyT [45, 43, r2, r3, r4, r5]) - hV (keyB [45, 43, r2, r3, r4, r5]) + FzF zq [45, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_43 :
    ∀ r2, r2 < 64 → allowed (code3 45 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 43, r2, r3, r4, r5]) - hH (keyL [45, 43, r2, r3, r4, r5]) +
      hV (keyT [45, 43, r2, r3, r4, r5]) - hV (keyB [45, 43, r2, r3, r4, r5]) + FzF zq [45, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_43 = true := by decide +kernel
  simp only [chkB45_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 44, r2, r3, r4, r5]) - hH (keyL [45, 44, r2, r3, r4, r5]) +
      hV (keyT [45, 44, r2, r3, r4, r5]) - hV (keyB [45, 44, r2, r3, r4, r5]) + FzF zq [45, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_44 :
    ∀ r2, r2 < 64 → allowed (code3 45 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 44, r2, r3, r4, r5]) - hH (keyL [45, 44, r2, r3, r4, r5]) +
      hV (keyT [45, 44, r2, r3, r4, r5]) - hV (keyB [45, 44, r2, r3, r4, r5]) + FzF zq [45, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_44 = true := by decide +kernel
  simp only [chkB45_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 45, r2, r3, r4, r5]) - hH (keyL [45, 45, r2, r3, r4, r5]) +
      hV (keyT [45, 45, r2, r3, r4, r5]) - hV (keyB [45, 45, r2, r3, r4, r5]) + FzF zq [45, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_45 :
    ∀ r2, r2 < 64 → allowed (code3 45 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 45, r2, r3, r4, r5]) - hH (keyL [45, 45, r2, r3, r4, r5]) +
      hV (keyT [45, 45, r2, r3, r4, r5]) - hV (keyB [45, 45, r2, r3, r4, r5]) + FzF zq [45, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_45 = true := by decide +kernel
  simp only [chkB45_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 46, r2, r3, r4, r5]) - hH (keyL [45, 46, r2, r3, r4, r5]) +
      hV (keyT [45, 46, r2, r3, r4, r5]) - hV (keyB [45, 46, r2, r3, r4, r5]) + FzF zq [45, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_46 :
    ∀ r2, r2 < 64 → allowed (code3 45 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 46, r2, r3, r4, r5]) - hH (keyL [45, 46, r2, r3, r4, r5]) +
      hV (keyT [45, 46, r2, r3, r4, r5]) - hV (keyB [45, 46, r2, r3, r4, r5]) + FzF zq [45, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_46 = true := by decide +kernel
  simp only [chkB45_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 47, r2, r3, r4, r5]) - hH (keyL [45, 47, r2, r3, r4, r5]) +
      hV (keyT [45, 47, r2, r3, r4, r5]) - hV (keyB [45, 47, r2, r3, r4, r5]) + FzF zq [45, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_47 :
    ∀ r2, r2 < 64 → allowed (code3 45 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 47, r2, r3, r4, r5]) - hH (keyL [45, 47, r2, r3, r4, r5]) +
      hV (keyT [45, 47, r2, r3, r4, r5]) - hV (keyB [45, 47, r2, r3, r4, r5]) + FzF zq [45, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_47 = true := by decide +kernel
  simp only [chkB45_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 48, r2, r3, r4, r5]) - hH (keyL [45, 48, r2, r3, r4, r5]) +
      hV (keyT [45, 48, r2, r3, r4, r5]) - hV (keyB [45, 48, r2, r3, r4, r5]) + FzF zq [45, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_48 :
    ∀ r2, r2 < 64 → allowed (code3 45 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 48, r2, r3, r4, r5]) - hH (keyL [45, 48, r2, r3, r4, r5]) +
      hV (keyT [45, 48, r2, r3, r4, r5]) - hV (keyB [45, 48, r2, r3, r4, r5]) + FzF zq [45, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_48 = true := by decide +kernel
  simp only [chkB45_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 49, r2, r3, r4, r5]) - hH (keyL [45, 49, r2, r3, r4, r5]) +
      hV (keyT [45, 49, r2, r3, r4, r5]) - hV (keyB [45, 49, r2, r3, r4, r5]) + FzF zq [45, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_49 :
    ∀ r2, r2 < 64 → allowed (code3 45 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 49, r2, r3, r4, r5]) - hH (keyL [45, 49, r2, r3, r4, r5]) +
      hV (keyT [45, 49, r2, r3, r4, r5]) - hV (keyB [45, 49, r2, r3, r4, r5]) + FzF zq [45, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_49 = true := by decide +kernel
  simp only [chkB45_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 50, r2, r3, r4, r5]) - hH (keyL [45, 50, r2, r3, r4, r5]) +
      hV (keyT [45, 50, r2, r3, r4, r5]) - hV (keyB [45, 50, r2, r3, r4, r5]) + FzF zq [45, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_50 :
    ∀ r2, r2 < 64 → allowed (code3 45 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 50, r2, r3, r4, r5]) - hH (keyL [45, 50, r2, r3, r4, r5]) +
      hV (keyT [45, 50, r2, r3, r4, r5]) - hV (keyB [45, 50, r2, r3, r4, r5]) + FzF zq [45, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_50 = true := by decide +kernel
  simp only [chkB45_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 51, r2, r3, r4, r5]) - hH (keyL [45, 51, r2, r3, r4, r5]) +
      hV (keyT [45, 51, r2, r3, r4, r5]) - hV (keyB [45, 51, r2, r3, r4, r5]) + FzF zq [45, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_51 :
    ∀ r2, r2 < 64 → allowed (code3 45 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 51, r2, r3, r4, r5]) - hH (keyL [45, 51, r2, r3, r4, r5]) +
      hV (keyT [45, 51, r2, r3, r4, r5]) - hV (keyB [45, 51, r2, r3, r4, r5]) + FzF zq [45, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_51 = true := by decide +kernel
  simp only [chkB45_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 52, r2, r3, r4, r5]) - hH (keyL [45, 52, r2, r3, r4, r5]) +
      hV (keyT [45, 52, r2, r3, r4, r5]) - hV (keyB [45, 52, r2, r3, r4, r5]) + FzF zq [45, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_52 :
    ∀ r2, r2 < 64 → allowed (code3 45 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 52, r2, r3, r4, r5]) - hH (keyL [45, 52, r2, r3, r4, r5]) +
      hV (keyT [45, 52, r2, r3, r4, r5]) - hV (keyB [45, 52, r2, r3, r4, r5]) + FzF zq [45, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_52 = true := by decide +kernel
  simp only [chkB45_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 53, r2, r3, r4, r5]) - hH (keyL [45, 53, r2, r3, r4, r5]) +
      hV (keyT [45, 53, r2, r3, r4, r5]) - hV (keyB [45, 53, r2, r3, r4, r5]) + FzF zq [45, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_53 :
    ∀ r2, r2 < 64 → allowed (code3 45 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 53, r2, r3, r4, r5]) - hH (keyL [45, 53, r2, r3, r4, r5]) +
      hV (keyT [45, 53, r2, r3, r4, r5]) - hV (keyB [45, 53, r2, r3, r4, r5]) + FzF zq [45, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_53 = true := by decide +kernel
  simp only [chkB45_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 54, r2, r3, r4, r5]) - hH (keyL [45, 54, r2, r3, r4, r5]) +
      hV (keyT [45, 54, r2, r3, r4, r5]) - hV (keyB [45, 54, r2, r3, r4, r5]) + FzF zq [45, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_54 :
    ∀ r2, r2 < 64 → allowed (code3 45 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 54, r2, r3, r4, r5]) - hH (keyL [45, 54, r2, r3, r4, r5]) +
      hV (keyT [45, 54, r2, r3, r4, r5]) - hV (keyB [45, 54, r2, r3, r4, r5]) + FzF zq [45, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_54 = true := by decide +kernel
  simp only [chkB45_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 55, r2, r3, r4, r5]) - hH (keyL [45, 55, r2, r3, r4, r5]) +
      hV (keyT [45, 55, r2, r3, r4, r5]) - hV (keyB [45, 55, r2, r3, r4, r5]) + FzF zq [45, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_55 :
    ∀ r2, r2 < 64 → allowed (code3 45 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 55, r2, r3, r4, r5]) - hH (keyL [45, 55, r2, r3, r4, r5]) +
      hV (keyT [45, 55, r2, r3, r4, r5]) - hV (keyB [45, 55, r2, r3, r4, r5]) + FzF zq [45, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_55 = true := by decide +kernel
  simp only [chkB45_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 56, r2, r3, r4, r5]) - hH (keyL [45, 56, r2, r3, r4, r5]) +
      hV (keyT [45, 56, r2, r3, r4, r5]) - hV (keyB [45, 56, r2, r3, r4, r5]) + FzF zq [45, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_56 :
    ∀ r2, r2 < 64 → allowed (code3 45 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 56, r2, r3, r4, r5]) - hH (keyL [45, 56, r2, r3, r4, r5]) +
      hV (keyT [45, 56, r2, r3, r4, r5]) - hV (keyB [45, 56, r2, r3, r4, r5]) + FzF zq [45, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_56 = true := by decide +kernel
  simp only [chkB45_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 57, r2, r3, r4, r5]) - hH (keyL [45, 57, r2, r3, r4, r5]) +
      hV (keyT [45, 57, r2, r3, r4, r5]) - hV (keyB [45, 57, r2, r3, r4, r5]) + FzF zq [45, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_57 :
    ∀ r2, r2 < 64 → allowed (code3 45 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 57, r2, r3, r4, r5]) - hH (keyL [45, 57, r2, r3, r4, r5]) +
      hV (keyT [45, 57, r2, r3, r4, r5]) - hV (keyB [45, 57, r2, r3, r4, r5]) + FzF zq [45, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_57 = true := by decide +kernel
  simp only [chkB45_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 58, r2, r3, r4, r5]) - hH (keyL [45, 58, r2, r3, r4, r5]) +
      hV (keyT [45, 58, r2, r3, r4, r5]) - hV (keyB [45, 58, r2, r3, r4, r5]) + FzF zq [45, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_58 :
    ∀ r2, r2 < 64 → allowed (code3 45 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 58, r2, r3, r4, r5]) - hH (keyL [45, 58, r2, r3, r4, r5]) +
      hV (keyT [45, 58, r2, r3, r4, r5]) - hV (keyB [45, 58, r2, r3, r4, r5]) + FzF zq [45, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_58 = true := by decide +kernel
  simp only [chkB45_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 59, r2, r3, r4, r5]) - hH (keyL [45, 59, r2, r3, r4, r5]) +
      hV (keyT [45, 59, r2, r3, r4, r5]) - hV (keyB [45, 59, r2, r3, r4, r5]) + FzF zq [45, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_59 :
    ∀ r2, r2 < 64 → allowed (code3 45 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 59, r2, r3, r4, r5]) - hH (keyL [45, 59, r2, r3, r4, r5]) +
      hV (keyT [45, 59, r2, r3, r4, r5]) - hV (keyB [45, 59, r2, r3, r4, r5]) + FzF zq [45, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_59 = true := by decide +kernel
  simp only [chkB45_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 60, r2, r3, r4, r5]) - hH (keyL [45, 60, r2, r3, r4, r5]) +
      hV (keyT [45, 60, r2, r3, r4, r5]) - hV (keyB [45, 60, r2, r3, r4, r5]) + FzF zq [45, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_60 :
    ∀ r2, r2 < 64 → allowed (code3 45 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 60, r2, r3, r4, r5]) - hH (keyL [45, 60, r2, r3, r4, r5]) +
      hV (keyT [45, 60, r2, r3, r4, r5]) - hV (keyB [45, 60, r2, r3, r4, r5]) + FzF zq [45, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_60 = true := by decide +kernel
  simp only [chkB45_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 61, r2, r3, r4, r5]) - hH (keyL [45, 61, r2, r3, r4, r5]) +
      hV (keyT [45, 61, r2, r3, r4, r5]) - hV (keyB [45, 61, r2, r3, r4, r5]) + FzF zq [45, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_61 :
    ∀ r2, r2 < 64 → allowed (code3 45 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 61, r2, r3, r4, r5]) - hH (keyL [45, 61, r2, r3, r4, r5]) +
      hV (keyT [45, 61, r2, r3, r4, r5]) - hV (keyB [45, 61, r2, r3, r4, r5]) + FzF zq [45, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_61 = true := by decide +kernel
  simp only [chkB45_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 62, r2, r3, r4, r5]) - hH (keyL [45, 62, r2, r3, r4, r5]) +
      hV (keyT [45, 62, r2, r3, r4, r5]) - hV (keyB [45, 62, r2, r3, r4, r5]) + FzF zq [45, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_62 :
    ∀ r2, r2 < 64 → allowed (code3 45 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 62, r2, r3, r4, r5]) - hH (keyL [45, 62, r2, r3, r4, r5]) +
      hV (keyT [45, 62, r2, r3, r4, r5]) - hV (keyB [45, 62, r2, r3, r4, r5]) + FzF zq [45, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_62 = true := by decide +kernel
  simp only [chkB45_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB45_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 45 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [45, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 63, r2, r3, r4, r5]) - hH (keyL [45, 63, r2, r3, r4, r5]) +
      hV (keyT [45, 63, r2, r3, r4, r5]) - hV (keyB [45, 63, r2, r3, r4, r5]) + FzF zq [45, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk45_63 :
    ∀ r2, r2 < 64 → allowed (code3 45 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, 63, r2, r3, r4, r5]) - hH (keyL [45, 63, r2, r3, r4, r5]) +
      hV (keyT [45, 63, r2, r3, r4, r5]) - hV (keyB [45, 63, r2, r3, r4, r5]) + FzF zq [45, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB45_63 = true := by decide +kernel
  simp only [chkB45_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 45 satisfies the certificate inequality. -/
theorem chk45 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 45 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [45, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [45, r1, r2, r3, r4, r5]) - hH (keyL [45, r1, r2, r3, r4, r5]) +
      hV (keyT [45, r1, r2, r3, r4, r5]) - hV (keyB [45, r1, r2, r3, r4, r5]) + FzF zq [45, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk45_0
  · exact chk45_1
  · exact chk45_2
  · exact chk45_3
  · exact chk45_4
  · exact chk45_5
  · exact chk45_6
  · exact chk45_7
  · exact chk45_8
  · exact chk45_9
  · exact chk45_10
  · exact chk45_11
  · exact chk45_12
  · exact chk45_13
  · exact chk45_14
  · exact chk45_15
  · exact chk45_16
  · exact chk45_17
  · exact chk45_18
  · exact chk45_19
  · exact chk45_20
  · exact chk45_21
  · exact chk45_22
  · exact chk45_23
  · exact chk45_24
  · exact chk45_25
  · exact chk45_26
  · exact chk45_27
  · exact chk45_28
  · exact chk45_29
  · exact chk45_30
  · exact chk45_31
  · exact chk45_32
  · exact chk45_33
  · exact chk45_34
  · exact chk45_35
  · exact chk45_36
  · exact chk45_37
  · exact chk45_38
  · exact chk45_39
  · exact chk45_40
  · exact chk45_41
  · exact chk45_42
  · exact chk45_43
  · exact chk45_44
  · exact chk45_45
  · exact chk45_46
  · exact chk45_47
  · exact chk45_48
  · exact chk45_49
  · exact chk45_50
  · exact chk45_51
  · exact chk45_52
  · exact chk45_53
  · exact chk45_54
  · exact chk45_55
  · exact chk45_56
  · exact chk45_57
  · exact chk45_58
  · exact chk45_59
  · exact chk45_60
  · exact chk45_61
  · exact chk45_62
  · exact chk45_63

end ThinCoupled.Proto6
