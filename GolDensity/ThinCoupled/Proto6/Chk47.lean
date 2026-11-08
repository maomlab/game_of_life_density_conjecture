import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB47_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 0, r2, r3, r4, r5]) - hH (keyL [47, 0, r2, r3, r4, r5]) +
      hV (keyT [47, 0, r2, r3, r4, r5]) - hV (keyB [47, 0, r2, r3, r4, r5]) + FzF zq [47, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_0 :
    ∀ r2, r2 < 64 → allowed (code3 47 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 0, r2, r3, r4, r5]) - hH (keyL [47, 0, r2, r3, r4, r5]) +
      hV (keyT [47, 0, r2, r3, r4, r5]) - hV (keyB [47, 0, r2, r3, r4, r5]) + FzF zq [47, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_0 = true := by decide +kernel
  simp only [chkB47_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 1, r2, r3, r4, r5]) - hH (keyL [47, 1, r2, r3, r4, r5]) +
      hV (keyT [47, 1, r2, r3, r4, r5]) - hV (keyB [47, 1, r2, r3, r4, r5]) + FzF zq [47, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_1 :
    ∀ r2, r2 < 64 → allowed (code3 47 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 1, r2, r3, r4, r5]) - hH (keyL [47, 1, r2, r3, r4, r5]) +
      hV (keyT [47, 1, r2, r3, r4, r5]) - hV (keyB [47, 1, r2, r3, r4, r5]) + FzF zq [47, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_1 = true := by decide +kernel
  simp only [chkB47_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 2, r2, r3, r4, r5]) - hH (keyL [47, 2, r2, r3, r4, r5]) +
      hV (keyT [47, 2, r2, r3, r4, r5]) - hV (keyB [47, 2, r2, r3, r4, r5]) + FzF zq [47, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_2 :
    ∀ r2, r2 < 64 → allowed (code3 47 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 2, r2, r3, r4, r5]) - hH (keyL [47, 2, r2, r3, r4, r5]) +
      hV (keyT [47, 2, r2, r3, r4, r5]) - hV (keyB [47, 2, r2, r3, r4, r5]) + FzF zq [47, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_2 = true := by decide +kernel
  simp only [chkB47_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 3, r2, r3, r4, r5]) - hH (keyL [47, 3, r2, r3, r4, r5]) +
      hV (keyT [47, 3, r2, r3, r4, r5]) - hV (keyB [47, 3, r2, r3, r4, r5]) + FzF zq [47, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_3 :
    ∀ r2, r2 < 64 → allowed (code3 47 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 3, r2, r3, r4, r5]) - hH (keyL [47, 3, r2, r3, r4, r5]) +
      hV (keyT [47, 3, r2, r3, r4, r5]) - hV (keyB [47, 3, r2, r3, r4, r5]) + FzF zq [47, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_3 = true := by decide +kernel
  simp only [chkB47_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 4, r2, r3, r4, r5]) - hH (keyL [47, 4, r2, r3, r4, r5]) +
      hV (keyT [47, 4, r2, r3, r4, r5]) - hV (keyB [47, 4, r2, r3, r4, r5]) + FzF zq [47, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_4 :
    ∀ r2, r2 < 64 → allowed (code3 47 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 4, r2, r3, r4, r5]) - hH (keyL [47, 4, r2, r3, r4, r5]) +
      hV (keyT [47, 4, r2, r3, r4, r5]) - hV (keyB [47, 4, r2, r3, r4, r5]) + FzF zq [47, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_4 = true := by decide +kernel
  simp only [chkB47_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 5, r2, r3, r4, r5]) - hH (keyL [47, 5, r2, r3, r4, r5]) +
      hV (keyT [47, 5, r2, r3, r4, r5]) - hV (keyB [47, 5, r2, r3, r4, r5]) + FzF zq [47, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_5 :
    ∀ r2, r2 < 64 → allowed (code3 47 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 5, r2, r3, r4, r5]) - hH (keyL [47, 5, r2, r3, r4, r5]) +
      hV (keyT [47, 5, r2, r3, r4, r5]) - hV (keyB [47, 5, r2, r3, r4, r5]) + FzF zq [47, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_5 = true := by decide +kernel
  simp only [chkB47_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 6, r2, r3, r4, r5]) - hH (keyL [47, 6, r2, r3, r4, r5]) +
      hV (keyT [47, 6, r2, r3, r4, r5]) - hV (keyB [47, 6, r2, r3, r4, r5]) + FzF zq [47, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_6 :
    ∀ r2, r2 < 64 → allowed (code3 47 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 6, r2, r3, r4, r5]) - hH (keyL [47, 6, r2, r3, r4, r5]) +
      hV (keyT [47, 6, r2, r3, r4, r5]) - hV (keyB [47, 6, r2, r3, r4, r5]) + FzF zq [47, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_6 = true := by decide +kernel
  simp only [chkB47_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 7, r2, r3, r4, r5]) - hH (keyL [47, 7, r2, r3, r4, r5]) +
      hV (keyT [47, 7, r2, r3, r4, r5]) - hV (keyB [47, 7, r2, r3, r4, r5]) + FzF zq [47, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_7 :
    ∀ r2, r2 < 64 → allowed (code3 47 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 7, r2, r3, r4, r5]) - hH (keyL [47, 7, r2, r3, r4, r5]) +
      hV (keyT [47, 7, r2, r3, r4, r5]) - hV (keyB [47, 7, r2, r3, r4, r5]) + FzF zq [47, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_7 = true := by decide +kernel
  simp only [chkB47_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 8, r2, r3, r4, r5]) - hH (keyL [47, 8, r2, r3, r4, r5]) +
      hV (keyT [47, 8, r2, r3, r4, r5]) - hV (keyB [47, 8, r2, r3, r4, r5]) + FzF zq [47, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_8 :
    ∀ r2, r2 < 64 → allowed (code3 47 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 8, r2, r3, r4, r5]) - hH (keyL [47, 8, r2, r3, r4, r5]) +
      hV (keyT [47, 8, r2, r3, r4, r5]) - hV (keyB [47, 8, r2, r3, r4, r5]) + FzF zq [47, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_8 = true := by decide +kernel
  simp only [chkB47_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 9, r2, r3, r4, r5]) - hH (keyL [47, 9, r2, r3, r4, r5]) +
      hV (keyT [47, 9, r2, r3, r4, r5]) - hV (keyB [47, 9, r2, r3, r4, r5]) + FzF zq [47, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_9 :
    ∀ r2, r2 < 64 → allowed (code3 47 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 9, r2, r3, r4, r5]) - hH (keyL [47, 9, r2, r3, r4, r5]) +
      hV (keyT [47, 9, r2, r3, r4, r5]) - hV (keyB [47, 9, r2, r3, r4, r5]) + FzF zq [47, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_9 = true := by decide +kernel
  simp only [chkB47_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 10, r2, r3, r4, r5]) - hH (keyL [47, 10, r2, r3, r4, r5]) +
      hV (keyT [47, 10, r2, r3, r4, r5]) - hV (keyB [47, 10, r2, r3, r4, r5]) + FzF zq [47, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_10 :
    ∀ r2, r2 < 64 → allowed (code3 47 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 10, r2, r3, r4, r5]) - hH (keyL [47, 10, r2, r3, r4, r5]) +
      hV (keyT [47, 10, r2, r3, r4, r5]) - hV (keyB [47, 10, r2, r3, r4, r5]) + FzF zq [47, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_10 = true := by decide +kernel
  simp only [chkB47_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 11, r2, r3, r4, r5]) - hH (keyL [47, 11, r2, r3, r4, r5]) +
      hV (keyT [47, 11, r2, r3, r4, r5]) - hV (keyB [47, 11, r2, r3, r4, r5]) + FzF zq [47, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_11 :
    ∀ r2, r2 < 64 → allowed (code3 47 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 11, r2, r3, r4, r5]) - hH (keyL [47, 11, r2, r3, r4, r5]) +
      hV (keyT [47, 11, r2, r3, r4, r5]) - hV (keyB [47, 11, r2, r3, r4, r5]) + FzF zq [47, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_11 = true := by decide +kernel
  simp only [chkB47_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 12, r2, r3, r4, r5]) - hH (keyL [47, 12, r2, r3, r4, r5]) +
      hV (keyT [47, 12, r2, r3, r4, r5]) - hV (keyB [47, 12, r2, r3, r4, r5]) + FzF zq [47, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_12 :
    ∀ r2, r2 < 64 → allowed (code3 47 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 12, r2, r3, r4, r5]) - hH (keyL [47, 12, r2, r3, r4, r5]) +
      hV (keyT [47, 12, r2, r3, r4, r5]) - hV (keyB [47, 12, r2, r3, r4, r5]) + FzF zq [47, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_12 = true := by decide +kernel
  simp only [chkB47_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 13, r2, r3, r4, r5]) - hH (keyL [47, 13, r2, r3, r4, r5]) +
      hV (keyT [47, 13, r2, r3, r4, r5]) - hV (keyB [47, 13, r2, r3, r4, r5]) + FzF zq [47, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_13 :
    ∀ r2, r2 < 64 → allowed (code3 47 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 13, r2, r3, r4, r5]) - hH (keyL [47, 13, r2, r3, r4, r5]) +
      hV (keyT [47, 13, r2, r3, r4, r5]) - hV (keyB [47, 13, r2, r3, r4, r5]) + FzF zq [47, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_13 = true := by decide +kernel
  simp only [chkB47_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 14, r2, r3, r4, r5]) - hH (keyL [47, 14, r2, r3, r4, r5]) +
      hV (keyT [47, 14, r2, r3, r4, r5]) - hV (keyB [47, 14, r2, r3, r4, r5]) + FzF zq [47, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_14 :
    ∀ r2, r2 < 64 → allowed (code3 47 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 14, r2, r3, r4, r5]) - hH (keyL [47, 14, r2, r3, r4, r5]) +
      hV (keyT [47, 14, r2, r3, r4, r5]) - hV (keyB [47, 14, r2, r3, r4, r5]) + FzF zq [47, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_14 = true := by decide +kernel
  simp only [chkB47_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 15, r2, r3, r4, r5]) - hH (keyL [47, 15, r2, r3, r4, r5]) +
      hV (keyT [47, 15, r2, r3, r4, r5]) - hV (keyB [47, 15, r2, r3, r4, r5]) + FzF zq [47, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_15 :
    ∀ r2, r2 < 64 → allowed (code3 47 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 15, r2, r3, r4, r5]) - hH (keyL [47, 15, r2, r3, r4, r5]) +
      hV (keyT [47, 15, r2, r3, r4, r5]) - hV (keyB [47, 15, r2, r3, r4, r5]) + FzF zq [47, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_15 = true := by decide +kernel
  simp only [chkB47_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 16, r2, r3, r4, r5]) - hH (keyL [47, 16, r2, r3, r4, r5]) +
      hV (keyT [47, 16, r2, r3, r4, r5]) - hV (keyB [47, 16, r2, r3, r4, r5]) + FzF zq [47, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_16 :
    ∀ r2, r2 < 64 → allowed (code3 47 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 16, r2, r3, r4, r5]) - hH (keyL [47, 16, r2, r3, r4, r5]) +
      hV (keyT [47, 16, r2, r3, r4, r5]) - hV (keyB [47, 16, r2, r3, r4, r5]) + FzF zq [47, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_16 = true := by decide +kernel
  simp only [chkB47_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 17, r2, r3, r4, r5]) - hH (keyL [47, 17, r2, r3, r4, r5]) +
      hV (keyT [47, 17, r2, r3, r4, r5]) - hV (keyB [47, 17, r2, r3, r4, r5]) + FzF zq [47, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_17 :
    ∀ r2, r2 < 64 → allowed (code3 47 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 17, r2, r3, r4, r5]) - hH (keyL [47, 17, r2, r3, r4, r5]) +
      hV (keyT [47, 17, r2, r3, r4, r5]) - hV (keyB [47, 17, r2, r3, r4, r5]) + FzF zq [47, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_17 = true := by decide +kernel
  simp only [chkB47_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 18, r2, r3, r4, r5]) - hH (keyL [47, 18, r2, r3, r4, r5]) +
      hV (keyT [47, 18, r2, r3, r4, r5]) - hV (keyB [47, 18, r2, r3, r4, r5]) + FzF zq [47, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_18 :
    ∀ r2, r2 < 64 → allowed (code3 47 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 18, r2, r3, r4, r5]) - hH (keyL [47, 18, r2, r3, r4, r5]) +
      hV (keyT [47, 18, r2, r3, r4, r5]) - hV (keyB [47, 18, r2, r3, r4, r5]) + FzF zq [47, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_18 = true := by decide +kernel
  simp only [chkB47_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 19, r2, r3, r4, r5]) - hH (keyL [47, 19, r2, r3, r4, r5]) +
      hV (keyT [47, 19, r2, r3, r4, r5]) - hV (keyB [47, 19, r2, r3, r4, r5]) + FzF zq [47, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_19 :
    ∀ r2, r2 < 64 → allowed (code3 47 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 19, r2, r3, r4, r5]) - hH (keyL [47, 19, r2, r3, r4, r5]) +
      hV (keyT [47, 19, r2, r3, r4, r5]) - hV (keyB [47, 19, r2, r3, r4, r5]) + FzF zq [47, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_19 = true := by decide +kernel
  simp only [chkB47_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 20, r2, r3, r4, r5]) - hH (keyL [47, 20, r2, r3, r4, r5]) +
      hV (keyT [47, 20, r2, r3, r4, r5]) - hV (keyB [47, 20, r2, r3, r4, r5]) + FzF zq [47, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_20 :
    ∀ r2, r2 < 64 → allowed (code3 47 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 20, r2, r3, r4, r5]) - hH (keyL [47, 20, r2, r3, r4, r5]) +
      hV (keyT [47, 20, r2, r3, r4, r5]) - hV (keyB [47, 20, r2, r3, r4, r5]) + FzF zq [47, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_20 = true := by decide +kernel
  simp only [chkB47_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 21, r2, r3, r4, r5]) - hH (keyL [47, 21, r2, r3, r4, r5]) +
      hV (keyT [47, 21, r2, r3, r4, r5]) - hV (keyB [47, 21, r2, r3, r4, r5]) + FzF zq [47, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_21 :
    ∀ r2, r2 < 64 → allowed (code3 47 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 21, r2, r3, r4, r5]) - hH (keyL [47, 21, r2, r3, r4, r5]) +
      hV (keyT [47, 21, r2, r3, r4, r5]) - hV (keyB [47, 21, r2, r3, r4, r5]) + FzF zq [47, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_21 = true := by decide +kernel
  simp only [chkB47_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 22, r2, r3, r4, r5]) - hH (keyL [47, 22, r2, r3, r4, r5]) +
      hV (keyT [47, 22, r2, r3, r4, r5]) - hV (keyB [47, 22, r2, r3, r4, r5]) + FzF zq [47, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_22 :
    ∀ r2, r2 < 64 → allowed (code3 47 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 22, r2, r3, r4, r5]) - hH (keyL [47, 22, r2, r3, r4, r5]) +
      hV (keyT [47, 22, r2, r3, r4, r5]) - hV (keyB [47, 22, r2, r3, r4, r5]) + FzF zq [47, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_22 = true := by decide +kernel
  simp only [chkB47_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 23, r2, r3, r4, r5]) - hH (keyL [47, 23, r2, r3, r4, r5]) +
      hV (keyT [47, 23, r2, r3, r4, r5]) - hV (keyB [47, 23, r2, r3, r4, r5]) + FzF zq [47, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_23 :
    ∀ r2, r2 < 64 → allowed (code3 47 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 23, r2, r3, r4, r5]) - hH (keyL [47, 23, r2, r3, r4, r5]) +
      hV (keyT [47, 23, r2, r3, r4, r5]) - hV (keyB [47, 23, r2, r3, r4, r5]) + FzF zq [47, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_23 = true := by decide +kernel
  simp only [chkB47_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 24, r2, r3, r4, r5]) - hH (keyL [47, 24, r2, r3, r4, r5]) +
      hV (keyT [47, 24, r2, r3, r4, r5]) - hV (keyB [47, 24, r2, r3, r4, r5]) + FzF zq [47, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_24 :
    ∀ r2, r2 < 64 → allowed (code3 47 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 24, r2, r3, r4, r5]) - hH (keyL [47, 24, r2, r3, r4, r5]) +
      hV (keyT [47, 24, r2, r3, r4, r5]) - hV (keyB [47, 24, r2, r3, r4, r5]) + FzF zq [47, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_24 = true := by decide +kernel
  simp only [chkB47_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 25, r2, r3, r4, r5]) - hH (keyL [47, 25, r2, r3, r4, r5]) +
      hV (keyT [47, 25, r2, r3, r4, r5]) - hV (keyB [47, 25, r2, r3, r4, r5]) + FzF zq [47, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_25 :
    ∀ r2, r2 < 64 → allowed (code3 47 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 25, r2, r3, r4, r5]) - hH (keyL [47, 25, r2, r3, r4, r5]) +
      hV (keyT [47, 25, r2, r3, r4, r5]) - hV (keyB [47, 25, r2, r3, r4, r5]) + FzF zq [47, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_25 = true := by decide +kernel
  simp only [chkB47_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 26, r2, r3, r4, r5]) - hH (keyL [47, 26, r2, r3, r4, r5]) +
      hV (keyT [47, 26, r2, r3, r4, r5]) - hV (keyB [47, 26, r2, r3, r4, r5]) + FzF zq [47, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_26 :
    ∀ r2, r2 < 64 → allowed (code3 47 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 26, r2, r3, r4, r5]) - hH (keyL [47, 26, r2, r3, r4, r5]) +
      hV (keyT [47, 26, r2, r3, r4, r5]) - hV (keyB [47, 26, r2, r3, r4, r5]) + FzF zq [47, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_26 = true := by decide +kernel
  simp only [chkB47_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 27, r2, r3, r4, r5]) - hH (keyL [47, 27, r2, r3, r4, r5]) +
      hV (keyT [47, 27, r2, r3, r4, r5]) - hV (keyB [47, 27, r2, r3, r4, r5]) + FzF zq [47, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_27 :
    ∀ r2, r2 < 64 → allowed (code3 47 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 27, r2, r3, r4, r5]) - hH (keyL [47, 27, r2, r3, r4, r5]) +
      hV (keyT [47, 27, r2, r3, r4, r5]) - hV (keyB [47, 27, r2, r3, r4, r5]) + FzF zq [47, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_27 = true := by decide +kernel
  simp only [chkB47_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 28, r2, r3, r4, r5]) - hH (keyL [47, 28, r2, r3, r4, r5]) +
      hV (keyT [47, 28, r2, r3, r4, r5]) - hV (keyB [47, 28, r2, r3, r4, r5]) + FzF zq [47, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_28 :
    ∀ r2, r2 < 64 → allowed (code3 47 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 28, r2, r3, r4, r5]) - hH (keyL [47, 28, r2, r3, r4, r5]) +
      hV (keyT [47, 28, r2, r3, r4, r5]) - hV (keyB [47, 28, r2, r3, r4, r5]) + FzF zq [47, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_28 = true := by decide +kernel
  simp only [chkB47_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 29, r2, r3, r4, r5]) - hH (keyL [47, 29, r2, r3, r4, r5]) +
      hV (keyT [47, 29, r2, r3, r4, r5]) - hV (keyB [47, 29, r2, r3, r4, r5]) + FzF zq [47, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_29 :
    ∀ r2, r2 < 64 → allowed (code3 47 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 29, r2, r3, r4, r5]) - hH (keyL [47, 29, r2, r3, r4, r5]) +
      hV (keyT [47, 29, r2, r3, r4, r5]) - hV (keyB [47, 29, r2, r3, r4, r5]) + FzF zq [47, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_29 = true := by decide +kernel
  simp only [chkB47_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 30, r2, r3, r4, r5]) - hH (keyL [47, 30, r2, r3, r4, r5]) +
      hV (keyT [47, 30, r2, r3, r4, r5]) - hV (keyB [47, 30, r2, r3, r4, r5]) + FzF zq [47, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_30 :
    ∀ r2, r2 < 64 → allowed (code3 47 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 30, r2, r3, r4, r5]) - hH (keyL [47, 30, r2, r3, r4, r5]) +
      hV (keyT [47, 30, r2, r3, r4, r5]) - hV (keyB [47, 30, r2, r3, r4, r5]) + FzF zq [47, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_30 = true := by decide +kernel
  simp only [chkB47_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 31, r2, r3, r4, r5]) - hH (keyL [47, 31, r2, r3, r4, r5]) +
      hV (keyT [47, 31, r2, r3, r4, r5]) - hV (keyB [47, 31, r2, r3, r4, r5]) + FzF zq [47, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_31 :
    ∀ r2, r2 < 64 → allowed (code3 47 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 31, r2, r3, r4, r5]) - hH (keyL [47, 31, r2, r3, r4, r5]) +
      hV (keyT [47, 31, r2, r3, r4, r5]) - hV (keyB [47, 31, r2, r3, r4, r5]) + FzF zq [47, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_31 = true := by decide +kernel
  simp only [chkB47_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 32, r2, r3, r4, r5]) - hH (keyL [47, 32, r2, r3, r4, r5]) +
      hV (keyT [47, 32, r2, r3, r4, r5]) - hV (keyB [47, 32, r2, r3, r4, r5]) + FzF zq [47, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_32 :
    ∀ r2, r2 < 64 → allowed (code3 47 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 32, r2, r3, r4, r5]) - hH (keyL [47, 32, r2, r3, r4, r5]) +
      hV (keyT [47, 32, r2, r3, r4, r5]) - hV (keyB [47, 32, r2, r3, r4, r5]) + FzF zq [47, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_32 = true := by decide +kernel
  simp only [chkB47_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 33, r2, r3, r4, r5]) - hH (keyL [47, 33, r2, r3, r4, r5]) +
      hV (keyT [47, 33, r2, r3, r4, r5]) - hV (keyB [47, 33, r2, r3, r4, r5]) + FzF zq [47, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_33 :
    ∀ r2, r2 < 64 → allowed (code3 47 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 33, r2, r3, r4, r5]) - hH (keyL [47, 33, r2, r3, r4, r5]) +
      hV (keyT [47, 33, r2, r3, r4, r5]) - hV (keyB [47, 33, r2, r3, r4, r5]) + FzF zq [47, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_33 = true := by decide +kernel
  simp only [chkB47_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 34, r2, r3, r4, r5]) - hH (keyL [47, 34, r2, r3, r4, r5]) +
      hV (keyT [47, 34, r2, r3, r4, r5]) - hV (keyB [47, 34, r2, r3, r4, r5]) + FzF zq [47, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_34 :
    ∀ r2, r2 < 64 → allowed (code3 47 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 34, r2, r3, r4, r5]) - hH (keyL [47, 34, r2, r3, r4, r5]) +
      hV (keyT [47, 34, r2, r3, r4, r5]) - hV (keyB [47, 34, r2, r3, r4, r5]) + FzF zq [47, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_34 = true := by decide +kernel
  simp only [chkB47_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 35, r2, r3, r4, r5]) - hH (keyL [47, 35, r2, r3, r4, r5]) +
      hV (keyT [47, 35, r2, r3, r4, r5]) - hV (keyB [47, 35, r2, r3, r4, r5]) + FzF zq [47, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_35 :
    ∀ r2, r2 < 64 → allowed (code3 47 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 35, r2, r3, r4, r5]) - hH (keyL [47, 35, r2, r3, r4, r5]) +
      hV (keyT [47, 35, r2, r3, r4, r5]) - hV (keyB [47, 35, r2, r3, r4, r5]) + FzF zq [47, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_35 = true := by decide +kernel
  simp only [chkB47_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 36, r2, r3, r4, r5]) - hH (keyL [47, 36, r2, r3, r4, r5]) +
      hV (keyT [47, 36, r2, r3, r4, r5]) - hV (keyB [47, 36, r2, r3, r4, r5]) + FzF zq [47, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_36 :
    ∀ r2, r2 < 64 → allowed (code3 47 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 36, r2, r3, r4, r5]) - hH (keyL [47, 36, r2, r3, r4, r5]) +
      hV (keyT [47, 36, r2, r3, r4, r5]) - hV (keyB [47, 36, r2, r3, r4, r5]) + FzF zq [47, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_36 = true := by decide +kernel
  simp only [chkB47_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 37, r2, r3, r4, r5]) - hH (keyL [47, 37, r2, r3, r4, r5]) +
      hV (keyT [47, 37, r2, r3, r4, r5]) - hV (keyB [47, 37, r2, r3, r4, r5]) + FzF zq [47, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_37 :
    ∀ r2, r2 < 64 → allowed (code3 47 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 37, r2, r3, r4, r5]) - hH (keyL [47, 37, r2, r3, r4, r5]) +
      hV (keyT [47, 37, r2, r3, r4, r5]) - hV (keyB [47, 37, r2, r3, r4, r5]) + FzF zq [47, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_37 = true := by decide +kernel
  simp only [chkB47_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 38, r2, r3, r4, r5]) - hH (keyL [47, 38, r2, r3, r4, r5]) +
      hV (keyT [47, 38, r2, r3, r4, r5]) - hV (keyB [47, 38, r2, r3, r4, r5]) + FzF zq [47, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_38 :
    ∀ r2, r2 < 64 → allowed (code3 47 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 38, r2, r3, r4, r5]) - hH (keyL [47, 38, r2, r3, r4, r5]) +
      hV (keyT [47, 38, r2, r3, r4, r5]) - hV (keyB [47, 38, r2, r3, r4, r5]) + FzF zq [47, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_38 = true := by decide +kernel
  simp only [chkB47_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 39, r2, r3, r4, r5]) - hH (keyL [47, 39, r2, r3, r4, r5]) +
      hV (keyT [47, 39, r2, r3, r4, r5]) - hV (keyB [47, 39, r2, r3, r4, r5]) + FzF zq [47, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_39 :
    ∀ r2, r2 < 64 → allowed (code3 47 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 39, r2, r3, r4, r5]) - hH (keyL [47, 39, r2, r3, r4, r5]) +
      hV (keyT [47, 39, r2, r3, r4, r5]) - hV (keyB [47, 39, r2, r3, r4, r5]) + FzF zq [47, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_39 = true := by decide +kernel
  simp only [chkB47_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 40, r2, r3, r4, r5]) - hH (keyL [47, 40, r2, r3, r4, r5]) +
      hV (keyT [47, 40, r2, r3, r4, r5]) - hV (keyB [47, 40, r2, r3, r4, r5]) + FzF zq [47, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_40 :
    ∀ r2, r2 < 64 → allowed (code3 47 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 40, r2, r3, r4, r5]) - hH (keyL [47, 40, r2, r3, r4, r5]) +
      hV (keyT [47, 40, r2, r3, r4, r5]) - hV (keyB [47, 40, r2, r3, r4, r5]) + FzF zq [47, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_40 = true := by decide +kernel
  simp only [chkB47_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 41, r2, r3, r4, r5]) - hH (keyL [47, 41, r2, r3, r4, r5]) +
      hV (keyT [47, 41, r2, r3, r4, r5]) - hV (keyB [47, 41, r2, r3, r4, r5]) + FzF zq [47, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_41 :
    ∀ r2, r2 < 64 → allowed (code3 47 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 41, r2, r3, r4, r5]) - hH (keyL [47, 41, r2, r3, r4, r5]) +
      hV (keyT [47, 41, r2, r3, r4, r5]) - hV (keyB [47, 41, r2, r3, r4, r5]) + FzF zq [47, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_41 = true := by decide +kernel
  simp only [chkB47_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 42, r2, r3, r4, r5]) - hH (keyL [47, 42, r2, r3, r4, r5]) +
      hV (keyT [47, 42, r2, r3, r4, r5]) - hV (keyB [47, 42, r2, r3, r4, r5]) + FzF zq [47, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_42 :
    ∀ r2, r2 < 64 → allowed (code3 47 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 42, r2, r3, r4, r5]) - hH (keyL [47, 42, r2, r3, r4, r5]) +
      hV (keyT [47, 42, r2, r3, r4, r5]) - hV (keyB [47, 42, r2, r3, r4, r5]) + FzF zq [47, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_42 = true := by decide +kernel
  simp only [chkB47_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 43, r2, r3, r4, r5]) - hH (keyL [47, 43, r2, r3, r4, r5]) +
      hV (keyT [47, 43, r2, r3, r4, r5]) - hV (keyB [47, 43, r2, r3, r4, r5]) + FzF zq [47, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_43 :
    ∀ r2, r2 < 64 → allowed (code3 47 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 43, r2, r3, r4, r5]) - hH (keyL [47, 43, r2, r3, r4, r5]) +
      hV (keyT [47, 43, r2, r3, r4, r5]) - hV (keyB [47, 43, r2, r3, r4, r5]) + FzF zq [47, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_43 = true := by decide +kernel
  simp only [chkB47_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 44, r2, r3, r4, r5]) - hH (keyL [47, 44, r2, r3, r4, r5]) +
      hV (keyT [47, 44, r2, r3, r4, r5]) - hV (keyB [47, 44, r2, r3, r4, r5]) + FzF zq [47, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_44 :
    ∀ r2, r2 < 64 → allowed (code3 47 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 44, r2, r3, r4, r5]) - hH (keyL [47, 44, r2, r3, r4, r5]) +
      hV (keyT [47, 44, r2, r3, r4, r5]) - hV (keyB [47, 44, r2, r3, r4, r5]) + FzF zq [47, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_44 = true := by decide +kernel
  simp only [chkB47_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 45, r2, r3, r4, r5]) - hH (keyL [47, 45, r2, r3, r4, r5]) +
      hV (keyT [47, 45, r2, r3, r4, r5]) - hV (keyB [47, 45, r2, r3, r4, r5]) + FzF zq [47, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_45 :
    ∀ r2, r2 < 64 → allowed (code3 47 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 45, r2, r3, r4, r5]) - hH (keyL [47, 45, r2, r3, r4, r5]) +
      hV (keyT [47, 45, r2, r3, r4, r5]) - hV (keyB [47, 45, r2, r3, r4, r5]) + FzF zq [47, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_45 = true := by decide +kernel
  simp only [chkB47_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 46, r2, r3, r4, r5]) - hH (keyL [47, 46, r2, r3, r4, r5]) +
      hV (keyT [47, 46, r2, r3, r4, r5]) - hV (keyB [47, 46, r2, r3, r4, r5]) + FzF zq [47, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_46 :
    ∀ r2, r2 < 64 → allowed (code3 47 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 46, r2, r3, r4, r5]) - hH (keyL [47, 46, r2, r3, r4, r5]) +
      hV (keyT [47, 46, r2, r3, r4, r5]) - hV (keyB [47, 46, r2, r3, r4, r5]) + FzF zq [47, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_46 = true := by decide +kernel
  simp only [chkB47_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 47, r2, r3, r4, r5]) - hH (keyL [47, 47, r2, r3, r4, r5]) +
      hV (keyT [47, 47, r2, r3, r4, r5]) - hV (keyB [47, 47, r2, r3, r4, r5]) + FzF zq [47, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_47 :
    ∀ r2, r2 < 64 → allowed (code3 47 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 47, r2, r3, r4, r5]) - hH (keyL [47, 47, r2, r3, r4, r5]) +
      hV (keyT [47, 47, r2, r3, r4, r5]) - hV (keyB [47, 47, r2, r3, r4, r5]) + FzF zq [47, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_47 = true := by decide +kernel
  simp only [chkB47_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 48, r2, r3, r4, r5]) - hH (keyL [47, 48, r2, r3, r4, r5]) +
      hV (keyT [47, 48, r2, r3, r4, r5]) - hV (keyB [47, 48, r2, r3, r4, r5]) + FzF zq [47, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_48 :
    ∀ r2, r2 < 64 → allowed (code3 47 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 48, r2, r3, r4, r5]) - hH (keyL [47, 48, r2, r3, r4, r5]) +
      hV (keyT [47, 48, r2, r3, r4, r5]) - hV (keyB [47, 48, r2, r3, r4, r5]) + FzF zq [47, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_48 = true := by decide +kernel
  simp only [chkB47_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 49, r2, r3, r4, r5]) - hH (keyL [47, 49, r2, r3, r4, r5]) +
      hV (keyT [47, 49, r2, r3, r4, r5]) - hV (keyB [47, 49, r2, r3, r4, r5]) + FzF zq [47, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_49 :
    ∀ r2, r2 < 64 → allowed (code3 47 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 49, r2, r3, r4, r5]) - hH (keyL [47, 49, r2, r3, r4, r5]) +
      hV (keyT [47, 49, r2, r3, r4, r5]) - hV (keyB [47, 49, r2, r3, r4, r5]) + FzF zq [47, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_49 = true := by decide +kernel
  simp only [chkB47_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 50, r2, r3, r4, r5]) - hH (keyL [47, 50, r2, r3, r4, r5]) +
      hV (keyT [47, 50, r2, r3, r4, r5]) - hV (keyB [47, 50, r2, r3, r4, r5]) + FzF zq [47, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_50 :
    ∀ r2, r2 < 64 → allowed (code3 47 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 50, r2, r3, r4, r5]) - hH (keyL [47, 50, r2, r3, r4, r5]) +
      hV (keyT [47, 50, r2, r3, r4, r5]) - hV (keyB [47, 50, r2, r3, r4, r5]) + FzF zq [47, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_50 = true := by decide +kernel
  simp only [chkB47_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 51, r2, r3, r4, r5]) - hH (keyL [47, 51, r2, r3, r4, r5]) +
      hV (keyT [47, 51, r2, r3, r4, r5]) - hV (keyB [47, 51, r2, r3, r4, r5]) + FzF zq [47, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_51 :
    ∀ r2, r2 < 64 → allowed (code3 47 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 51, r2, r3, r4, r5]) - hH (keyL [47, 51, r2, r3, r4, r5]) +
      hV (keyT [47, 51, r2, r3, r4, r5]) - hV (keyB [47, 51, r2, r3, r4, r5]) + FzF zq [47, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_51 = true := by decide +kernel
  simp only [chkB47_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 52, r2, r3, r4, r5]) - hH (keyL [47, 52, r2, r3, r4, r5]) +
      hV (keyT [47, 52, r2, r3, r4, r5]) - hV (keyB [47, 52, r2, r3, r4, r5]) + FzF zq [47, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_52 :
    ∀ r2, r2 < 64 → allowed (code3 47 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 52, r2, r3, r4, r5]) - hH (keyL [47, 52, r2, r3, r4, r5]) +
      hV (keyT [47, 52, r2, r3, r4, r5]) - hV (keyB [47, 52, r2, r3, r4, r5]) + FzF zq [47, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_52 = true := by decide +kernel
  simp only [chkB47_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 53, r2, r3, r4, r5]) - hH (keyL [47, 53, r2, r3, r4, r5]) +
      hV (keyT [47, 53, r2, r3, r4, r5]) - hV (keyB [47, 53, r2, r3, r4, r5]) + FzF zq [47, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_53 :
    ∀ r2, r2 < 64 → allowed (code3 47 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 53, r2, r3, r4, r5]) - hH (keyL [47, 53, r2, r3, r4, r5]) +
      hV (keyT [47, 53, r2, r3, r4, r5]) - hV (keyB [47, 53, r2, r3, r4, r5]) + FzF zq [47, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_53 = true := by decide +kernel
  simp only [chkB47_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 54, r2, r3, r4, r5]) - hH (keyL [47, 54, r2, r3, r4, r5]) +
      hV (keyT [47, 54, r2, r3, r4, r5]) - hV (keyB [47, 54, r2, r3, r4, r5]) + FzF zq [47, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_54 :
    ∀ r2, r2 < 64 → allowed (code3 47 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 54, r2, r3, r4, r5]) - hH (keyL [47, 54, r2, r3, r4, r5]) +
      hV (keyT [47, 54, r2, r3, r4, r5]) - hV (keyB [47, 54, r2, r3, r4, r5]) + FzF zq [47, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_54 = true := by decide +kernel
  simp only [chkB47_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 55, r2, r3, r4, r5]) - hH (keyL [47, 55, r2, r3, r4, r5]) +
      hV (keyT [47, 55, r2, r3, r4, r5]) - hV (keyB [47, 55, r2, r3, r4, r5]) + FzF zq [47, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_55 :
    ∀ r2, r2 < 64 → allowed (code3 47 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 55, r2, r3, r4, r5]) - hH (keyL [47, 55, r2, r3, r4, r5]) +
      hV (keyT [47, 55, r2, r3, r4, r5]) - hV (keyB [47, 55, r2, r3, r4, r5]) + FzF zq [47, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_55 = true := by decide +kernel
  simp only [chkB47_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 56, r2, r3, r4, r5]) - hH (keyL [47, 56, r2, r3, r4, r5]) +
      hV (keyT [47, 56, r2, r3, r4, r5]) - hV (keyB [47, 56, r2, r3, r4, r5]) + FzF zq [47, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_56 :
    ∀ r2, r2 < 64 → allowed (code3 47 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 56, r2, r3, r4, r5]) - hH (keyL [47, 56, r2, r3, r4, r5]) +
      hV (keyT [47, 56, r2, r3, r4, r5]) - hV (keyB [47, 56, r2, r3, r4, r5]) + FzF zq [47, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_56 = true := by decide +kernel
  simp only [chkB47_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 57, r2, r3, r4, r5]) - hH (keyL [47, 57, r2, r3, r4, r5]) +
      hV (keyT [47, 57, r2, r3, r4, r5]) - hV (keyB [47, 57, r2, r3, r4, r5]) + FzF zq [47, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_57 :
    ∀ r2, r2 < 64 → allowed (code3 47 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 57, r2, r3, r4, r5]) - hH (keyL [47, 57, r2, r3, r4, r5]) +
      hV (keyT [47, 57, r2, r3, r4, r5]) - hV (keyB [47, 57, r2, r3, r4, r5]) + FzF zq [47, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_57 = true := by decide +kernel
  simp only [chkB47_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 58, r2, r3, r4, r5]) - hH (keyL [47, 58, r2, r3, r4, r5]) +
      hV (keyT [47, 58, r2, r3, r4, r5]) - hV (keyB [47, 58, r2, r3, r4, r5]) + FzF zq [47, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_58 :
    ∀ r2, r2 < 64 → allowed (code3 47 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 58, r2, r3, r4, r5]) - hH (keyL [47, 58, r2, r3, r4, r5]) +
      hV (keyT [47, 58, r2, r3, r4, r5]) - hV (keyB [47, 58, r2, r3, r4, r5]) + FzF zq [47, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_58 = true := by decide +kernel
  simp only [chkB47_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 59, r2, r3, r4, r5]) - hH (keyL [47, 59, r2, r3, r4, r5]) +
      hV (keyT [47, 59, r2, r3, r4, r5]) - hV (keyB [47, 59, r2, r3, r4, r5]) + FzF zq [47, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_59 :
    ∀ r2, r2 < 64 → allowed (code3 47 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 59, r2, r3, r4, r5]) - hH (keyL [47, 59, r2, r3, r4, r5]) +
      hV (keyT [47, 59, r2, r3, r4, r5]) - hV (keyB [47, 59, r2, r3, r4, r5]) + FzF zq [47, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_59 = true := by decide +kernel
  simp only [chkB47_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 60, r2, r3, r4, r5]) - hH (keyL [47, 60, r2, r3, r4, r5]) +
      hV (keyT [47, 60, r2, r3, r4, r5]) - hV (keyB [47, 60, r2, r3, r4, r5]) + FzF zq [47, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_60 :
    ∀ r2, r2 < 64 → allowed (code3 47 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 60, r2, r3, r4, r5]) - hH (keyL [47, 60, r2, r3, r4, r5]) +
      hV (keyT [47, 60, r2, r3, r4, r5]) - hV (keyB [47, 60, r2, r3, r4, r5]) + FzF zq [47, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_60 = true := by decide +kernel
  simp only [chkB47_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 61, r2, r3, r4, r5]) - hH (keyL [47, 61, r2, r3, r4, r5]) +
      hV (keyT [47, 61, r2, r3, r4, r5]) - hV (keyB [47, 61, r2, r3, r4, r5]) + FzF zq [47, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_61 :
    ∀ r2, r2 < 64 → allowed (code3 47 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 61, r2, r3, r4, r5]) - hH (keyL [47, 61, r2, r3, r4, r5]) +
      hV (keyT [47, 61, r2, r3, r4, r5]) - hV (keyB [47, 61, r2, r3, r4, r5]) + FzF zq [47, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_61 = true := by decide +kernel
  simp only [chkB47_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 62, r2, r3, r4, r5]) - hH (keyL [47, 62, r2, r3, r4, r5]) +
      hV (keyT [47, 62, r2, r3, r4, r5]) - hV (keyB [47, 62, r2, r3, r4, r5]) + FzF zq [47, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_62 :
    ∀ r2, r2 < 64 → allowed (code3 47 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 62, r2, r3, r4, r5]) - hH (keyL [47, 62, r2, r3, r4, r5]) +
      hV (keyT [47, 62, r2, r3, r4, r5]) - hV (keyB [47, 62, r2, r3, r4, r5]) + FzF zq [47, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_62 = true := by decide +kernel
  simp only [chkB47_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB47_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 47 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [47, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 63, r2, r3, r4, r5]) - hH (keyL [47, 63, r2, r3, r4, r5]) +
      hV (keyT [47, 63, r2, r3, r4, r5]) - hV (keyB [47, 63, r2, r3, r4, r5]) + FzF zq [47, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk47_63 :
    ∀ r2, r2 < 64 → allowed (code3 47 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, 63, r2, r3, r4, r5]) - hH (keyL [47, 63, r2, r3, r4, r5]) +
      hV (keyT [47, 63, r2, r3, r4, r5]) - hV (keyB [47, 63, r2, r3, r4, r5]) + FzF zq [47, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB47_63 = true := by decide +kernel
  simp only [chkB47_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 47 satisfies the certificate inequality. -/
theorem chk47 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 47 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [47, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [47, r1, r2, r3, r4, r5]) - hH (keyL [47, r1, r2, r3, r4, r5]) +
      hV (keyT [47, r1, r2, r3, r4, r5]) - hV (keyB [47, r1, r2, r3, r4, r5]) + FzF zq [47, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk47_0
  · exact chk47_1
  · exact chk47_2
  · exact chk47_3
  · exact chk47_4
  · exact chk47_5
  · exact chk47_6
  · exact chk47_7
  · exact chk47_8
  · exact chk47_9
  · exact chk47_10
  · exact chk47_11
  · exact chk47_12
  · exact chk47_13
  · exact chk47_14
  · exact chk47_15
  · exact chk47_16
  · exact chk47_17
  · exact chk47_18
  · exact chk47_19
  · exact chk47_20
  · exact chk47_21
  · exact chk47_22
  · exact chk47_23
  · exact chk47_24
  · exact chk47_25
  · exact chk47_26
  · exact chk47_27
  · exact chk47_28
  · exact chk47_29
  · exact chk47_30
  · exact chk47_31
  · exact chk47_32
  · exact chk47_33
  · exact chk47_34
  · exact chk47_35
  · exact chk47_36
  · exact chk47_37
  · exact chk47_38
  · exact chk47_39
  · exact chk47_40
  · exact chk47_41
  · exact chk47_42
  · exact chk47_43
  · exact chk47_44
  · exact chk47_45
  · exact chk47_46
  · exact chk47_47
  · exact chk47_48
  · exact chk47_49
  · exact chk47_50
  · exact chk47_51
  · exact chk47_52
  · exact chk47_53
  · exact chk47_54
  · exact chk47_55
  · exact chk47_56
  · exact chk47_57
  · exact chk47_58
  · exact chk47_59
  · exact chk47_60
  · exact chk47_61
  · exact chk47_62
  · exact chk47_63

end ThinCoupled.Proto6
