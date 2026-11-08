import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB39_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 0, r2, r3, r4, r5]) - hH (keyL [39, 0, r2, r3, r4, r5]) +
      hV (keyT [39, 0, r2, r3, r4, r5]) - hV (keyB [39, 0, r2, r3, r4, r5]) + FzF zq [39, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_0 :
    ∀ r2, r2 < 64 → allowed (code3 39 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 0, r2, r3, r4, r5]) - hH (keyL [39, 0, r2, r3, r4, r5]) +
      hV (keyT [39, 0, r2, r3, r4, r5]) - hV (keyB [39, 0, r2, r3, r4, r5]) + FzF zq [39, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_0 = true := by decide +kernel
  simp only [chkB39_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 1, r2, r3, r4, r5]) - hH (keyL [39, 1, r2, r3, r4, r5]) +
      hV (keyT [39, 1, r2, r3, r4, r5]) - hV (keyB [39, 1, r2, r3, r4, r5]) + FzF zq [39, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_1 :
    ∀ r2, r2 < 64 → allowed (code3 39 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 1, r2, r3, r4, r5]) - hH (keyL [39, 1, r2, r3, r4, r5]) +
      hV (keyT [39, 1, r2, r3, r4, r5]) - hV (keyB [39, 1, r2, r3, r4, r5]) + FzF zq [39, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_1 = true := by decide +kernel
  simp only [chkB39_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 2, r2, r3, r4, r5]) - hH (keyL [39, 2, r2, r3, r4, r5]) +
      hV (keyT [39, 2, r2, r3, r4, r5]) - hV (keyB [39, 2, r2, r3, r4, r5]) + FzF zq [39, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_2 :
    ∀ r2, r2 < 64 → allowed (code3 39 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 2, r2, r3, r4, r5]) - hH (keyL [39, 2, r2, r3, r4, r5]) +
      hV (keyT [39, 2, r2, r3, r4, r5]) - hV (keyB [39, 2, r2, r3, r4, r5]) + FzF zq [39, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_2 = true := by decide +kernel
  simp only [chkB39_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 3, r2, r3, r4, r5]) - hH (keyL [39, 3, r2, r3, r4, r5]) +
      hV (keyT [39, 3, r2, r3, r4, r5]) - hV (keyB [39, 3, r2, r3, r4, r5]) + FzF zq [39, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_3 :
    ∀ r2, r2 < 64 → allowed (code3 39 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 3, r2, r3, r4, r5]) - hH (keyL [39, 3, r2, r3, r4, r5]) +
      hV (keyT [39, 3, r2, r3, r4, r5]) - hV (keyB [39, 3, r2, r3, r4, r5]) + FzF zq [39, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_3 = true := by decide +kernel
  simp only [chkB39_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 4, r2, r3, r4, r5]) - hH (keyL [39, 4, r2, r3, r4, r5]) +
      hV (keyT [39, 4, r2, r3, r4, r5]) - hV (keyB [39, 4, r2, r3, r4, r5]) + FzF zq [39, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_4 :
    ∀ r2, r2 < 64 → allowed (code3 39 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 4, r2, r3, r4, r5]) - hH (keyL [39, 4, r2, r3, r4, r5]) +
      hV (keyT [39, 4, r2, r3, r4, r5]) - hV (keyB [39, 4, r2, r3, r4, r5]) + FzF zq [39, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_4 = true := by decide +kernel
  simp only [chkB39_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 5, r2, r3, r4, r5]) - hH (keyL [39, 5, r2, r3, r4, r5]) +
      hV (keyT [39, 5, r2, r3, r4, r5]) - hV (keyB [39, 5, r2, r3, r4, r5]) + FzF zq [39, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_5 :
    ∀ r2, r2 < 64 → allowed (code3 39 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 5, r2, r3, r4, r5]) - hH (keyL [39, 5, r2, r3, r4, r5]) +
      hV (keyT [39, 5, r2, r3, r4, r5]) - hV (keyB [39, 5, r2, r3, r4, r5]) + FzF zq [39, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_5 = true := by decide +kernel
  simp only [chkB39_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 6, r2, r3, r4, r5]) - hH (keyL [39, 6, r2, r3, r4, r5]) +
      hV (keyT [39, 6, r2, r3, r4, r5]) - hV (keyB [39, 6, r2, r3, r4, r5]) + FzF zq [39, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_6 :
    ∀ r2, r2 < 64 → allowed (code3 39 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 6, r2, r3, r4, r5]) - hH (keyL [39, 6, r2, r3, r4, r5]) +
      hV (keyT [39, 6, r2, r3, r4, r5]) - hV (keyB [39, 6, r2, r3, r4, r5]) + FzF zq [39, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_6 = true := by decide +kernel
  simp only [chkB39_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 7, r2, r3, r4, r5]) - hH (keyL [39, 7, r2, r3, r4, r5]) +
      hV (keyT [39, 7, r2, r3, r4, r5]) - hV (keyB [39, 7, r2, r3, r4, r5]) + FzF zq [39, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_7 :
    ∀ r2, r2 < 64 → allowed (code3 39 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 7, r2, r3, r4, r5]) - hH (keyL [39, 7, r2, r3, r4, r5]) +
      hV (keyT [39, 7, r2, r3, r4, r5]) - hV (keyB [39, 7, r2, r3, r4, r5]) + FzF zq [39, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_7 = true := by decide +kernel
  simp only [chkB39_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 8, r2, r3, r4, r5]) - hH (keyL [39, 8, r2, r3, r4, r5]) +
      hV (keyT [39, 8, r2, r3, r4, r5]) - hV (keyB [39, 8, r2, r3, r4, r5]) + FzF zq [39, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_8 :
    ∀ r2, r2 < 64 → allowed (code3 39 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 8, r2, r3, r4, r5]) - hH (keyL [39, 8, r2, r3, r4, r5]) +
      hV (keyT [39, 8, r2, r3, r4, r5]) - hV (keyB [39, 8, r2, r3, r4, r5]) + FzF zq [39, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_8 = true := by decide +kernel
  simp only [chkB39_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 9, r2, r3, r4, r5]) - hH (keyL [39, 9, r2, r3, r4, r5]) +
      hV (keyT [39, 9, r2, r3, r4, r5]) - hV (keyB [39, 9, r2, r3, r4, r5]) + FzF zq [39, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_9 :
    ∀ r2, r2 < 64 → allowed (code3 39 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 9, r2, r3, r4, r5]) - hH (keyL [39, 9, r2, r3, r4, r5]) +
      hV (keyT [39, 9, r2, r3, r4, r5]) - hV (keyB [39, 9, r2, r3, r4, r5]) + FzF zq [39, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_9 = true := by decide +kernel
  simp only [chkB39_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 10, r2, r3, r4, r5]) - hH (keyL [39, 10, r2, r3, r4, r5]) +
      hV (keyT [39, 10, r2, r3, r4, r5]) - hV (keyB [39, 10, r2, r3, r4, r5]) + FzF zq [39, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_10 :
    ∀ r2, r2 < 64 → allowed (code3 39 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 10, r2, r3, r4, r5]) - hH (keyL [39, 10, r2, r3, r4, r5]) +
      hV (keyT [39, 10, r2, r3, r4, r5]) - hV (keyB [39, 10, r2, r3, r4, r5]) + FzF zq [39, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_10 = true := by decide +kernel
  simp only [chkB39_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 11, r2, r3, r4, r5]) - hH (keyL [39, 11, r2, r3, r4, r5]) +
      hV (keyT [39, 11, r2, r3, r4, r5]) - hV (keyB [39, 11, r2, r3, r4, r5]) + FzF zq [39, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_11 :
    ∀ r2, r2 < 64 → allowed (code3 39 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 11, r2, r3, r4, r5]) - hH (keyL [39, 11, r2, r3, r4, r5]) +
      hV (keyT [39, 11, r2, r3, r4, r5]) - hV (keyB [39, 11, r2, r3, r4, r5]) + FzF zq [39, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_11 = true := by decide +kernel
  simp only [chkB39_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 12, r2, r3, r4, r5]) - hH (keyL [39, 12, r2, r3, r4, r5]) +
      hV (keyT [39, 12, r2, r3, r4, r5]) - hV (keyB [39, 12, r2, r3, r4, r5]) + FzF zq [39, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_12 :
    ∀ r2, r2 < 64 → allowed (code3 39 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 12, r2, r3, r4, r5]) - hH (keyL [39, 12, r2, r3, r4, r5]) +
      hV (keyT [39, 12, r2, r3, r4, r5]) - hV (keyB [39, 12, r2, r3, r4, r5]) + FzF zq [39, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_12 = true := by decide +kernel
  simp only [chkB39_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 13, r2, r3, r4, r5]) - hH (keyL [39, 13, r2, r3, r4, r5]) +
      hV (keyT [39, 13, r2, r3, r4, r5]) - hV (keyB [39, 13, r2, r3, r4, r5]) + FzF zq [39, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_13 :
    ∀ r2, r2 < 64 → allowed (code3 39 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 13, r2, r3, r4, r5]) - hH (keyL [39, 13, r2, r3, r4, r5]) +
      hV (keyT [39, 13, r2, r3, r4, r5]) - hV (keyB [39, 13, r2, r3, r4, r5]) + FzF zq [39, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_13 = true := by decide +kernel
  simp only [chkB39_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 14, r2, r3, r4, r5]) - hH (keyL [39, 14, r2, r3, r4, r5]) +
      hV (keyT [39, 14, r2, r3, r4, r5]) - hV (keyB [39, 14, r2, r3, r4, r5]) + FzF zq [39, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_14 :
    ∀ r2, r2 < 64 → allowed (code3 39 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 14, r2, r3, r4, r5]) - hH (keyL [39, 14, r2, r3, r4, r5]) +
      hV (keyT [39, 14, r2, r3, r4, r5]) - hV (keyB [39, 14, r2, r3, r4, r5]) + FzF zq [39, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_14 = true := by decide +kernel
  simp only [chkB39_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 15, r2, r3, r4, r5]) - hH (keyL [39, 15, r2, r3, r4, r5]) +
      hV (keyT [39, 15, r2, r3, r4, r5]) - hV (keyB [39, 15, r2, r3, r4, r5]) + FzF zq [39, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_15 :
    ∀ r2, r2 < 64 → allowed (code3 39 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 15, r2, r3, r4, r5]) - hH (keyL [39, 15, r2, r3, r4, r5]) +
      hV (keyT [39, 15, r2, r3, r4, r5]) - hV (keyB [39, 15, r2, r3, r4, r5]) + FzF zq [39, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_15 = true := by decide +kernel
  simp only [chkB39_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 16, r2, r3, r4, r5]) - hH (keyL [39, 16, r2, r3, r4, r5]) +
      hV (keyT [39, 16, r2, r3, r4, r5]) - hV (keyB [39, 16, r2, r3, r4, r5]) + FzF zq [39, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_16 :
    ∀ r2, r2 < 64 → allowed (code3 39 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 16, r2, r3, r4, r5]) - hH (keyL [39, 16, r2, r3, r4, r5]) +
      hV (keyT [39, 16, r2, r3, r4, r5]) - hV (keyB [39, 16, r2, r3, r4, r5]) + FzF zq [39, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_16 = true := by decide +kernel
  simp only [chkB39_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 17, r2, r3, r4, r5]) - hH (keyL [39, 17, r2, r3, r4, r5]) +
      hV (keyT [39, 17, r2, r3, r4, r5]) - hV (keyB [39, 17, r2, r3, r4, r5]) + FzF zq [39, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_17 :
    ∀ r2, r2 < 64 → allowed (code3 39 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 17, r2, r3, r4, r5]) - hH (keyL [39, 17, r2, r3, r4, r5]) +
      hV (keyT [39, 17, r2, r3, r4, r5]) - hV (keyB [39, 17, r2, r3, r4, r5]) + FzF zq [39, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_17 = true := by decide +kernel
  simp only [chkB39_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 18, r2, r3, r4, r5]) - hH (keyL [39, 18, r2, r3, r4, r5]) +
      hV (keyT [39, 18, r2, r3, r4, r5]) - hV (keyB [39, 18, r2, r3, r4, r5]) + FzF zq [39, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_18 :
    ∀ r2, r2 < 64 → allowed (code3 39 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 18, r2, r3, r4, r5]) - hH (keyL [39, 18, r2, r3, r4, r5]) +
      hV (keyT [39, 18, r2, r3, r4, r5]) - hV (keyB [39, 18, r2, r3, r4, r5]) + FzF zq [39, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_18 = true := by decide +kernel
  simp only [chkB39_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 19, r2, r3, r4, r5]) - hH (keyL [39, 19, r2, r3, r4, r5]) +
      hV (keyT [39, 19, r2, r3, r4, r5]) - hV (keyB [39, 19, r2, r3, r4, r5]) + FzF zq [39, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_19 :
    ∀ r2, r2 < 64 → allowed (code3 39 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 19, r2, r3, r4, r5]) - hH (keyL [39, 19, r2, r3, r4, r5]) +
      hV (keyT [39, 19, r2, r3, r4, r5]) - hV (keyB [39, 19, r2, r3, r4, r5]) + FzF zq [39, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_19 = true := by decide +kernel
  simp only [chkB39_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 20, r2, r3, r4, r5]) - hH (keyL [39, 20, r2, r3, r4, r5]) +
      hV (keyT [39, 20, r2, r3, r4, r5]) - hV (keyB [39, 20, r2, r3, r4, r5]) + FzF zq [39, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_20 :
    ∀ r2, r2 < 64 → allowed (code3 39 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 20, r2, r3, r4, r5]) - hH (keyL [39, 20, r2, r3, r4, r5]) +
      hV (keyT [39, 20, r2, r3, r4, r5]) - hV (keyB [39, 20, r2, r3, r4, r5]) + FzF zq [39, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_20 = true := by decide +kernel
  simp only [chkB39_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 21, r2, r3, r4, r5]) - hH (keyL [39, 21, r2, r3, r4, r5]) +
      hV (keyT [39, 21, r2, r3, r4, r5]) - hV (keyB [39, 21, r2, r3, r4, r5]) + FzF zq [39, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_21 :
    ∀ r2, r2 < 64 → allowed (code3 39 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 21, r2, r3, r4, r5]) - hH (keyL [39, 21, r2, r3, r4, r5]) +
      hV (keyT [39, 21, r2, r3, r4, r5]) - hV (keyB [39, 21, r2, r3, r4, r5]) + FzF zq [39, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_21 = true := by decide +kernel
  simp only [chkB39_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 22, r2, r3, r4, r5]) - hH (keyL [39, 22, r2, r3, r4, r5]) +
      hV (keyT [39, 22, r2, r3, r4, r5]) - hV (keyB [39, 22, r2, r3, r4, r5]) + FzF zq [39, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_22 :
    ∀ r2, r2 < 64 → allowed (code3 39 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 22, r2, r3, r4, r5]) - hH (keyL [39, 22, r2, r3, r4, r5]) +
      hV (keyT [39, 22, r2, r3, r4, r5]) - hV (keyB [39, 22, r2, r3, r4, r5]) + FzF zq [39, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_22 = true := by decide +kernel
  simp only [chkB39_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 23, r2, r3, r4, r5]) - hH (keyL [39, 23, r2, r3, r4, r5]) +
      hV (keyT [39, 23, r2, r3, r4, r5]) - hV (keyB [39, 23, r2, r3, r4, r5]) + FzF zq [39, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_23 :
    ∀ r2, r2 < 64 → allowed (code3 39 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 23, r2, r3, r4, r5]) - hH (keyL [39, 23, r2, r3, r4, r5]) +
      hV (keyT [39, 23, r2, r3, r4, r5]) - hV (keyB [39, 23, r2, r3, r4, r5]) + FzF zq [39, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_23 = true := by decide +kernel
  simp only [chkB39_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 24, r2, r3, r4, r5]) - hH (keyL [39, 24, r2, r3, r4, r5]) +
      hV (keyT [39, 24, r2, r3, r4, r5]) - hV (keyB [39, 24, r2, r3, r4, r5]) + FzF zq [39, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_24 :
    ∀ r2, r2 < 64 → allowed (code3 39 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 24, r2, r3, r4, r5]) - hH (keyL [39, 24, r2, r3, r4, r5]) +
      hV (keyT [39, 24, r2, r3, r4, r5]) - hV (keyB [39, 24, r2, r3, r4, r5]) + FzF zq [39, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_24 = true := by decide +kernel
  simp only [chkB39_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 25, r2, r3, r4, r5]) - hH (keyL [39, 25, r2, r3, r4, r5]) +
      hV (keyT [39, 25, r2, r3, r4, r5]) - hV (keyB [39, 25, r2, r3, r4, r5]) + FzF zq [39, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_25 :
    ∀ r2, r2 < 64 → allowed (code3 39 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 25, r2, r3, r4, r5]) - hH (keyL [39, 25, r2, r3, r4, r5]) +
      hV (keyT [39, 25, r2, r3, r4, r5]) - hV (keyB [39, 25, r2, r3, r4, r5]) + FzF zq [39, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_25 = true := by decide +kernel
  simp only [chkB39_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 26, r2, r3, r4, r5]) - hH (keyL [39, 26, r2, r3, r4, r5]) +
      hV (keyT [39, 26, r2, r3, r4, r5]) - hV (keyB [39, 26, r2, r3, r4, r5]) + FzF zq [39, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_26 :
    ∀ r2, r2 < 64 → allowed (code3 39 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 26, r2, r3, r4, r5]) - hH (keyL [39, 26, r2, r3, r4, r5]) +
      hV (keyT [39, 26, r2, r3, r4, r5]) - hV (keyB [39, 26, r2, r3, r4, r5]) + FzF zq [39, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_26 = true := by decide +kernel
  simp only [chkB39_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 27, r2, r3, r4, r5]) - hH (keyL [39, 27, r2, r3, r4, r5]) +
      hV (keyT [39, 27, r2, r3, r4, r5]) - hV (keyB [39, 27, r2, r3, r4, r5]) + FzF zq [39, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_27 :
    ∀ r2, r2 < 64 → allowed (code3 39 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 27, r2, r3, r4, r5]) - hH (keyL [39, 27, r2, r3, r4, r5]) +
      hV (keyT [39, 27, r2, r3, r4, r5]) - hV (keyB [39, 27, r2, r3, r4, r5]) + FzF zq [39, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_27 = true := by decide +kernel
  simp only [chkB39_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 28, r2, r3, r4, r5]) - hH (keyL [39, 28, r2, r3, r4, r5]) +
      hV (keyT [39, 28, r2, r3, r4, r5]) - hV (keyB [39, 28, r2, r3, r4, r5]) + FzF zq [39, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_28 :
    ∀ r2, r2 < 64 → allowed (code3 39 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 28, r2, r3, r4, r5]) - hH (keyL [39, 28, r2, r3, r4, r5]) +
      hV (keyT [39, 28, r2, r3, r4, r5]) - hV (keyB [39, 28, r2, r3, r4, r5]) + FzF zq [39, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_28 = true := by decide +kernel
  simp only [chkB39_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 29, r2, r3, r4, r5]) - hH (keyL [39, 29, r2, r3, r4, r5]) +
      hV (keyT [39, 29, r2, r3, r4, r5]) - hV (keyB [39, 29, r2, r3, r4, r5]) + FzF zq [39, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_29 :
    ∀ r2, r2 < 64 → allowed (code3 39 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 29, r2, r3, r4, r5]) - hH (keyL [39, 29, r2, r3, r4, r5]) +
      hV (keyT [39, 29, r2, r3, r4, r5]) - hV (keyB [39, 29, r2, r3, r4, r5]) + FzF zq [39, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_29 = true := by decide +kernel
  simp only [chkB39_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 30, r2, r3, r4, r5]) - hH (keyL [39, 30, r2, r3, r4, r5]) +
      hV (keyT [39, 30, r2, r3, r4, r5]) - hV (keyB [39, 30, r2, r3, r4, r5]) + FzF zq [39, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_30 :
    ∀ r2, r2 < 64 → allowed (code3 39 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 30, r2, r3, r4, r5]) - hH (keyL [39, 30, r2, r3, r4, r5]) +
      hV (keyT [39, 30, r2, r3, r4, r5]) - hV (keyB [39, 30, r2, r3, r4, r5]) + FzF zq [39, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_30 = true := by decide +kernel
  simp only [chkB39_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 31, r2, r3, r4, r5]) - hH (keyL [39, 31, r2, r3, r4, r5]) +
      hV (keyT [39, 31, r2, r3, r4, r5]) - hV (keyB [39, 31, r2, r3, r4, r5]) + FzF zq [39, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_31 :
    ∀ r2, r2 < 64 → allowed (code3 39 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 31, r2, r3, r4, r5]) - hH (keyL [39, 31, r2, r3, r4, r5]) +
      hV (keyT [39, 31, r2, r3, r4, r5]) - hV (keyB [39, 31, r2, r3, r4, r5]) + FzF zq [39, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_31 = true := by decide +kernel
  simp only [chkB39_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 32, r2, r3, r4, r5]) - hH (keyL [39, 32, r2, r3, r4, r5]) +
      hV (keyT [39, 32, r2, r3, r4, r5]) - hV (keyB [39, 32, r2, r3, r4, r5]) + FzF zq [39, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_32 :
    ∀ r2, r2 < 64 → allowed (code3 39 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 32, r2, r3, r4, r5]) - hH (keyL [39, 32, r2, r3, r4, r5]) +
      hV (keyT [39, 32, r2, r3, r4, r5]) - hV (keyB [39, 32, r2, r3, r4, r5]) + FzF zq [39, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_32 = true := by decide +kernel
  simp only [chkB39_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 33, r2, r3, r4, r5]) - hH (keyL [39, 33, r2, r3, r4, r5]) +
      hV (keyT [39, 33, r2, r3, r4, r5]) - hV (keyB [39, 33, r2, r3, r4, r5]) + FzF zq [39, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_33 :
    ∀ r2, r2 < 64 → allowed (code3 39 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 33, r2, r3, r4, r5]) - hH (keyL [39, 33, r2, r3, r4, r5]) +
      hV (keyT [39, 33, r2, r3, r4, r5]) - hV (keyB [39, 33, r2, r3, r4, r5]) + FzF zq [39, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_33 = true := by decide +kernel
  simp only [chkB39_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 34, r2, r3, r4, r5]) - hH (keyL [39, 34, r2, r3, r4, r5]) +
      hV (keyT [39, 34, r2, r3, r4, r5]) - hV (keyB [39, 34, r2, r3, r4, r5]) + FzF zq [39, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_34 :
    ∀ r2, r2 < 64 → allowed (code3 39 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 34, r2, r3, r4, r5]) - hH (keyL [39, 34, r2, r3, r4, r5]) +
      hV (keyT [39, 34, r2, r3, r4, r5]) - hV (keyB [39, 34, r2, r3, r4, r5]) + FzF zq [39, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_34 = true := by decide +kernel
  simp only [chkB39_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 35, r2, r3, r4, r5]) - hH (keyL [39, 35, r2, r3, r4, r5]) +
      hV (keyT [39, 35, r2, r3, r4, r5]) - hV (keyB [39, 35, r2, r3, r4, r5]) + FzF zq [39, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_35 :
    ∀ r2, r2 < 64 → allowed (code3 39 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 35, r2, r3, r4, r5]) - hH (keyL [39, 35, r2, r3, r4, r5]) +
      hV (keyT [39, 35, r2, r3, r4, r5]) - hV (keyB [39, 35, r2, r3, r4, r5]) + FzF zq [39, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_35 = true := by decide +kernel
  simp only [chkB39_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 36, r2, r3, r4, r5]) - hH (keyL [39, 36, r2, r3, r4, r5]) +
      hV (keyT [39, 36, r2, r3, r4, r5]) - hV (keyB [39, 36, r2, r3, r4, r5]) + FzF zq [39, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_36 :
    ∀ r2, r2 < 64 → allowed (code3 39 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 36, r2, r3, r4, r5]) - hH (keyL [39, 36, r2, r3, r4, r5]) +
      hV (keyT [39, 36, r2, r3, r4, r5]) - hV (keyB [39, 36, r2, r3, r4, r5]) + FzF zq [39, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_36 = true := by decide +kernel
  simp only [chkB39_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 37, r2, r3, r4, r5]) - hH (keyL [39, 37, r2, r3, r4, r5]) +
      hV (keyT [39, 37, r2, r3, r4, r5]) - hV (keyB [39, 37, r2, r3, r4, r5]) + FzF zq [39, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_37 :
    ∀ r2, r2 < 64 → allowed (code3 39 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 37, r2, r3, r4, r5]) - hH (keyL [39, 37, r2, r3, r4, r5]) +
      hV (keyT [39, 37, r2, r3, r4, r5]) - hV (keyB [39, 37, r2, r3, r4, r5]) + FzF zq [39, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_37 = true := by decide +kernel
  simp only [chkB39_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 38, r2, r3, r4, r5]) - hH (keyL [39, 38, r2, r3, r4, r5]) +
      hV (keyT [39, 38, r2, r3, r4, r5]) - hV (keyB [39, 38, r2, r3, r4, r5]) + FzF zq [39, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_38 :
    ∀ r2, r2 < 64 → allowed (code3 39 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 38, r2, r3, r4, r5]) - hH (keyL [39, 38, r2, r3, r4, r5]) +
      hV (keyT [39, 38, r2, r3, r4, r5]) - hV (keyB [39, 38, r2, r3, r4, r5]) + FzF zq [39, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_38 = true := by decide +kernel
  simp only [chkB39_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 39, r2, r3, r4, r5]) - hH (keyL [39, 39, r2, r3, r4, r5]) +
      hV (keyT [39, 39, r2, r3, r4, r5]) - hV (keyB [39, 39, r2, r3, r4, r5]) + FzF zq [39, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_39 :
    ∀ r2, r2 < 64 → allowed (code3 39 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 39, r2, r3, r4, r5]) - hH (keyL [39, 39, r2, r3, r4, r5]) +
      hV (keyT [39, 39, r2, r3, r4, r5]) - hV (keyB [39, 39, r2, r3, r4, r5]) + FzF zq [39, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_39 = true := by decide +kernel
  simp only [chkB39_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 40, r2, r3, r4, r5]) - hH (keyL [39, 40, r2, r3, r4, r5]) +
      hV (keyT [39, 40, r2, r3, r4, r5]) - hV (keyB [39, 40, r2, r3, r4, r5]) + FzF zq [39, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_40 :
    ∀ r2, r2 < 64 → allowed (code3 39 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 40, r2, r3, r4, r5]) - hH (keyL [39, 40, r2, r3, r4, r5]) +
      hV (keyT [39, 40, r2, r3, r4, r5]) - hV (keyB [39, 40, r2, r3, r4, r5]) + FzF zq [39, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_40 = true := by decide +kernel
  simp only [chkB39_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 41, r2, r3, r4, r5]) - hH (keyL [39, 41, r2, r3, r4, r5]) +
      hV (keyT [39, 41, r2, r3, r4, r5]) - hV (keyB [39, 41, r2, r3, r4, r5]) + FzF zq [39, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_41 :
    ∀ r2, r2 < 64 → allowed (code3 39 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 41, r2, r3, r4, r5]) - hH (keyL [39, 41, r2, r3, r4, r5]) +
      hV (keyT [39, 41, r2, r3, r4, r5]) - hV (keyB [39, 41, r2, r3, r4, r5]) + FzF zq [39, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_41 = true := by decide +kernel
  simp only [chkB39_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 42, r2, r3, r4, r5]) - hH (keyL [39, 42, r2, r3, r4, r5]) +
      hV (keyT [39, 42, r2, r3, r4, r5]) - hV (keyB [39, 42, r2, r3, r4, r5]) + FzF zq [39, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_42 :
    ∀ r2, r2 < 64 → allowed (code3 39 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 42, r2, r3, r4, r5]) - hH (keyL [39, 42, r2, r3, r4, r5]) +
      hV (keyT [39, 42, r2, r3, r4, r5]) - hV (keyB [39, 42, r2, r3, r4, r5]) + FzF zq [39, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_42 = true := by decide +kernel
  simp only [chkB39_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 43, r2, r3, r4, r5]) - hH (keyL [39, 43, r2, r3, r4, r5]) +
      hV (keyT [39, 43, r2, r3, r4, r5]) - hV (keyB [39, 43, r2, r3, r4, r5]) + FzF zq [39, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_43 :
    ∀ r2, r2 < 64 → allowed (code3 39 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 43, r2, r3, r4, r5]) - hH (keyL [39, 43, r2, r3, r4, r5]) +
      hV (keyT [39, 43, r2, r3, r4, r5]) - hV (keyB [39, 43, r2, r3, r4, r5]) + FzF zq [39, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_43 = true := by decide +kernel
  simp only [chkB39_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 44, r2, r3, r4, r5]) - hH (keyL [39, 44, r2, r3, r4, r5]) +
      hV (keyT [39, 44, r2, r3, r4, r5]) - hV (keyB [39, 44, r2, r3, r4, r5]) + FzF zq [39, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_44 :
    ∀ r2, r2 < 64 → allowed (code3 39 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 44, r2, r3, r4, r5]) - hH (keyL [39, 44, r2, r3, r4, r5]) +
      hV (keyT [39, 44, r2, r3, r4, r5]) - hV (keyB [39, 44, r2, r3, r4, r5]) + FzF zq [39, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_44 = true := by decide +kernel
  simp only [chkB39_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 45, r2, r3, r4, r5]) - hH (keyL [39, 45, r2, r3, r4, r5]) +
      hV (keyT [39, 45, r2, r3, r4, r5]) - hV (keyB [39, 45, r2, r3, r4, r5]) + FzF zq [39, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_45 :
    ∀ r2, r2 < 64 → allowed (code3 39 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 45, r2, r3, r4, r5]) - hH (keyL [39, 45, r2, r3, r4, r5]) +
      hV (keyT [39, 45, r2, r3, r4, r5]) - hV (keyB [39, 45, r2, r3, r4, r5]) + FzF zq [39, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_45 = true := by decide +kernel
  simp only [chkB39_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 46, r2, r3, r4, r5]) - hH (keyL [39, 46, r2, r3, r4, r5]) +
      hV (keyT [39, 46, r2, r3, r4, r5]) - hV (keyB [39, 46, r2, r3, r4, r5]) + FzF zq [39, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_46 :
    ∀ r2, r2 < 64 → allowed (code3 39 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 46, r2, r3, r4, r5]) - hH (keyL [39, 46, r2, r3, r4, r5]) +
      hV (keyT [39, 46, r2, r3, r4, r5]) - hV (keyB [39, 46, r2, r3, r4, r5]) + FzF zq [39, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_46 = true := by decide +kernel
  simp only [chkB39_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 47, r2, r3, r4, r5]) - hH (keyL [39, 47, r2, r3, r4, r5]) +
      hV (keyT [39, 47, r2, r3, r4, r5]) - hV (keyB [39, 47, r2, r3, r4, r5]) + FzF zq [39, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_47 :
    ∀ r2, r2 < 64 → allowed (code3 39 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 47, r2, r3, r4, r5]) - hH (keyL [39, 47, r2, r3, r4, r5]) +
      hV (keyT [39, 47, r2, r3, r4, r5]) - hV (keyB [39, 47, r2, r3, r4, r5]) + FzF zq [39, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_47 = true := by decide +kernel
  simp only [chkB39_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 48, r2, r3, r4, r5]) - hH (keyL [39, 48, r2, r3, r4, r5]) +
      hV (keyT [39, 48, r2, r3, r4, r5]) - hV (keyB [39, 48, r2, r3, r4, r5]) + FzF zq [39, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_48 :
    ∀ r2, r2 < 64 → allowed (code3 39 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 48, r2, r3, r4, r5]) - hH (keyL [39, 48, r2, r3, r4, r5]) +
      hV (keyT [39, 48, r2, r3, r4, r5]) - hV (keyB [39, 48, r2, r3, r4, r5]) + FzF zq [39, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_48 = true := by decide +kernel
  simp only [chkB39_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 49, r2, r3, r4, r5]) - hH (keyL [39, 49, r2, r3, r4, r5]) +
      hV (keyT [39, 49, r2, r3, r4, r5]) - hV (keyB [39, 49, r2, r3, r4, r5]) + FzF zq [39, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_49 :
    ∀ r2, r2 < 64 → allowed (code3 39 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 49, r2, r3, r4, r5]) - hH (keyL [39, 49, r2, r3, r4, r5]) +
      hV (keyT [39, 49, r2, r3, r4, r5]) - hV (keyB [39, 49, r2, r3, r4, r5]) + FzF zq [39, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_49 = true := by decide +kernel
  simp only [chkB39_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 50, r2, r3, r4, r5]) - hH (keyL [39, 50, r2, r3, r4, r5]) +
      hV (keyT [39, 50, r2, r3, r4, r5]) - hV (keyB [39, 50, r2, r3, r4, r5]) + FzF zq [39, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_50 :
    ∀ r2, r2 < 64 → allowed (code3 39 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 50, r2, r3, r4, r5]) - hH (keyL [39, 50, r2, r3, r4, r5]) +
      hV (keyT [39, 50, r2, r3, r4, r5]) - hV (keyB [39, 50, r2, r3, r4, r5]) + FzF zq [39, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_50 = true := by decide +kernel
  simp only [chkB39_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 51, r2, r3, r4, r5]) - hH (keyL [39, 51, r2, r3, r4, r5]) +
      hV (keyT [39, 51, r2, r3, r4, r5]) - hV (keyB [39, 51, r2, r3, r4, r5]) + FzF zq [39, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_51 :
    ∀ r2, r2 < 64 → allowed (code3 39 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 51, r2, r3, r4, r5]) - hH (keyL [39, 51, r2, r3, r4, r5]) +
      hV (keyT [39, 51, r2, r3, r4, r5]) - hV (keyB [39, 51, r2, r3, r4, r5]) + FzF zq [39, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_51 = true := by decide +kernel
  simp only [chkB39_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 52, r2, r3, r4, r5]) - hH (keyL [39, 52, r2, r3, r4, r5]) +
      hV (keyT [39, 52, r2, r3, r4, r5]) - hV (keyB [39, 52, r2, r3, r4, r5]) + FzF zq [39, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_52 :
    ∀ r2, r2 < 64 → allowed (code3 39 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 52, r2, r3, r4, r5]) - hH (keyL [39, 52, r2, r3, r4, r5]) +
      hV (keyT [39, 52, r2, r3, r4, r5]) - hV (keyB [39, 52, r2, r3, r4, r5]) + FzF zq [39, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_52 = true := by decide +kernel
  simp only [chkB39_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 53, r2, r3, r4, r5]) - hH (keyL [39, 53, r2, r3, r4, r5]) +
      hV (keyT [39, 53, r2, r3, r4, r5]) - hV (keyB [39, 53, r2, r3, r4, r5]) + FzF zq [39, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_53 :
    ∀ r2, r2 < 64 → allowed (code3 39 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 53, r2, r3, r4, r5]) - hH (keyL [39, 53, r2, r3, r4, r5]) +
      hV (keyT [39, 53, r2, r3, r4, r5]) - hV (keyB [39, 53, r2, r3, r4, r5]) + FzF zq [39, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_53 = true := by decide +kernel
  simp only [chkB39_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 54, r2, r3, r4, r5]) - hH (keyL [39, 54, r2, r3, r4, r5]) +
      hV (keyT [39, 54, r2, r3, r4, r5]) - hV (keyB [39, 54, r2, r3, r4, r5]) + FzF zq [39, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_54 :
    ∀ r2, r2 < 64 → allowed (code3 39 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 54, r2, r3, r4, r5]) - hH (keyL [39, 54, r2, r3, r4, r5]) +
      hV (keyT [39, 54, r2, r3, r4, r5]) - hV (keyB [39, 54, r2, r3, r4, r5]) + FzF zq [39, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_54 = true := by decide +kernel
  simp only [chkB39_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 55, r2, r3, r4, r5]) - hH (keyL [39, 55, r2, r3, r4, r5]) +
      hV (keyT [39, 55, r2, r3, r4, r5]) - hV (keyB [39, 55, r2, r3, r4, r5]) + FzF zq [39, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_55 :
    ∀ r2, r2 < 64 → allowed (code3 39 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 55, r2, r3, r4, r5]) - hH (keyL [39, 55, r2, r3, r4, r5]) +
      hV (keyT [39, 55, r2, r3, r4, r5]) - hV (keyB [39, 55, r2, r3, r4, r5]) + FzF zq [39, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_55 = true := by decide +kernel
  simp only [chkB39_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 56, r2, r3, r4, r5]) - hH (keyL [39, 56, r2, r3, r4, r5]) +
      hV (keyT [39, 56, r2, r3, r4, r5]) - hV (keyB [39, 56, r2, r3, r4, r5]) + FzF zq [39, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_56 :
    ∀ r2, r2 < 64 → allowed (code3 39 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 56, r2, r3, r4, r5]) - hH (keyL [39, 56, r2, r3, r4, r5]) +
      hV (keyT [39, 56, r2, r3, r4, r5]) - hV (keyB [39, 56, r2, r3, r4, r5]) + FzF zq [39, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_56 = true := by decide +kernel
  simp only [chkB39_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 57, r2, r3, r4, r5]) - hH (keyL [39, 57, r2, r3, r4, r5]) +
      hV (keyT [39, 57, r2, r3, r4, r5]) - hV (keyB [39, 57, r2, r3, r4, r5]) + FzF zq [39, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_57 :
    ∀ r2, r2 < 64 → allowed (code3 39 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 57, r2, r3, r4, r5]) - hH (keyL [39, 57, r2, r3, r4, r5]) +
      hV (keyT [39, 57, r2, r3, r4, r5]) - hV (keyB [39, 57, r2, r3, r4, r5]) + FzF zq [39, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_57 = true := by decide +kernel
  simp only [chkB39_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 58, r2, r3, r4, r5]) - hH (keyL [39, 58, r2, r3, r4, r5]) +
      hV (keyT [39, 58, r2, r3, r4, r5]) - hV (keyB [39, 58, r2, r3, r4, r5]) + FzF zq [39, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_58 :
    ∀ r2, r2 < 64 → allowed (code3 39 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 58, r2, r3, r4, r5]) - hH (keyL [39, 58, r2, r3, r4, r5]) +
      hV (keyT [39, 58, r2, r3, r4, r5]) - hV (keyB [39, 58, r2, r3, r4, r5]) + FzF zq [39, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_58 = true := by decide +kernel
  simp only [chkB39_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 59, r2, r3, r4, r5]) - hH (keyL [39, 59, r2, r3, r4, r5]) +
      hV (keyT [39, 59, r2, r3, r4, r5]) - hV (keyB [39, 59, r2, r3, r4, r5]) + FzF zq [39, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_59 :
    ∀ r2, r2 < 64 → allowed (code3 39 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 59, r2, r3, r4, r5]) - hH (keyL [39, 59, r2, r3, r4, r5]) +
      hV (keyT [39, 59, r2, r3, r4, r5]) - hV (keyB [39, 59, r2, r3, r4, r5]) + FzF zq [39, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_59 = true := by decide +kernel
  simp only [chkB39_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 60, r2, r3, r4, r5]) - hH (keyL [39, 60, r2, r3, r4, r5]) +
      hV (keyT [39, 60, r2, r3, r4, r5]) - hV (keyB [39, 60, r2, r3, r4, r5]) + FzF zq [39, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_60 :
    ∀ r2, r2 < 64 → allowed (code3 39 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 60, r2, r3, r4, r5]) - hH (keyL [39, 60, r2, r3, r4, r5]) +
      hV (keyT [39, 60, r2, r3, r4, r5]) - hV (keyB [39, 60, r2, r3, r4, r5]) + FzF zq [39, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_60 = true := by decide +kernel
  simp only [chkB39_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 61, r2, r3, r4, r5]) - hH (keyL [39, 61, r2, r3, r4, r5]) +
      hV (keyT [39, 61, r2, r3, r4, r5]) - hV (keyB [39, 61, r2, r3, r4, r5]) + FzF zq [39, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_61 :
    ∀ r2, r2 < 64 → allowed (code3 39 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 61, r2, r3, r4, r5]) - hH (keyL [39, 61, r2, r3, r4, r5]) +
      hV (keyT [39, 61, r2, r3, r4, r5]) - hV (keyB [39, 61, r2, r3, r4, r5]) + FzF zq [39, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_61 = true := by decide +kernel
  simp only [chkB39_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 62, r2, r3, r4, r5]) - hH (keyL [39, 62, r2, r3, r4, r5]) +
      hV (keyT [39, 62, r2, r3, r4, r5]) - hV (keyB [39, 62, r2, r3, r4, r5]) + FzF zq [39, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_62 :
    ∀ r2, r2 < 64 → allowed (code3 39 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 62, r2, r3, r4, r5]) - hH (keyL [39, 62, r2, r3, r4, r5]) +
      hV (keyT [39, 62, r2, r3, r4, r5]) - hV (keyB [39, 62, r2, r3, r4, r5]) + FzF zq [39, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_62 = true := by decide +kernel
  simp only [chkB39_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB39_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 39 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [39, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 63, r2, r3, r4, r5]) - hH (keyL [39, 63, r2, r3, r4, r5]) +
      hV (keyT [39, 63, r2, r3, r4, r5]) - hV (keyB [39, 63, r2, r3, r4, r5]) + FzF zq [39, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk39_63 :
    ∀ r2, r2 < 64 → allowed (code3 39 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, 63, r2, r3, r4, r5]) - hH (keyL [39, 63, r2, r3, r4, r5]) +
      hV (keyT [39, 63, r2, r3, r4, r5]) - hV (keyB [39, 63, r2, r3, r4, r5]) + FzF zq [39, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB39_63 = true := by decide +kernel
  simp only [chkB39_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 39 satisfies the certificate inequality. -/
theorem chk39 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 39 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [39, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [39, r1, r2, r3, r4, r5]) - hH (keyL [39, r1, r2, r3, r4, r5]) +
      hV (keyT [39, r1, r2, r3, r4, r5]) - hV (keyB [39, r1, r2, r3, r4, r5]) + FzF zq [39, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk39_0
  · exact chk39_1
  · exact chk39_2
  · exact chk39_3
  · exact chk39_4
  · exact chk39_5
  · exact chk39_6
  · exact chk39_7
  · exact chk39_8
  · exact chk39_9
  · exact chk39_10
  · exact chk39_11
  · exact chk39_12
  · exact chk39_13
  · exact chk39_14
  · exact chk39_15
  · exact chk39_16
  · exact chk39_17
  · exact chk39_18
  · exact chk39_19
  · exact chk39_20
  · exact chk39_21
  · exact chk39_22
  · exact chk39_23
  · exact chk39_24
  · exact chk39_25
  · exact chk39_26
  · exact chk39_27
  · exact chk39_28
  · exact chk39_29
  · exact chk39_30
  · exact chk39_31
  · exact chk39_32
  · exact chk39_33
  · exact chk39_34
  · exact chk39_35
  · exact chk39_36
  · exact chk39_37
  · exact chk39_38
  · exact chk39_39
  · exact chk39_40
  · exact chk39_41
  · exact chk39_42
  · exact chk39_43
  · exact chk39_44
  · exact chk39_45
  · exact chk39_46
  · exact chk39_47
  · exact chk39_48
  · exact chk39_49
  · exact chk39_50
  · exact chk39_51
  · exact chk39_52
  · exact chk39_53
  · exact chk39_54
  · exact chk39_55
  · exact chk39_56
  · exact chk39_57
  · exact chk39_58
  · exact chk39_59
  · exact chk39_60
  · exact chk39_61
  · exact chk39_62
  · exact chk39_63

end ThinCoupled.Proto6
