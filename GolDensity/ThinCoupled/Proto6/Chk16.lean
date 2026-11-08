import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB16_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 0, r2, r3, r4, r5]) - hH (keyL [16, 0, r2, r3, r4, r5]) +
      hV (keyT [16, 0, r2, r3, r4, r5]) - hV (keyB [16, 0, r2, r3, r4, r5]) + FzF zq [16, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_0 :
    ∀ r2, r2 < 64 → allowed (code3 16 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 0, r2, r3, r4, r5]) - hH (keyL [16, 0, r2, r3, r4, r5]) +
      hV (keyT [16, 0, r2, r3, r4, r5]) - hV (keyB [16, 0, r2, r3, r4, r5]) + FzF zq [16, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_0 = true := by decide +kernel
  simp only [chkB16_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 1, r2, r3, r4, r5]) - hH (keyL [16, 1, r2, r3, r4, r5]) +
      hV (keyT [16, 1, r2, r3, r4, r5]) - hV (keyB [16, 1, r2, r3, r4, r5]) + FzF zq [16, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_1 :
    ∀ r2, r2 < 64 → allowed (code3 16 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 1, r2, r3, r4, r5]) - hH (keyL [16, 1, r2, r3, r4, r5]) +
      hV (keyT [16, 1, r2, r3, r4, r5]) - hV (keyB [16, 1, r2, r3, r4, r5]) + FzF zq [16, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_1 = true := by decide +kernel
  simp only [chkB16_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 2, r2, r3, r4, r5]) - hH (keyL [16, 2, r2, r3, r4, r5]) +
      hV (keyT [16, 2, r2, r3, r4, r5]) - hV (keyB [16, 2, r2, r3, r4, r5]) + FzF zq [16, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_2 :
    ∀ r2, r2 < 64 → allowed (code3 16 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 2, r2, r3, r4, r5]) - hH (keyL [16, 2, r2, r3, r4, r5]) +
      hV (keyT [16, 2, r2, r3, r4, r5]) - hV (keyB [16, 2, r2, r3, r4, r5]) + FzF zq [16, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_2 = true := by decide +kernel
  simp only [chkB16_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 3, r2, r3, r4, r5]) - hH (keyL [16, 3, r2, r3, r4, r5]) +
      hV (keyT [16, 3, r2, r3, r4, r5]) - hV (keyB [16, 3, r2, r3, r4, r5]) + FzF zq [16, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_3 :
    ∀ r2, r2 < 64 → allowed (code3 16 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 3, r2, r3, r4, r5]) - hH (keyL [16, 3, r2, r3, r4, r5]) +
      hV (keyT [16, 3, r2, r3, r4, r5]) - hV (keyB [16, 3, r2, r3, r4, r5]) + FzF zq [16, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_3 = true := by decide +kernel
  simp only [chkB16_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 4, r2, r3, r4, r5]) - hH (keyL [16, 4, r2, r3, r4, r5]) +
      hV (keyT [16, 4, r2, r3, r4, r5]) - hV (keyB [16, 4, r2, r3, r4, r5]) + FzF zq [16, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_4 :
    ∀ r2, r2 < 64 → allowed (code3 16 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 4, r2, r3, r4, r5]) - hH (keyL [16, 4, r2, r3, r4, r5]) +
      hV (keyT [16, 4, r2, r3, r4, r5]) - hV (keyB [16, 4, r2, r3, r4, r5]) + FzF zq [16, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_4 = true := by decide +kernel
  simp only [chkB16_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 5, r2, r3, r4, r5]) - hH (keyL [16, 5, r2, r3, r4, r5]) +
      hV (keyT [16, 5, r2, r3, r4, r5]) - hV (keyB [16, 5, r2, r3, r4, r5]) + FzF zq [16, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_5 :
    ∀ r2, r2 < 64 → allowed (code3 16 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 5, r2, r3, r4, r5]) - hH (keyL [16, 5, r2, r3, r4, r5]) +
      hV (keyT [16, 5, r2, r3, r4, r5]) - hV (keyB [16, 5, r2, r3, r4, r5]) + FzF zq [16, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_5 = true := by decide +kernel
  simp only [chkB16_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 6, r2, r3, r4, r5]) - hH (keyL [16, 6, r2, r3, r4, r5]) +
      hV (keyT [16, 6, r2, r3, r4, r5]) - hV (keyB [16, 6, r2, r3, r4, r5]) + FzF zq [16, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_6 :
    ∀ r2, r2 < 64 → allowed (code3 16 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 6, r2, r3, r4, r5]) - hH (keyL [16, 6, r2, r3, r4, r5]) +
      hV (keyT [16, 6, r2, r3, r4, r5]) - hV (keyB [16, 6, r2, r3, r4, r5]) + FzF zq [16, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_6 = true := by decide +kernel
  simp only [chkB16_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 7, r2, r3, r4, r5]) - hH (keyL [16, 7, r2, r3, r4, r5]) +
      hV (keyT [16, 7, r2, r3, r4, r5]) - hV (keyB [16, 7, r2, r3, r4, r5]) + FzF zq [16, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_7 :
    ∀ r2, r2 < 64 → allowed (code3 16 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 7, r2, r3, r4, r5]) - hH (keyL [16, 7, r2, r3, r4, r5]) +
      hV (keyT [16, 7, r2, r3, r4, r5]) - hV (keyB [16, 7, r2, r3, r4, r5]) + FzF zq [16, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_7 = true := by decide +kernel
  simp only [chkB16_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 8, r2, r3, r4, r5]) - hH (keyL [16, 8, r2, r3, r4, r5]) +
      hV (keyT [16, 8, r2, r3, r4, r5]) - hV (keyB [16, 8, r2, r3, r4, r5]) + FzF zq [16, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_8 :
    ∀ r2, r2 < 64 → allowed (code3 16 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 8, r2, r3, r4, r5]) - hH (keyL [16, 8, r2, r3, r4, r5]) +
      hV (keyT [16, 8, r2, r3, r4, r5]) - hV (keyB [16, 8, r2, r3, r4, r5]) + FzF zq [16, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_8 = true := by decide +kernel
  simp only [chkB16_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 9, r2, r3, r4, r5]) - hH (keyL [16, 9, r2, r3, r4, r5]) +
      hV (keyT [16, 9, r2, r3, r4, r5]) - hV (keyB [16, 9, r2, r3, r4, r5]) + FzF zq [16, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_9 :
    ∀ r2, r2 < 64 → allowed (code3 16 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 9, r2, r3, r4, r5]) - hH (keyL [16, 9, r2, r3, r4, r5]) +
      hV (keyT [16, 9, r2, r3, r4, r5]) - hV (keyB [16, 9, r2, r3, r4, r5]) + FzF zq [16, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_9 = true := by decide +kernel
  simp only [chkB16_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 10, r2, r3, r4, r5]) - hH (keyL [16, 10, r2, r3, r4, r5]) +
      hV (keyT [16, 10, r2, r3, r4, r5]) - hV (keyB [16, 10, r2, r3, r4, r5]) + FzF zq [16, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_10 :
    ∀ r2, r2 < 64 → allowed (code3 16 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 10, r2, r3, r4, r5]) - hH (keyL [16, 10, r2, r3, r4, r5]) +
      hV (keyT [16, 10, r2, r3, r4, r5]) - hV (keyB [16, 10, r2, r3, r4, r5]) + FzF zq [16, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_10 = true := by decide +kernel
  simp only [chkB16_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 11, r2, r3, r4, r5]) - hH (keyL [16, 11, r2, r3, r4, r5]) +
      hV (keyT [16, 11, r2, r3, r4, r5]) - hV (keyB [16, 11, r2, r3, r4, r5]) + FzF zq [16, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_11 :
    ∀ r2, r2 < 64 → allowed (code3 16 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 11, r2, r3, r4, r5]) - hH (keyL [16, 11, r2, r3, r4, r5]) +
      hV (keyT [16, 11, r2, r3, r4, r5]) - hV (keyB [16, 11, r2, r3, r4, r5]) + FzF zq [16, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_11 = true := by decide +kernel
  simp only [chkB16_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 12, r2, r3, r4, r5]) - hH (keyL [16, 12, r2, r3, r4, r5]) +
      hV (keyT [16, 12, r2, r3, r4, r5]) - hV (keyB [16, 12, r2, r3, r4, r5]) + FzF zq [16, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_12 :
    ∀ r2, r2 < 64 → allowed (code3 16 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 12, r2, r3, r4, r5]) - hH (keyL [16, 12, r2, r3, r4, r5]) +
      hV (keyT [16, 12, r2, r3, r4, r5]) - hV (keyB [16, 12, r2, r3, r4, r5]) + FzF zq [16, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_12 = true := by decide +kernel
  simp only [chkB16_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 13, r2, r3, r4, r5]) - hH (keyL [16, 13, r2, r3, r4, r5]) +
      hV (keyT [16, 13, r2, r3, r4, r5]) - hV (keyB [16, 13, r2, r3, r4, r5]) + FzF zq [16, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_13 :
    ∀ r2, r2 < 64 → allowed (code3 16 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 13, r2, r3, r4, r5]) - hH (keyL [16, 13, r2, r3, r4, r5]) +
      hV (keyT [16, 13, r2, r3, r4, r5]) - hV (keyB [16, 13, r2, r3, r4, r5]) + FzF zq [16, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_13 = true := by decide +kernel
  simp only [chkB16_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 14, r2, r3, r4, r5]) - hH (keyL [16, 14, r2, r3, r4, r5]) +
      hV (keyT [16, 14, r2, r3, r4, r5]) - hV (keyB [16, 14, r2, r3, r4, r5]) + FzF zq [16, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_14 :
    ∀ r2, r2 < 64 → allowed (code3 16 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 14, r2, r3, r4, r5]) - hH (keyL [16, 14, r2, r3, r4, r5]) +
      hV (keyT [16, 14, r2, r3, r4, r5]) - hV (keyB [16, 14, r2, r3, r4, r5]) + FzF zq [16, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_14 = true := by decide +kernel
  simp only [chkB16_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 15, r2, r3, r4, r5]) - hH (keyL [16, 15, r2, r3, r4, r5]) +
      hV (keyT [16, 15, r2, r3, r4, r5]) - hV (keyB [16, 15, r2, r3, r4, r5]) + FzF zq [16, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_15 :
    ∀ r2, r2 < 64 → allowed (code3 16 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 15, r2, r3, r4, r5]) - hH (keyL [16, 15, r2, r3, r4, r5]) +
      hV (keyT [16, 15, r2, r3, r4, r5]) - hV (keyB [16, 15, r2, r3, r4, r5]) + FzF zq [16, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_15 = true := by decide +kernel
  simp only [chkB16_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 16, r2, r3, r4, r5]) - hH (keyL [16, 16, r2, r3, r4, r5]) +
      hV (keyT [16, 16, r2, r3, r4, r5]) - hV (keyB [16, 16, r2, r3, r4, r5]) + FzF zq [16, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_16 :
    ∀ r2, r2 < 64 → allowed (code3 16 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 16, r2, r3, r4, r5]) - hH (keyL [16, 16, r2, r3, r4, r5]) +
      hV (keyT [16, 16, r2, r3, r4, r5]) - hV (keyB [16, 16, r2, r3, r4, r5]) + FzF zq [16, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_16 = true := by decide +kernel
  simp only [chkB16_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 17, r2, r3, r4, r5]) - hH (keyL [16, 17, r2, r3, r4, r5]) +
      hV (keyT [16, 17, r2, r3, r4, r5]) - hV (keyB [16, 17, r2, r3, r4, r5]) + FzF zq [16, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_17 :
    ∀ r2, r2 < 64 → allowed (code3 16 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 17, r2, r3, r4, r5]) - hH (keyL [16, 17, r2, r3, r4, r5]) +
      hV (keyT [16, 17, r2, r3, r4, r5]) - hV (keyB [16, 17, r2, r3, r4, r5]) + FzF zq [16, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_17 = true := by decide +kernel
  simp only [chkB16_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 18, r2, r3, r4, r5]) - hH (keyL [16, 18, r2, r3, r4, r5]) +
      hV (keyT [16, 18, r2, r3, r4, r5]) - hV (keyB [16, 18, r2, r3, r4, r5]) + FzF zq [16, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_18 :
    ∀ r2, r2 < 64 → allowed (code3 16 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 18, r2, r3, r4, r5]) - hH (keyL [16, 18, r2, r3, r4, r5]) +
      hV (keyT [16, 18, r2, r3, r4, r5]) - hV (keyB [16, 18, r2, r3, r4, r5]) + FzF zq [16, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_18 = true := by decide +kernel
  simp only [chkB16_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 19, r2, r3, r4, r5]) - hH (keyL [16, 19, r2, r3, r4, r5]) +
      hV (keyT [16, 19, r2, r3, r4, r5]) - hV (keyB [16, 19, r2, r3, r4, r5]) + FzF zq [16, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_19 :
    ∀ r2, r2 < 64 → allowed (code3 16 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 19, r2, r3, r4, r5]) - hH (keyL [16, 19, r2, r3, r4, r5]) +
      hV (keyT [16, 19, r2, r3, r4, r5]) - hV (keyB [16, 19, r2, r3, r4, r5]) + FzF zq [16, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_19 = true := by decide +kernel
  simp only [chkB16_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 20, r2, r3, r4, r5]) - hH (keyL [16, 20, r2, r3, r4, r5]) +
      hV (keyT [16, 20, r2, r3, r4, r5]) - hV (keyB [16, 20, r2, r3, r4, r5]) + FzF zq [16, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_20 :
    ∀ r2, r2 < 64 → allowed (code3 16 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 20, r2, r3, r4, r5]) - hH (keyL [16, 20, r2, r3, r4, r5]) +
      hV (keyT [16, 20, r2, r3, r4, r5]) - hV (keyB [16, 20, r2, r3, r4, r5]) + FzF zq [16, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_20 = true := by decide +kernel
  simp only [chkB16_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 21, r2, r3, r4, r5]) - hH (keyL [16, 21, r2, r3, r4, r5]) +
      hV (keyT [16, 21, r2, r3, r4, r5]) - hV (keyB [16, 21, r2, r3, r4, r5]) + FzF zq [16, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_21 :
    ∀ r2, r2 < 64 → allowed (code3 16 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 21, r2, r3, r4, r5]) - hH (keyL [16, 21, r2, r3, r4, r5]) +
      hV (keyT [16, 21, r2, r3, r4, r5]) - hV (keyB [16, 21, r2, r3, r4, r5]) + FzF zq [16, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_21 = true := by decide +kernel
  simp only [chkB16_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 22, r2, r3, r4, r5]) - hH (keyL [16, 22, r2, r3, r4, r5]) +
      hV (keyT [16, 22, r2, r3, r4, r5]) - hV (keyB [16, 22, r2, r3, r4, r5]) + FzF zq [16, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_22 :
    ∀ r2, r2 < 64 → allowed (code3 16 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 22, r2, r3, r4, r5]) - hH (keyL [16, 22, r2, r3, r4, r5]) +
      hV (keyT [16, 22, r2, r3, r4, r5]) - hV (keyB [16, 22, r2, r3, r4, r5]) + FzF zq [16, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_22 = true := by decide +kernel
  simp only [chkB16_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 23, r2, r3, r4, r5]) - hH (keyL [16, 23, r2, r3, r4, r5]) +
      hV (keyT [16, 23, r2, r3, r4, r5]) - hV (keyB [16, 23, r2, r3, r4, r5]) + FzF zq [16, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_23 :
    ∀ r2, r2 < 64 → allowed (code3 16 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 23, r2, r3, r4, r5]) - hH (keyL [16, 23, r2, r3, r4, r5]) +
      hV (keyT [16, 23, r2, r3, r4, r5]) - hV (keyB [16, 23, r2, r3, r4, r5]) + FzF zq [16, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_23 = true := by decide +kernel
  simp only [chkB16_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 24, r2, r3, r4, r5]) - hH (keyL [16, 24, r2, r3, r4, r5]) +
      hV (keyT [16, 24, r2, r3, r4, r5]) - hV (keyB [16, 24, r2, r3, r4, r5]) + FzF zq [16, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_24 :
    ∀ r2, r2 < 64 → allowed (code3 16 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 24, r2, r3, r4, r5]) - hH (keyL [16, 24, r2, r3, r4, r5]) +
      hV (keyT [16, 24, r2, r3, r4, r5]) - hV (keyB [16, 24, r2, r3, r4, r5]) + FzF zq [16, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_24 = true := by decide +kernel
  simp only [chkB16_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 25, r2, r3, r4, r5]) - hH (keyL [16, 25, r2, r3, r4, r5]) +
      hV (keyT [16, 25, r2, r3, r4, r5]) - hV (keyB [16, 25, r2, r3, r4, r5]) + FzF zq [16, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_25 :
    ∀ r2, r2 < 64 → allowed (code3 16 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 25, r2, r3, r4, r5]) - hH (keyL [16, 25, r2, r3, r4, r5]) +
      hV (keyT [16, 25, r2, r3, r4, r5]) - hV (keyB [16, 25, r2, r3, r4, r5]) + FzF zq [16, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_25 = true := by decide +kernel
  simp only [chkB16_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 26, r2, r3, r4, r5]) - hH (keyL [16, 26, r2, r3, r4, r5]) +
      hV (keyT [16, 26, r2, r3, r4, r5]) - hV (keyB [16, 26, r2, r3, r4, r5]) + FzF zq [16, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_26 :
    ∀ r2, r2 < 64 → allowed (code3 16 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 26, r2, r3, r4, r5]) - hH (keyL [16, 26, r2, r3, r4, r5]) +
      hV (keyT [16, 26, r2, r3, r4, r5]) - hV (keyB [16, 26, r2, r3, r4, r5]) + FzF zq [16, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_26 = true := by decide +kernel
  simp only [chkB16_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 27, r2, r3, r4, r5]) - hH (keyL [16, 27, r2, r3, r4, r5]) +
      hV (keyT [16, 27, r2, r3, r4, r5]) - hV (keyB [16, 27, r2, r3, r4, r5]) + FzF zq [16, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_27 :
    ∀ r2, r2 < 64 → allowed (code3 16 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 27, r2, r3, r4, r5]) - hH (keyL [16, 27, r2, r3, r4, r5]) +
      hV (keyT [16, 27, r2, r3, r4, r5]) - hV (keyB [16, 27, r2, r3, r4, r5]) + FzF zq [16, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_27 = true := by decide +kernel
  simp only [chkB16_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 28, r2, r3, r4, r5]) - hH (keyL [16, 28, r2, r3, r4, r5]) +
      hV (keyT [16, 28, r2, r3, r4, r5]) - hV (keyB [16, 28, r2, r3, r4, r5]) + FzF zq [16, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_28 :
    ∀ r2, r2 < 64 → allowed (code3 16 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 28, r2, r3, r4, r5]) - hH (keyL [16, 28, r2, r3, r4, r5]) +
      hV (keyT [16, 28, r2, r3, r4, r5]) - hV (keyB [16, 28, r2, r3, r4, r5]) + FzF zq [16, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_28 = true := by decide +kernel
  simp only [chkB16_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 29, r2, r3, r4, r5]) - hH (keyL [16, 29, r2, r3, r4, r5]) +
      hV (keyT [16, 29, r2, r3, r4, r5]) - hV (keyB [16, 29, r2, r3, r4, r5]) + FzF zq [16, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_29 :
    ∀ r2, r2 < 64 → allowed (code3 16 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 29, r2, r3, r4, r5]) - hH (keyL [16, 29, r2, r3, r4, r5]) +
      hV (keyT [16, 29, r2, r3, r4, r5]) - hV (keyB [16, 29, r2, r3, r4, r5]) + FzF zq [16, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_29 = true := by decide +kernel
  simp only [chkB16_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 30, r2, r3, r4, r5]) - hH (keyL [16, 30, r2, r3, r4, r5]) +
      hV (keyT [16, 30, r2, r3, r4, r5]) - hV (keyB [16, 30, r2, r3, r4, r5]) + FzF zq [16, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_30 :
    ∀ r2, r2 < 64 → allowed (code3 16 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 30, r2, r3, r4, r5]) - hH (keyL [16, 30, r2, r3, r4, r5]) +
      hV (keyT [16, 30, r2, r3, r4, r5]) - hV (keyB [16, 30, r2, r3, r4, r5]) + FzF zq [16, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_30 = true := by decide +kernel
  simp only [chkB16_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 31, r2, r3, r4, r5]) - hH (keyL [16, 31, r2, r3, r4, r5]) +
      hV (keyT [16, 31, r2, r3, r4, r5]) - hV (keyB [16, 31, r2, r3, r4, r5]) + FzF zq [16, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_31 :
    ∀ r2, r2 < 64 → allowed (code3 16 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 31, r2, r3, r4, r5]) - hH (keyL [16, 31, r2, r3, r4, r5]) +
      hV (keyT [16, 31, r2, r3, r4, r5]) - hV (keyB [16, 31, r2, r3, r4, r5]) + FzF zq [16, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_31 = true := by decide +kernel
  simp only [chkB16_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 32, r2, r3, r4, r5]) - hH (keyL [16, 32, r2, r3, r4, r5]) +
      hV (keyT [16, 32, r2, r3, r4, r5]) - hV (keyB [16, 32, r2, r3, r4, r5]) + FzF zq [16, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_32 :
    ∀ r2, r2 < 64 → allowed (code3 16 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 32, r2, r3, r4, r5]) - hH (keyL [16, 32, r2, r3, r4, r5]) +
      hV (keyT [16, 32, r2, r3, r4, r5]) - hV (keyB [16, 32, r2, r3, r4, r5]) + FzF zq [16, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_32 = true := by decide +kernel
  simp only [chkB16_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 33, r2, r3, r4, r5]) - hH (keyL [16, 33, r2, r3, r4, r5]) +
      hV (keyT [16, 33, r2, r3, r4, r5]) - hV (keyB [16, 33, r2, r3, r4, r5]) + FzF zq [16, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_33 :
    ∀ r2, r2 < 64 → allowed (code3 16 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 33, r2, r3, r4, r5]) - hH (keyL [16, 33, r2, r3, r4, r5]) +
      hV (keyT [16, 33, r2, r3, r4, r5]) - hV (keyB [16, 33, r2, r3, r4, r5]) + FzF zq [16, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_33 = true := by decide +kernel
  simp only [chkB16_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 34, r2, r3, r4, r5]) - hH (keyL [16, 34, r2, r3, r4, r5]) +
      hV (keyT [16, 34, r2, r3, r4, r5]) - hV (keyB [16, 34, r2, r3, r4, r5]) + FzF zq [16, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_34 :
    ∀ r2, r2 < 64 → allowed (code3 16 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 34, r2, r3, r4, r5]) - hH (keyL [16, 34, r2, r3, r4, r5]) +
      hV (keyT [16, 34, r2, r3, r4, r5]) - hV (keyB [16, 34, r2, r3, r4, r5]) + FzF zq [16, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_34 = true := by decide +kernel
  simp only [chkB16_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 35, r2, r3, r4, r5]) - hH (keyL [16, 35, r2, r3, r4, r5]) +
      hV (keyT [16, 35, r2, r3, r4, r5]) - hV (keyB [16, 35, r2, r3, r4, r5]) + FzF zq [16, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_35 :
    ∀ r2, r2 < 64 → allowed (code3 16 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 35, r2, r3, r4, r5]) - hH (keyL [16, 35, r2, r3, r4, r5]) +
      hV (keyT [16, 35, r2, r3, r4, r5]) - hV (keyB [16, 35, r2, r3, r4, r5]) + FzF zq [16, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_35 = true := by decide +kernel
  simp only [chkB16_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 36, r2, r3, r4, r5]) - hH (keyL [16, 36, r2, r3, r4, r5]) +
      hV (keyT [16, 36, r2, r3, r4, r5]) - hV (keyB [16, 36, r2, r3, r4, r5]) + FzF zq [16, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_36 :
    ∀ r2, r2 < 64 → allowed (code3 16 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 36, r2, r3, r4, r5]) - hH (keyL [16, 36, r2, r3, r4, r5]) +
      hV (keyT [16, 36, r2, r3, r4, r5]) - hV (keyB [16, 36, r2, r3, r4, r5]) + FzF zq [16, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_36 = true := by decide +kernel
  simp only [chkB16_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 37, r2, r3, r4, r5]) - hH (keyL [16, 37, r2, r3, r4, r5]) +
      hV (keyT [16, 37, r2, r3, r4, r5]) - hV (keyB [16, 37, r2, r3, r4, r5]) + FzF zq [16, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_37 :
    ∀ r2, r2 < 64 → allowed (code3 16 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 37, r2, r3, r4, r5]) - hH (keyL [16, 37, r2, r3, r4, r5]) +
      hV (keyT [16, 37, r2, r3, r4, r5]) - hV (keyB [16, 37, r2, r3, r4, r5]) + FzF zq [16, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_37 = true := by decide +kernel
  simp only [chkB16_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 38, r2, r3, r4, r5]) - hH (keyL [16, 38, r2, r3, r4, r5]) +
      hV (keyT [16, 38, r2, r3, r4, r5]) - hV (keyB [16, 38, r2, r3, r4, r5]) + FzF zq [16, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_38 :
    ∀ r2, r2 < 64 → allowed (code3 16 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 38, r2, r3, r4, r5]) - hH (keyL [16, 38, r2, r3, r4, r5]) +
      hV (keyT [16, 38, r2, r3, r4, r5]) - hV (keyB [16, 38, r2, r3, r4, r5]) + FzF zq [16, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_38 = true := by decide +kernel
  simp only [chkB16_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 39, r2, r3, r4, r5]) - hH (keyL [16, 39, r2, r3, r4, r5]) +
      hV (keyT [16, 39, r2, r3, r4, r5]) - hV (keyB [16, 39, r2, r3, r4, r5]) + FzF zq [16, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_39 :
    ∀ r2, r2 < 64 → allowed (code3 16 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 39, r2, r3, r4, r5]) - hH (keyL [16, 39, r2, r3, r4, r5]) +
      hV (keyT [16, 39, r2, r3, r4, r5]) - hV (keyB [16, 39, r2, r3, r4, r5]) + FzF zq [16, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_39 = true := by decide +kernel
  simp only [chkB16_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 40, r2, r3, r4, r5]) - hH (keyL [16, 40, r2, r3, r4, r5]) +
      hV (keyT [16, 40, r2, r3, r4, r5]) - hV (keyB [16, 40, r2, r3, r4, r5]) + FzF zq [16, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_40 :
    ∀ r2, r2 < 64 → allowed (code3 16 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 40, r2, r3, r4, r5]) - hH (keyL [16, 40, r2, r3, r4, r5]) +
      hV (keyT [16, 40, r2, r3, r4, r5]) - hV (keyB [16, 40, r2, r3, r4, r5]) + FzF zq [16, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_40 = true := by decide +kernel
  simp only [chkB16_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 41, r2, r3, r4, r5]) - hH (keyL [16, 41, r2, r3, r4, r5]) +
      hV (keyT [16, 41, r2, r3, r4, r5]) - hV (keyB [16, 41, r2, r3, r4, r5]) + FzF zq [16, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_41 :
    ∀ r2, r2 < 64 → allowed (code3 16 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 41, r2, r3, r4, r5]) - hH (keyL [16, 41, r2, r3, r4, r5]) +
      hV (keyT [16, 41, r2, r3, r4, r5]) - hV (keyB [16, 41, r2, r3, r4, r5]) + FzF zq [16, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_41 = true := by decide +kernel
  simp only [chkB16_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 42, r2, r3, r4, r5]) - hH (keyL [16, 42, r2, r3, r4, r5]) +
      hV (keyT [16, 42, r2, r3, r4, r5]) - hV (keyB [16, 42, r2, r3, r4, r5]) + FzF zq [16, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_42 :
    ∀ r2, r2 < 64 → allowed (code3 16 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 42, r2, r3, r4, r5]) - hH (keyL [16, 42, r2, r3, r4, r5]) +
      hV (keyT [16, 42, r2, r3, r4, r5]) - hV (keyB [16, 42, r2, r3, r4, r5]) + FzF zq [16, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_42 = true := by decide +kernel
  simp only [chkB16_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 43, r2, r3, r4, r5]) - hH (keyL [16, 43, r2, r3, r4, r5]) +
      hV (keyT [16, 43, r2, r3, r4, r5]) - hV (keyB [16, 43, r2, r3, r4, r5]) + FzF zq [16, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_43 :
    ∀ r2, r2 < 64 → allowed (code3 16 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 43, r2, r3, r4, r5]) - hH (keyL [16, 43, r2, r3, r4, r5]) +
      hV (keyT [16, 43, r2, r3, r4, r5]) - hV (keyB [16, 43, r2, r3, r4, r5]) + FzF zq [16, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_43 = true := by decide +kernel
  simp only [chkB16_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 44, r2, r3, r4, r5]) - hH (keyL [16, 44, r2, r3, r4, r5]) +
      hV (keyT [16, 44, r2, r3, r4, r5]) - hV (keyB [16, 44, r2, r3, r4, r5]) + FzF zq [16, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_44 :
    ∀ r2, r2 < 64 → allowed (code3 16 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 44, r2, r3, r4, r5]) - hH (keyL [16, 44, r2, r3, r4, r5]) +
      hV (keyT [16, 44, r2, r3, r4, r5]) - hV (keyB [16, 44, r2, r3, r4, r5]) + FzF zq [16, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_44 = true := by decide +kernel
  simp only [chkB16_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 45, r2, r3, r4, r5]) - hH (keyL [16, 45, r2, r3, r4, r5]) +
      hV (keyT [16, 45, r2, r3, r4, r5]) - hV (keyB [16, 45, r2, r3, r4, r5]) + FzF zq [16, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_45 :
    ∀ r2, r2 < 64 → allowed (code3 16 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 45, r2, r3, r4, r5]) - hH (keyL [16, 45, r2, r3, r4, r5]) +
      hV (keyT [16, 45, r2, r3, r4, r5]) - hV (keyB [16, 45, r2, r3, r4, r5]) + FzF zq [16, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_45 = true := by decide +kernel
  simp only [chkB16_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 46, r2, r3, r4, r5]) - hH (keyL [16, 46, r2, r3, r4, r5]) +
      hV (keyT [16, 46, r2, r3, r4, r5]) - hV (keyB [16, 46, r2, r3, r4, r5]) + FzF zq [16, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_46 :
    ∀ r2, r2 < 64 → allowed (code3 16 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 46, r2, r3, r4, r5]) - hH (keyL [16, 46, r2, r3, r4, r5]) +
      hV (keyT [16, 46, r2, r3, r4, r5]) - hV (keyB [16, 46, r2, r3, r4, r5]) + FzF zq [16, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_46 = true := by decide +kernel
  simp only [chkB16_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 47, r2, r3, r4, r5]) - hH (keyL [16, 47, r2, r3, r4, r5]) +
      hV (keyT [16, 47, r2, r3, r4, r5]) - hV (keyB [16, 47, r2, r3, r4, r5]) + FzF zq [16, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_47 :
    ∀ r2, r2 < 64 → allowed (code3 16 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 47, r2, r3, r4, r5]) - hH (keyL [16, 47, r2, r3, r4, r5]) +
      hV (keyT [16, 47, r2, r3, r4, r5]) - hV (keyB [16, 47, r2, r3, r4, r5]) + FzF zq [16, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_47 = true := by decide +kernel
  simp only [chkB16_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 48, r2, r3, r4, r5]) - hH (keyL [16, 48, r2, r3, r4, r5]) +
      hV (keyT [16, 48, r2, r3, r4, r5]) - hV (keyB [16, 48, r2, r3, r4, r5]) + FzF zq [16, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_48 :
    ∀ r2, r2 < 64 → allowed (code3 16 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 48, r2, r3, r4, r5]) - hH (keyL [16, 48, r2, r3, r4, r5]) +
      hV (keyT [16, 48, r2, r3, r4, r5]) - hV (keyB [16, 48, r2, r3, r4, r5]) + FzF zq [16, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_48 = true := by decide +kernel
  simp only [chkB16_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 49, r2, r3, r4, r5]) - hH (keyL [16, 49, r2, r3, r4, r5]) +
      hV (keyT [16, 49, r2, r3, r4, r5]) - hV (keyB [16, 49, r2, r3, r4, r5]) + FzF zq [16, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_49 :
    ∀ r2, r2 < 64 → allowed (code3 16 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 49, r2, r3, r4, r5]) - hH (keyL [16, 49, r2, r3, r4, r5]) +
      hV (keyT [16, 49, r2, r3, r4, r5]) - hV (keyB [16, 49, r2, r3, r4, r5]) + FzF zq [16, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_49 = true := by decide +kernel
  simp only [chkB16_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 50, r2, r3, r4, r5]) - hH (keyL [16, 50, r2, r3, r4, r5]) +
      hV (keyT [16, 50, r2, r3, r4, r5]) - hV (keyB [16, 50, r2, r3, r4, r5]) + FzF zq [16, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_50 :
    ∀ r2, r2 < 64 → allowed (code3 16 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 50, r2, r3, r4, r5]) - hH (keyL [16, 50, r2, r3, r4, r5]) +
      hV (keyT [16, 50, r2, r3, r4, r5]) - hV (keyB [16, 50, r2, r3, r4, r5]) + FzF zq [16, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_50 = true := by decide +kernel
  simp only [chkB16_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 51, r2, r3, r4, r5]) - hH (keyL [16, 51, r2, r3, r4, r5]) +
      hV (keyT [16, 51, r2, r3, r4, r5]) - hV (keyB [16, 51, r2, r3, r4, r5]) + FzF zq [16, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_51 :
    ∀ r2, r2 < 64 → allowed (code3 16 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 51, r2, r3, r4, r5]) - hH (keyL [16, 51, r2, r3, r4, r5]) +
      hV (keyT [16, 51, r2, r3, r4, r5]) - hV (keyB [16, 51, r2, r3, r4, r5]) + FzF zq [16, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_51 = true := by decide +kernel
  simp only [chkB16_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 52, r2, r3, r4, r5]) - hH (keyL [16, 52, r2, r3, r4, r5]) +
      hV (keyT [16, 52, r2, r3, r4, r5]) - hV (keyB [16, 52, r2, r3, r4, r5]) + FzF zq [16, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_52 :
    ∀ r2, r2 < 64 → allowed (code3 16 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 52, r2, r3, r4, r5]) - hH (keyL [16, 52, r2, r3, r4, r5]) +
      hV (keyT [16, 52, r2, r3, r4, r5]) - hV (keyB [16, 52, r2, r3, r4, r5]) + FzF zq [16, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_52 = true := by decide +kernel
  simp only [chkB16_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 53, r2, r3, r4, r5]) - hH (keyL [16, 53, r2, r3, r4, r5]) +
      hV (keyT [16, 53, r2, r3, r4, r5]) - hV (keyB [16, 53, r2, r3, r4, r5]) + FzF zq [16, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_53 :
    ∀ r2, r2 < 64 → allowed (code3 16 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 53, r2, r3, r4, r5]) - hH (keyL [16, 53, r2, r3, r4, r5]) +
      hV (keyT [16, 53, r2, r3, r4, r5]) - hV (keyB [16, 53, r2, r3, r4, r5]) + FzF zq [16, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_53 = true := by decide +kernel
  simp only [chkB16_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 54, r2, r3, r4, r5]) - hH (keyL [16, 54, r2, r3, r4, r5]) +
      hV (keyT [16, 54, r2, r3, r4, r5]) - hV (keyB [16, 54, r2, r3, r4, r5]) + FzF zq [16, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_54 :
    ∀ r2, r2 < 64 → allowed (code3 16 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 54, r2, r3, r4, r5]) - hH (keyL [16, 54, r2, r3, r4, r5]) +
      hV (keyT [16, 54, r2, r3, r4, r5]) - hV (keyB [16, 54, r2, r3, r4, r5]) + FzF zq [16, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_54 = true := by decide +kernel
  simp only [chkB16_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 55, r2, r3, r4, r5]) - hH (keyL [16, 55, r2, r3, r4, r5]) +
      hV (keyT [16, 55, r2, r3, r4, r5]) - hV (keyB [16, 55, r2, r3, r4, r5]) + FzF zq [16, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_55 :
    ∀ r2, r2 < 64 → allowed (code3 16 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 55, r2, r3, r4, r5]) - hH (keyL [16, 55, r2, r3, r4, r5]) +
      hV (keyT [16, 55, r2, r3, r4, r5]) - hV (keyB [16, 55, r2, r3, r4, r5]) + FzF zq [16, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_55 = true := by decide +kernel
  simp only [chkB16_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 56, r2, r3, r4, r5]) - hH (keyL [16, 56, r2, r3, r4, r5]) +
      hV (keyT [16, 56, r2, r3, r4, r5]) - hV (keyB [16, 56, r2, r3, r4, r5]) + FzF zq [16, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_56 :
    ∀ r2, r2 < 64 → allowed (code3 16 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 56, r2, r3, r4, r5]) - hH (keyL [16, 56, r2, r3, r4, r5]) +
      hV (keyT [16, 56, r2, r3, r4, r5]) - hV (keyB [16, 56, r2, r3, r4, r5]) + FzF zq [16, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_56 = true := by decide +kernel
  simp only [chkB16_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 57, r2, r3, r4, r5]) - hH (keyL [16, 57, r2, r3, r4, r5]) +
      hV (keyT [16, 57, r2, r3, r4, r5]) - hV (keyB [16, 57, r2, r3, r4, r5]) + FzF zq [16, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_57 :
    ∀ r2, r2 < 64 → allowed (code3 16 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 57, r2, r3, r4, r5]) - hH (keyL [16, 57, r2, r3, r4, r5]) +
      hV (keyT [16, 57, r2, r3, r4, r5]) - hV (keyB [16, 57, r2, r3, r4, r5]) + FzF zq [16, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_57 = true := by decide +kernel
  simp only [chkB16_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 58, r2, r3, r4, r5]) - hH (keyL [16, 58, r2, r3, r4, r5]) +
      hV (keyT [16, 58, r2, r3, r4, r5]) - hV (keyB [16, 58, r2, r3, r4, r5]) + FzF zq [16, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_58 :
    ∀ r2, r2 < 64 → allowed (code3 16 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 58, r2, r3, r4, r5]) - hH (keyL [16, 58, r2, r3, r4, r5]) +
      hV (keyT [16, 58, r2, r3, r4, r5]) - hV (keyB [16, 58, r2, r3, r4, r5]) + FzF zq [16, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_58 = true := by decide +kernel
  simp only [chkB16_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 59, r2, r3, r4, r5]) - hH (keyL [16, 59, r2, r3, r4, r5]) +
      hV (keyT [16, 59, r2, r3, r4, r5]) - hV (keyB [16, 59, r2, r3, r4, r5]) + FzF zq [16, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_59 :
    ∀ r2, r2 < 64 → allowed (code3 16 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 59, r2, r3, r4, r5]) - hH (keyL [16, 59, r2, r3, r4, r5]) +
      hV (keyT [16, 59, r2, r3, r4, r5]) - hV (keyB [16, 59, r2, r3, r4, r5]) + FzF zq [16, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_59 = true := by decide +kernel
  simp only [chkB16_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 60, r2, r3, r4, r5]) - hH (keyL [16, 60, r2, r3, r4, r5]) +
      hV (keyT [16, 60, r2, r3, r4, r5]) - hV (keyB [16, 60, r2, r3, r4, r5]) + FzF zq [16, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_60 :
    ∀ r2, r2 < 64 → allowed (code3 16 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 60, r2, r3, r4, r5]) - hH (keyL [16, 60, r2, r3, r4, r5]) +
      hV (keyT [16, 60, r2, r3, r4, r5]) - hV (keyB [16, 60, r2, r3, r4, r5]) + FzF zq [16, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_60 = true := by decide +kernel
  simp only [chkB16_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 61, r2, r3, r4, r5]) - hH (keyL [16, 61, r2, r3, r4, r5]) +
      hV (keyT [16, 61, r2, r3, r4, r5]) - hV (keyB [16, 61, r2, r3, r4, r5]) + FzF zq [16, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_61 :
    ∀ r2, r2 < 64 → allowed (code3 16 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 61, r2, r3, r4, r5]) - hH (keyL [16, 61, r2, r3, r4, r5]) +
      hV (keyT [16, 61, r2, r3, r4, r5]) - hV (keyB [16, 61, r2, r3, r4, r5]) + FzF zq [16, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_61 = true := by decide +kernel
  simp only [chkB16_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 62, r2, r3, r4, r5]) - hH (keyL [16, 62, r2, r3, r4, r5]) +
      hV (keyT [16, 62, r2, r3, r4, r5]) - hV (keyB [16, 62, r2, r3, r4, r5]) + FzF zq [16, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_62 :
    ∀ r2, r2 < 64 → allowed (code3 16 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 62, r2, r3, r4, r5]) - hH (keyL [16, 62, r2, r3, r4, r5]) +
      hV (keyT [16, 62, r2, r3, r4, r5]) - hV (keyB [16, 62, r2, r3, r4, r5]) + FzF zq [16, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_62 = true := by decide +kernel
  simp only [chkB16_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB16_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 16 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [16, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 63, r2, r3, r4, r5]) - hH (keyL [16, 63, r2, r3, r4, r5]) +
      hV (keyT [16, 63, r2, r3, r4, r5]) - hV (keyB [16, 63, r2, r3, r4, r5]) + FzF zq [16, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk16_63 :
    ∀ r2, r2 < 64 → allowed (code3 16 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, 63, r2, r3, r4, r5]) - hH (keyL [16, 63, r2, r3, r4, r5]) +
      hV (keyT [16, 63, r2, r3, r4, r5]) - hV (keyB [16, 63, r2, r3, r4, r5]) + FzF zq [16, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB16_63 = true := by decide +kernel
  simp only [chkB16_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 16 satisfies the certificate inequality. -/
theorem chk16 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 16 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [16, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [16, r1, r2, r3, r4, r5]) - hH (keyL [16, r1, r2, r3, r4, r5]) +
      hV (keyT [16, r1, r2, r3, r4, r5]) - hV (keyB [16, r1, r2, r3, r4, r5]) + FzF zq [16, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk16_0
  · exact chk16_1
  · exact chk16_2
  · exact chk16_3
  · exact chk16_4
  · exact chk16_5
  · exact chk16_6
  · exact chk16_7
  · exact chk16_8
  · exact chk16_9
  · exact chk16_10
  · exact chk16_11
  · exact chk16_12
  · exact chk16_13
  · exact chk16_14
  · exact chk16_15
  · exact chk16_16
  · exact chk16_17
  · exact chk16_18
  · exact chk16_19
  · exact chk16_20
  · exact chk16_21
  · exact chk16_22
  · exact chk16_23
  · exact chk16_24
  · exact chk16_25
  · exact chk16_26
  · exact chk16_27
  · exact chk16_28
  · exact chk16_29
  · exact chk16_30
  · exact chk16_31
  · exact chk16_32
  · exact chk16_33
  · exact chk16_34
  · exact chk16_35
  · exact chk16_36
  · exact chk16_37
  · exact chk16_38
  · exact chk16_39
  · exact chk16_40
  · exact chk16_41
  · exact chk16_42
  · exact chk16_43
  · exact chk16_44
  · exact chk16_45
  · exact chk16_46
  · exact chk16_47
  · exact chk16_48
  · exact chk16_49
  · exact chk16_50
  · exact chk16_51
  · exact chk16_52
  · exact chk16_53
  · exact chk16_54
  · exact chk16_55
  · exact chk16_56
  · exact chk16_57
  · exact chk16_58
  · exact chk16_59
  · exact chk16_60
  · exact chk16_61
  · exact chk16_62
  · exact chk16_63

end ThinCoupled.Proto6
