import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB38_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 0, r2, r3, r4, r5]) - hH (keyL [38, 0, r2, r3, r4, r5]) +
      hV (keyT [38, 0, r2, r3, r4, r5]) - hV (keyB [38, 0, r2, r3, r4, r5]) + FzF zq [38, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_0 :
    ∀ r2, r2 < 64 → allowed (code3 38 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 0, r2, r3, r4, r5]) - hH (keyL [38, 0, r2, r3, r4, r5]) +
      hV (keyT [38, 0, r2, r3, r4, r5]) - hV (keyB [38, 0, r2, r3, r4, r5]) + FzF zq [38, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_0 = true := by decide +kernel
  simp only [chkB38_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 1, r2, r3, r4, r5]) - hH (keyL [38, 1, r2, r3, r4, r5]) +
      hV (keyT [38, 1, r2, r3, r4, r5]) - hV (keyB [38, 1, r2, r3, r4, r5]) + FzF zq [38, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_1 :
    ∀ r2, r2 < 64 → allowed (code3 38 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 1, r2, r3, r4, r5]) - hH (keyL [38, 1, r2, r3, r4, r5]) +
      hV (keyT [38, 1, r2, r3, r4, r5]) - hV (keyB [38, 1, r2, r3, r4, r5]) + FzF zq [38, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_1 = true := by decide +kernel
  simp only [chkB38_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 2, r2, r3, r4, r5]) - hH (keyL [38, 2, r2, r3, r4, r5]) +
      hV (keyT [38, 2, r2, r3, r4, r5]) - hV (keyB [38, 2, r2, r3, r4, r5]) + FzF zq [38, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_2 :
    ∀ r2, r2 < 64 → allowed (code3 38 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 2, r2, r3, r4, r5]) - hH (keyL [38, 2, r2, r3, r4, r5]) +
      hV (keyT [38, 2, r2, r3, r4, r5]) - hV (keyB [38, 2, r2, r3, r4, r5]) + FzF zq [38, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_2 = true := by decide +kernel
  simp only [chkB38_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 3, r2, r3, r4, r5]) - hH (keyL [38, 3, r2, r3, r4, r5]) +
      hV (keyT [38, 3, r2, r3, r4, r5]) - hV (keyB [38, 3, r2, r3, r4, r5]) + FzF zq [38, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_3 :
    ∀ r2, r2 < 64 → allowed (code3 38 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 3, r2, r3, r4, r5]) - hH (keyL [38, 3, r2, r3, r4, r5]) +
      hV (keyT [38, 3, r2, r3, r4, r5]) - hV (keyB [38, 3, r2, r3, r4, r5]) + FzF zq [38, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_3 = true := by decide +kernel
  simp only [chkB38_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 4, r2, r3, r4, r5]) - hH (keyL [38, 4, r2, r3, r4, r5]) +
      hV (keyT [38, 4, r2, r3, r4, r5]) - hV (keyB [38, 4, r2, r3, r4, r5]) + FzF zq [38, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_4 :
    ∀ r2, r2 < 64 → allowed (code3 38 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 4, r2, r3, r4, r5]) - hH (keyL [38, 4, r2, r3, r4, r5]) +
      hV (keyT [38, 4, r2, r3, r4, r5]) - hV (keyB [38, 4, r2, r3, r4, r5]) + FzF zq [38, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_4 = true := by decide +kernel
  simp only [chkB38_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 5, r2, r3, r4, r5]) - hH (keyL [38, 5, r2, r3, r4, r5]) +
      hV (keyT [38, 5, r2, r3, r4, r5]) - hV (keyB [38, 5, r2, r3, r4, r5]) + FzF zq [38, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_5 :
    ∀ r2, r2 < 64 → allowed (code3 38 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 5, r2, r3, r4, r5]) - hH (keyL [38, 5, r2, r3, r4, r5]) +
      hV (keyT [38, 5, r2, r3, r4, r5]) - hV (keyB [38, 5, r2, r3, r4, r5]) + FzF zq [38, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_5 = true := by decide +kernel
  simp only [chkB38_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 6, r2, r3, r4, r5]) - hH (keyL [38, 6, r2, r3, r4, r5]) +
      hV (keyT [38, 6, r2, r3, r4, r5]) - hV (keyB [38, 6, r2, r3, r4, r5]) + FzF zq [38, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_6 :
    ∀ r2, r2 < 64 → allowed (code3 38 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 6, r2, r3, r4, r5]) - hH (keyL [38, 6, r2, r3, r4, r5]) +
      hV (keyT [38, 6, r2, r3, r4, r5]) - hV (keyB [38, 6, r2, r3, r4, r5]) + FzF zq [38, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_6 = true := by decide +kernel
  simp only [chkB38_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 7, r2, r3, r4, r5]) - hH (keyL [38, 7, r2, r3, r4, r5]) +
      hV (keyT [38, 7, r2, r3, r4, r5]) - hV (keyB [38, 7, r2, r3, r4, r5]) + FzF zq [38, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_7 :
    ∀ r2, r2 < 64 → allowed (code3 38 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 7, r2, r3, r4, r5]) - hH (keyL [38, 7, r2, r3, r4, r5]) +
      hV (keyT [38, 7, r2, r3, r4, r5]) - hV (keyB [38, 7, r2, r3, r4, r5]) + FzF zq [38, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_7 = true := by decide +kernel
  simp only [chkB38_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 8, r2, r3, r4, r5]) - hH (keyL [38, 8, r2, r3, r4, r5]) +
      hV (keyT [38, 8, r2, r3, r4, r5]) - hV (keyB [38, 8, r2, r3, r4, r5]) + FzF zq [38, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_8 :
    ∀ r2, r2 < 64 → allowed (code3 38 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 8, r2, r3, r4, r5]) - hH (keyL [38, 8, r2, r3, r4, r5]) +
      hV (keyT [38, 8, r2, r3, r4, r5]) - hV (keyB [38, 8, r2, r3, r4, r5]) + FzF zq [38, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_8 = true := by decide +kernel
  simp only [chkB38_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 9, r2, r3, r4, r5]) - hH (keyL [38, 9, r2, r3, r4, r5]) +
      hV (keyT [38, 9, r2, r3, r4, r5]) - hV (keyB [38, 9, r2, r3, r4, r5]) + FzF zq [38, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_9 :
    ∀ r2, r2 < 64 → allowed (code3 38 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 9, r2, r3, r4, r5]) - hH (keyL [38, 9, r2, r3, r4, r5]) +
      hV (keyT [38, 9, r2, r3, r4, r5]) - hV (keyB [38, 9, r2, r3, r4, r5]) + FzF zq [38, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_9 = true := by decide +kernel
  simp only [chkB38_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 10, r2, r3, r4, r5]) - hH (keyL [38, 10, r2, r3, r4, r5]) +
      hV (keyT [38, 10, r2, r3, r4, r5]) - hV (keyB [38, 10, r2, r3, r4, r5]) + FzF zq [38, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_10 :
    ∀ r2, r2 < 64 → allowed (code3 38 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 10, r2, r3, r4, r5]) - hH (keyL [38, 10, r2, r3, r4, r5]) +
      hV (keyT [38, 10, r2, r3, r4, r5]) - hV (keyB [38, 10, r2, r3, r4, r5]) + FzF zq [38, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_10 = true := by decide +kernel
  simp only [chkB38_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 11, r2, r3, r4, r5]) - hH (keyL [38, 11, r2, r3, r4, r5]) +
      hV (keyT [38, 11, r2, r3, r4, r5]) - hV (keyB [38, 11, r2, r3, r4, r5]) + FzF zq [38, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_11 :
    ∀ r2, r2 < 64 → allowed (code3 38 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 11, r2, r3, r4, r5]) - hH (keyL [38, 11, r2, r3, r4, r5]) +
      hV (keyT [38, 11, r2, r3, r4, r5]) - hV (keyB [38, 11, r2, r3, r4, r5]) + FzF zq [38, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_11 = true := by decide +kernel
  simp only [chkB38_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 12, r2, r3, r4, r5]) - hH (keyL [38, 12, r2, r3, r4, r5]) +
      hV (keyT [38, 12, r2, r3, r4, r5]) - hV (keyB [38, 12, r2, r3, r4, r5]) + FzF zq [38, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_12 :
    ∀ r2, r2 < 64 → allowed (code3 38 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 12, r2, r3, r4, r5]) - hH (keyL [38, 12, r2, r3, r4, r5]) +
      hV (keyT [38, 12, r2, r3, r4, r5]) - hV (keyB [38, 12, r2, r3, r4, r5]) + FzF zq [38, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_12 = true := by decide +kernel
  simp only [chkB38_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 13, r2, r3, r4, r5]) - hH (keyL [38, 13, r2, r3, r4, r5]) +
      hV (keyT [38, 13, r2, r3, r4, r5]) - hV (keyB [38, 13, r2, r3, r4, r5]) + FzF zq [38, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_13 :
    ∀ r2, r2 < 64 → allowed (code3 38 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 13, r2, r3, r4, r5]) - hH (keyL [38, 13, r2, r3, r4, r5]) +
      hV (keyT [38, 13, r2, r3, r4, r5]) - hV (keyB [38, 13, r2, r3, r4, r5]) + FzF zq [38, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_13 = true := by decide +kernel
  simp only [chkB38_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 14, r2, r3, r4, r5]) - hH (keyL [38, 14, r2, r3, r4, r5]) +
      hV (keyT [38, 14, r2, r3, r4, r5]) - hV (keyB [38, 14, r2, r3, r4, r5]) + FzF zq [38, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_14 :
    ∀ r2, r2 < 64 → allowed (code3 38 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 14, r2, r3, r4, r5]) - hH (keyL [38, 14, r2, r3, r4, r5]) +
      hV (keyT [38, 14, r2, r3, r4, r5]) - hV (keyB [38, 14, r2, r3, r4, r5]) + FzF zq [38, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_14 = true := by decide +kernel
  simp only [chkB38_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 15, r2, r3, r4, r5]) - hH (keyL [38, 15, r2, r3, r4, r5]) +
      hV (keyT [38, 15, r2, r3, r4, r5]) - hV (keyB [38, 15, r2, r3, r4, r5]) + FzF zq [38, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_15 :
    ∀ r2, r2 < 64 → allowed (code3 38 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 15, r2, r3, r4, r5]) - hH (keyL [38, 15, r2, r3, r4, r5]) +
      hV (keyT [38, 15, r2, r3, r4, r5]) - hV (keyB [38, 15, r2, r3, r4, r5]) + FzF zq [38, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_15 = true := by decide +kernel
  simp only [chkB38_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 16, r2, r3, r4, r5]) - hH (keyL [38, 16, r2, r3, r4, r5]) +
      hV (keyT [38, 16, r2, r3, r4, r5]) - hV (keyB [38, 16, r2, r3, r4, r5]) + FzF zq [38, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_16 :
    ∀ r2, r2 < 64 → allowed (code3 38 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 16, r2, r3, r4, r5]) - hH (keyL [38, 16, r2, r3, r4, r5]) +
      hV (keyT [38, 16, r2, r3, r4, r5]) - hV (keyB [38, 16, r2, r3, r4, r5]) + FzF zq [38, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_16 = true := by decide +kernel
  simp only [chkB38_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 17, r2, r3, r4, r5]) - hH (keyL [38, 17, r2, r3, r4, r5]) +
      hV (keyT [38, 17, r2, r3, r4, r5]) - hV (keyB [38, 17, r2, r3, r4, r5]) + FzF zq [38, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_17 :
    ∀ r2, r2 < 64 → allowed (code3 38 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 17, r2, r3, r4, r5]) - hH (keyL [38, 17, r2, r3, r4, r5]) +
      hV (keyT [38, 17, r2, r3, r4, r5]) - hV (keyB [38, 17, r2, r3, r4, r5]) + FzF zq [38, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_17 = true := by decide +kernel
  simp only [chkB38_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 18, r2, r3, r4, r5]) - hH (keyL [38, 18, r2, r3, r4, r5]) +
      hV (keyT [38, 18, r2, r3, r4, r5]) - hV (keyB [38, 18, r2, r3, r4, r5]) + FzF zq [38, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_18 :
    ∀ r2, r2 < 64 → allowed (code3 38 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 18, r2, r3, r4, r5]) - hH (keyL [38, 18, r2, r3, r4, r5]) +
      hV (keyT [38, 18, r2, r3, r4, r5]) - hV (keyB [38, 18, r2, r3, r4, r5]) + FzF zq [38, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_18 = true := by decide +kernel
  simp only [chkB38_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 19, r2, r3, r4, r5]) - hH (keyL [38, 19, r2, r3, r4, r5]) +
      hV (keyT [38, 19, r2, r3, r4, r5]) - hV (keyB [38, 19, r2, r3, r4, r5]) + FzF zq [38, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_19 :
    ∀ r2, r2 < 64 → allowed (code3 38 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 19, r2, r3, r4, r5]) - hH (keyL [38, 19, r2, r3, r4, r5]) +
      hV (keyT [38, 19, r2, r3, r4, r5]) - hV (keyB [38, 19, r2, r3, r4, r5]) + FzF zq [38, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_19 = true := by decide +kernel
  simp only [chkB38_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 20, r2, r3, r4, r5]) - hH (keyL [38, 20, r2, r3, r4, r5]) +
      hV (keyT [38, 20, r2, r3, r4, r5]) - hV (keyB [38, 20, r2, r3, r4, r5]) + FzF zq [38, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_20 :
    ∀ r2, r2 < 64 → allowed (code3 38 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 20, r2, r3, r4, r5]) - hH (keyL [38, 20, r2, r3, r4, r5]) +
      hV (keyT [38, 20, r2, r3, r4, r5]) - hV (keyB [38, 20, r2, r3, r4, r5]) + FzF zq [38, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_20 = true := by decide +kernel
  simp only [chkB38_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 21, r2, r3, r4, r5]) - hH (keyL [38, 21, r2, r3, r4, r5]) +
      hV (keyT [38, 21, r2, r3, r4, r5]) - hV (keyB [38, 21, r2, r3, r4, r5]) + FzF zq [38, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_21 :
    ∀ r2, r2 < 64 → allowed (code3 38 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 21, r2, r3, r4, r5]) - hH (keyL [38, 21, r2, r3, r4, r5]) +
      hV (keyT [38, 21, r2, r3, r4, r5]) - hV (keyB [38, 21, r2, r3, r4, r5]) + FzF zq [38, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_21 = true := by decide +kernel
  simp only [chkB38_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 22, r2, r3, r4, r5]) - hH (keyL [38, 22, r2, r3, r4, r5]) +
      hV (keyT [38, 22, r2, r3, r4, r5]) - hV (keyB [38, 22, r2, r3, r4, r5]) + FzF zq [38, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_22 :
    ∀ r2, r2 < 64 → allowed (code3 38 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 22, r2, r3, r4, r5]) - hH (keyL [38, 22, r2, r3, r4, r5]) +
      hV (keyT [38, 22, r2, r3, r4, r5]) - hV (keyB [38, 22, r2, r3, r4, r5]) + FzF zq [38, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_22 = true := by decide +kernel
  simp only [chkB38_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 23, r2, r3, r4, r5]) - hH (keyL [38, 23, r2, r3, r4, r5]) +
      hV (keyT [38, 23, r2, r3, r4, r5]) - hV (keyB [38, 23, r2, r3, r4, r5]) + FzF zq [38, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_23 :
    ∀ r2, r2 < 64 → allowed (code3 38 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 23, r2, r3, r4, r5]) - hH (keyL [38, 23, r2, r3, r4, r5]) +
      hV (keyT [38, 23, r2, r3, r4, r5]) - hV (keyB [38, 23, r2, r3, r4, r5]) + FzF zq [38, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_23 = true := by decide +kernel
  simp only [chkB38_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 24, r2, r3, r4, r5]) - hH (keyL [38, 24, r2, r3, r4, r5]) +
      hV (keyT [38, 24, r2, r3, r4, r5]) - hV (keyB [38, 24, r2, r3, r4, r5]) + FzF zq [38, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_24 :
    ∀ r2, r2 < 64 → allowed (code3 38 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 24, r2, r3, r4, r5]) - hH (keyL [38, 24, r2, r3, r4, r5]) +
      hV (keyT [38, 24, r2, r3, r4, r5]) - hV (keyB [38, 24, r2, r3, r4, r5]) + FzF zq [38, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_24 = true := by decide +kernel
  simp only [chkB38_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 25, r2, r3, r4, r5]) - hH (keyL [38, 25, r2, r3, r4, r5]) +
      hV (keyT [38, 25, r2, r3, r4, r5]) - hV (keyB [38, 25, r2, r3, r4, r5]) + FzF zq [38, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_25 :
    ∀ r2, r2 < 64 → allowed (code3 38 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 25, r2, r3, r4, r5]) - hH (keyL [38, 25, r2, r3, r4, r5]) +
      hV (keyT [38, 25, r2, r3, r4, r5]) - hV (keyB [38, 25, r2, r3, r4, r5]) + FzF zq [38, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_25 = true := by decide +kernel
  simp only [chkB38_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 26, r2, r3, r4, r5]) - hH (keyL [38, 26, r2, r3, r4, r5]) +
      hV (keyT [38, 26, r2, r3, r4, r5]) - hV (keyB [38, 26, r2, r3, r4, r5]) + FzF zq [38, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_26 :
    ∀ r2, r2 < 64 → allowed (code3 38 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 26, r2, r3, r4, r5]) - hH (keyL [38, 26, r2, r3, r4, r5]) +
      hV (keyT [38, 26, r2, r3, r4, r5]) - hV (keyB [38, 26, r2, r3, r4, r5]) + FzF zq [38, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_26 = true := by decide +kernel
  simp only [chkB38_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 27, r2, r3, r4, r5]) - hH (keyL [38, 27, r2, r3, r4, r5]) +
      hV (keyT [38, 27, r2, r3, r4, r5]) - hV (keyB [38, 27, r2, r3, r4, r5]) + FzF zq [38, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_27 :
    ∀ r2, r2 < 64 → allowed (code3 38 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 27, r2, r3, r4, r5]) - hH (keyL [38, 27, r2, r3, r4, r5]) +
      hV (keyT [38, 27, r2, r3, r4, r5]) - hV (keyB [38, 27, r2, r3, r4, r5]) + FzF zq [38, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_27 = true := by decide +kernel
  simp only [chkB38_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 28, r2, r3, r4, r5]) - hH (keyL [38, 28, r2, r3, r4, r5]) +
      hV (keyT [38, 28, r2, r3, r4, r5]) - hV (keyB [38, 28, r2, r3, r4, r5]) + FzF zq [38, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_28 :
    ∀ r2, r2 < 64 → allowed (code3 38 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 28, r2, r3, r4, r5]) - hH (keyL [38, 28, r2, r3, r4, r5]) +
      hV (keyT [38, 28, r2, r3, r4, r5]) - hV (keyB [38, 28, r2, r3, r4, r5]) + FzF zq [38, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_28 = true := by decide +kernel
  simp only [chkB38_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 29, r2, r3, r4, r5]) - hH (keyL [38, 29, r2, r3, r4, r5]) +
      hV (keyT [38, 29, r2, r3, r4, r5]) - hV (keyB [38, 29, r2, r3, r4, r5]) + FzF zq [38, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_29 :
    ∀ r2, r2 < 64 → allowed (code3 38 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 29, r2, r3, r4, r5]) - hH (keyL [38, 29, r2, r3, r4, r5]) +
      hV (keyT [38, 29, r2, r3, r4, r5]) - hV (keyB [38, 29, r2, r3, r4, r5]) + FzF zq [38, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_29 = true := by decide +kernel
  simp only [chkB38_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 30, r2, r3, r4, r5]) - hH (keyL [38, 30, r2, r3, r4, r5]) +
      hV (keyT [38, 30, r2, r3, r4, r5]) - hV (keyB [38, 30, r2, r3, r4, r5]) + FzF zq [38, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_30 :
    ∀ r2, r2 < 64 → allowed (code3 38 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 30, r2, r3, r4, r5]) - hH (keyL [38, 30, r2, r3, r4, r5]) +
      hV (keyT [38, 30, r2, r3, r4, r5]) - hV (keyB [38, 30, r2, r3, r4, r5]) + FzF zq [38, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_30 = true := by decide +kernel
  simp only [chkB38_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 31, r2, r3, r4, r5]) - hH (keyL [38, 31, r2, r3, r4, r5]) +
      hV (keyT [38, 31, r2, r3, r4, r5]) - hV (keyB [38, 31, r2, r3, r4, r5]) + FzF zq [38, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_31 :
    ∀ r2, r2 < 64 → allowed (code3 38 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 31, r2, r3, r4, r5]) - hH (keyL [38, 31, r2, r3, r4, r5]) +
      hV (keyT [38, 31, r2, r3, r4, r5]) - hV (keyB [38, 31, r2, r3, r4, r5]) + FzF zq [38, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_31 = true := by decide +kernel
  simp only [chkB38_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 32, r2, r3, r4, r5]) - hH (keyL [38, 32, r2, r3, r4, r5]) +
      hV (keyT [38, 32, r2, r3, r4, r5]) - hV (keyB [38, 32, r2, r3, r4, r5]) + FzF zq [38, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_32 :
    ∀ r2, r2 < 64 → allowed (code3 38 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 32, r2, r3, r4, r5]) - hH (keyL [38, 32, r2, r3, r4, r5]) +
      hV (keyT [38, 32, r2, r3, r4, r5]) - hV (keyB [38, 32, r2, r3, r4, r5]) + FzF zq [38, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_32 = true := by decide +kernel
  simp only [chkB38_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 33, r2, r3, r4, r5]) - hH (keyL [38, 33, r2, r3, r4, r5]) +
      hV (keyT [38, 33, r2, r3, r4, r5]) - hV (keyB [38, 33, r2, r3, r4, r5]) + FzF zq [38, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_33 :
    ∀ r2, r2 < 64 → allowed (code3 38 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 33, r2, r3, r4, r5]) - hH (keyL [38, 33, r2, r3, r4, r5]) +
      hV (keyT [38, 33, r2, r3, r4, r5]) - hV (keyB [38, 33, r2, r3, r4, r5]) + FzF zq [38, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_33 = true := by decide +kernel
  simp only [chkB38_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 34, r2, r3, r4, r5]) - hH (keyL [38, 34, r2, r3, r4, r5]) +
      hV (keyT [38, 34, r2, r3, r4, r5]) - hV (keyB [38, 34, r2, r3, r4, r5]) + FzF zq [38, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_34 :
    ∀ r2, r2 < 64 → allowed (code3 38 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 34, r2, r3, r4, r5]) - hH (keyL [38, 34, r2, r3, r4, r5]) +
      hV (keyT [38, 34, r2, r3, r4, r5]) - hV (keyB [38, 34, r2, r3, r4, r5]) + FzF zq [38, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_34 = true := by decide +kernel
  simp only [chkB38_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 35, r2, r3, r4, r5]) - hH (keyL [38, 35, r2, r3, r4, r5]) +
      hV (keyT [38, 35, r2, r3, r4, r5]) - hV (keyB [38, 35, r2, r3, r4, r5]) + FzF zq [38, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_35 :
    ∀ r2, r2 < 64 → allowed (code3 38 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 35, r2, r3, r4, r5]) - hH (keyL [38, 35, r2, r3, r4, r5]) +
      hV (keyT [38, 35, r2, r3, r4, r5]) - hV (keyB [38, 35, r2, r3, r4, r5]) + FzF zq [38, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_35 = true := by decide +kernel
  simp only [chkB38_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 36, r2, r3, r4, r5]) - hH (keyL [38, 36, r2, r3, r4, r5]) +
      hV (keyT [38, 36, r2, r3, r4, r5]) - hV (keyB [38, 36, r2, r3, r4, r5]) + FzF zq [38, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_36 :
    ∀ r2, r2 < 64 → allowed (code3 38 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 36, r2, r3, r4, r5]) - hH (keyL [38, 36, r2, r3, r4, r5]) +
      hV (keyT [38, 36, r2, r3, r4, r5]) - hV (keyB [38, 36, r2, r3, r4, r5]) + FzF zq [38, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_36 = true := by decide +kernel
  simp only [chkB38_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 37, r2, r3, r4, r5]) - hH (keyL [38, 37, r2, r3, r4, r5]) +
      hV (keyT [38, 37, r2, r3, r4, r5]) - hV (keyB [38, 37, r2, r3, r4, r5]) + FzF zq [38, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_37 :
    ∀ r2, r2 < 64 → allowed (code3 38 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 37, r2, r3, r4, r5]) - hH (keyL [38, 37, r2, r3, r4, r5]) +
      hV (keyT [38, 37, r2, r3, r4, r5]) - hV (keyB [38, 37, r2, r3, r4, r5]) + FzF zq [38, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_37 = true := by decide +kernel
  simp only [chkB38_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 38, r2, r3, r4, r5]) - hH (keyL [38, 38, r2, r3, r4, r5]) +
      hV (keyT [38, 38, r2, r3, r4, r5]) - hV (keyB [38, 38, r2, r3, r4, r5]) + FzF zq [38, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_38 :
    ∀ r2, r2 < 64 → allowed (code3 38 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 38, r2, r3, r4, r5]) - hH (keyL [38, 38, r2, r3, r4, r5]) +
      hV (keyT [38, 38, r2, r3, r4, r5]) - hV (keyB [38, 38, r2, r3, r4, r5]) + FzF zq [38, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_38 = true := by decide +kernel
  simp only [chkB38_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 39, r2, r3, r4, r5]) - hH (keyL [38, 39, r2, r3, r4, r5]) +
      hV (keyT [38, 39, r2, r3, r4, r5]) - hV (keyB [38, 39, r2, r3, r4, r5]) + FzF zq [38, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_39 :
    ∀ r2, r2 < 64 → allowed (code3 38 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 39, r2, r3, r4, r5]) - hH (keyL [38, 39, r2, r3, r4, r5]) +
      hV (keyT [38, 39, r2, r3, r4, r5]) - hV (keyB [38, 39, r2, r3, r4, r5]) + FzF zq [38, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_39 = true := by decide +kernel
  simp only [chkB38_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 40, r2, r3, r4, r5]) - hH (keyL [38, 40, r2, r3, r4, r5]) +
      hV (keyT [38, 40, r2, r3, r4, r5]) - hV (keyB [38, 40, r2, r3, r4, r5]) + FzF zq [38, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_40 :
    ∀ r2, r2 < 64 → allowed (code3 38 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 40, r2, r3, r4, r5]) - hH (keyL [38, 40, r2, r3, r4, r5]) +
      hV (keyT [38, 40, r2, r3, r4, r5]) - hV (keyB [38, 40, r2, r3, r4, r5]) + FzF zq [38, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_40 = true := by decide +kernel
  simp only [chkB38_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 41, r2, r3, r4, r5]) - hH (keyL [38, 41, r2, r3, r4, r5]) +
      hV (keyT [38, 41, r2, r3, r4, r5]) - hV (keyB [38, 41, r2, r3, r4, r5]) + FzF zq [38, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_41 :
    ∀ r2, r2 < 64 → allowed (code3 38 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 41, r2, r3, r4, r5]) - hH (keyL [38, 41, r2, r3, r4, r5]) +
      hV (keyT [38, 41, r2, r3, r4, r5]) - hV (keyB [38, 41, r2, r3, r4, r5]) + FzF zq [38, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_41 = true := by decide +kernel
  simp only [chkB38_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 42, r2, r3, r4, r5]) - hH (keyL [38, 42, r2, r3, r4, r5]) +
      hV (keyT [38, 42, r2, r3, r4, r5]) - hV (keyB [38, 42, r2, r3, r4, r5]) + FzF zq [38, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_42 :
    ∀ r2, r2 < 64 → allowed (code3 38 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 42, r2, r3, r4, r5]) - hH (keyL [38, 42, r2, r3, r4, r5]) +
      hV (keyT [38, 42, r2, r3, r4, r5]) - hV (keyB [38, 42, r2, r3, r4, r5]) + FzF zq [38, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_42 = true := by decide +kernel
  simp only [chkB38_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 43, r2, r3, r4, r5]) - hH (keyL [38, 43, r2, r3, r4, r5]) +
      hV (keyT [38, 43, r2, r3, r4, r5]) - hV (keyB [38, 43, r2, r3, r4, r5]) + FzF zq [38, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_43 :
    ∀ r2, r2 < 64 → allowed (code3 38 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 43, r2, r3, r4, r5]) - hH (keyL [38, 43, r2, r3, r4, r5]) +
      hV (keyT [38, 43, r2, r3, r4, r5]) - hV (keyB [38, 43, r2, r3, r4, r5]) + FzF zq [38, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_43 = true := by decide +kernel
  simp only [chkB38_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 44, r2, r3, r4, r5]) - hH (keyL [38, 44, r2, r3, r4, r5]) +
      hV (keyT [38, 44, r2, r3, r4, r5]) - hV (keyB [38, 44, r2, r3, r4, r5]) + FzF zq [38, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_44 :
    ∀ r2, r2 < 64 → allowed (code3 38 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 44, r2, r3, r4, r5]) - hH (keyL [38, 44, r2, r3, r4, r5]) +
      hV (keyT [38, 44, r2, r3, r4, r5]) - hV (keyB [38, 44, r2, r3, r4, r5]) + FzF zq [38, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_44 = true := by decide +kernel
  simp only [chkB38_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 45, r2, r3, r4, r5]) - hH (keyL [38, 45, r2, r3, r4, r5]) +
      hV (keyT [38, 45, r2, r3, r4, r5]) - hV (keyB [38, 45, r2, r3, r4, r5]) + FzF zq [38, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_45 :
    ∀ r2, r2 < 64 → allowed (code3 38 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 45, r2, r3, r4, r5]) - hH (keyL [38, 45, r2, r3, r4, r5]) +
      hV (keyT [38, 45, r2, r3, r4, r5]) - hV (keyB [38, 45, r2, r3, r4, r5]) + FzF zq [38, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_45 = true := by decide +kernel
  simp only [chkB38_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 46, r2, r3, r4, r5]) - hH (keyL [38, 46, r2, r3, r4, r5]) +
      hV (keyT [38, 46, r2, r3, r4, r5]) - hV (keyB [38, 46, r2, r3, r4, r5]) + FzF zq [38, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_46 :
    ∀ r2, r2 < 64 → allowed (code3 38 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 46, r2, r3, r4, r5]) - hH (keyL [38, 46, r2, r3, r4, r5]) +
      hV (keyT [38, 46, r2, r3, r4, r5]) - hV (keyB [38, 46, r2, r3, r4, r5]) + FzF zq [38, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_46 = true := by decide +kernel
  simp only [chkB38_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 47, r2, r3, r4, r5]) - hH (keyL [38, 47, r2, r3, r4, r5]) +
      hV (keyT [38, 47, r2, r3, r4, r5]) - hV (keyB [38, 47, r2, r3, r4, r5]) + FzF zq [38, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_47 :
    ∀ r2, r2 < 64 → allowed (code3 38 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 47, r2, r3, r4, r5]) - hH (keyL [38, 47, r2, r3, r4, r5]) +
      hV (keyT [38, 47, r2, r3, r4, r5]) - hV (keyB [38, 47, r2, r3, r4, r5]) + FzF zq [38, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_47 = true := by decide +kernel
  simp only [chkB38_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 48, r2, r3, r4, r5]) - hH (keyL [38, 48, r2, r3, r4, r5]) +
      hV (keyT [38, 48, r2, r3, r4, r5]) - hV (keyB [38, 48, r2, r3, r4, r5]) + FzF zq [38, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_48 :
    ∀ r2, r2 < 64 → allowed (code3 38 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 48, r2, r3, r4, r5]) - hH (keyL [38, 48, r2, r3, r4, r5]) +
      hV (keyT [38, 48, r2, r3, r4, r5]) - hV (keyB [38, 48, r2, r3, r4, r5]) + FzF zq [38, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_48 = true := by decide +kernel
  simp only [chkB38_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 49, r2, r3, r4, r5]) - hH (keyL [38, 49, r2, r3, r4, r5]) +
      hV (keyT [38, 49, r2, r3, r4, r5]) - hV (keyB [38, 49, r2, r3, r4, r5]) + FzF zq [38, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_49 :
    ∀ r2, r2 < 64 → allowed (code3 38 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 49, r2, r3, r4, r5]) - hH (keyL [38, 49, r2, r3, r4, r5]) +
      hV (keyT [38, 49, r2, r3, r4, r5]) - hV (keyB [38, 49, r2, r3, r4, r5]) + FzF zq [38, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_49 = true := by decide +kernel
  simp only [chkB38_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 50, r2, r3, r4, r5]) - hH (keyL [38, 50, r2, r3, r4, r5]) +
      hV (keyT [38, 50, r2, r3, r4, r5]) - hV (keyB [38, 50, r2, r3, r4, r5]) + FzF zq [38, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_50 :
    ∀ r2, r2 < 64 → allowed (code3 38 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 50, r2, r3, r4, r5]) - hH (keyL [38, 50, r2, r3, r4, r5]) +
      hV (keyT [38, 50, r2, r3, r4, r5]) - hV (keyB [38, 50, r2, r3, r4, r5]) + FzF zq [38, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_50 = true := by decide +kernel
  simp only [chkB38_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 51, r2, r3, r4, r5]) - hH (keyL [38, 51, r2, r3, r4, r5]) +
      hV (keyT [38, 51, r2, r3, r4, r5]) - hV (keyB [38, 51, r2, r3, r4, r5]) + FzF zq [38, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_51 :
    ∀ r2, r2 < 64 → allowed (code3 38 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 51, r2, r3, r4, r5]) - hH (keyL [38, 51, r2, r3, r4, r5]) +
      hV (keyT [38, 51, r2, r3, r4, r5]) - hV (keyB [38, 51, r2, r3, r4, r5]) + FzF zq [38, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_51 = true := by decide +kernel
  simp only [chkB38_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 52, r2, r3, r4, r5]) - hH (keyL [38, 52, r2, r3, r4, r5]) +
      hV (keyT [38, 52, r2, r3, r4, r5]) - hV (keyB [38, 52, r2, r3, r4, r5]) + FzF zq [38, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_52 :
    ∀ r2, r2 < 64 → allowed (code3 38 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 52, r2, r3, r4, r5]) - hH (keyL [38, 52, r2, r3, r4, r5]) +
      hV (keyT [38, 52, r2, r3, r4, r5]) - hV (keyB [38, 52, r2, r3, r4, r5]) + FzF zq [38, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_52 = true := by decide +kernel
  simp only [chkB38_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 53, r2, r3, r4, r5]) - hH (keyL [38, 53, r2, r3, r4, r5]) +
      hV (keyT [38, 53, r2, r3, r4, r5]) - hV (keyB [38, 53, r2, r3, r4, r5]) + FzF zq [38, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_53 :
    ∀ r2, r2 < 64 → allowed (code3 38 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 53, r2, r3, r4, r5]) - hH (keyL [38, 53, r2, r3, r4, r5]) +
      hV (keyT [38, 53, r2, r3, r4, r5]) - hV (keyB [38, 53, r2, r3, r4, r5]) + FzF zq [38, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_53 = true := by decide +kernel
  simp only [chkB38_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 54, r2, r3, r4, r5]) - hH (keyL [38, 54, r2, r3, r4, r5]) +
      hV (keyT [38, 54, r2, r3, r4, r5]) - hV (keyB [38, 54, r2, r3, r4, r5]) + FzF zq [38, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_54 :
    ∀ r2, r2 < 64 → allowed (code3 38 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 54, r2, r3, r4, r5]) - hH (keyL [38, 54, r2, r3, r4, r5]) +
      hV (keyT [38, 54, r2, r3, r4, r5]) - hV (keyB [38, 54, r2, r3, r4, r5]) + FzF zq [38, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_54 = true := by decide +kernel
  simp only [chkB38_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 55, r2, r3, r4, r5]) - hH (keyL [38, 55, r2, r3, r4, r5]) +
      hV (keyT [38, 55, r2, r3, r4, r5]) - hV (keyB [38, 55, r2, r3, r4, r5]) + FzF zq [38, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_55 :
    ∀ r2, r2 < 64 → allowed (code3 38 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 55, r2, r3, r4, r5]) - hH (keyL [38, 55, r2, r3, r4, r5]) +
      hV (keyT [38, 55, r2, r3, r4, r5]) - hV (keyB [38, 55, r2, r3, r4, r5]) + FzF zq [38, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_55 = true := by decide +kernel
  simp only [chkB38_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 56, r2, r3, r4, r5]) - hH (keyL [38, 56, r2, r3, r4, r5]) +
      hV (keyT [38, 56, r2, r3, r4, r5]) - hV (keyB [38, 56, r2, r3, r4, r5]) + FzF zq [38, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_56 :
    ∀ r2, r2 < 64 → allowed (code3 38 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 56, r2, r3, r4, r5]) - hH (keyL [38, 56, r2, r3, r4, r5]) +
      hV (keyT [38, 56, r2, r3, r4, r5]) - hV (keyB [38, 56, r2, r3, r4, r5]) + FzF zq [38, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_56 = true := by decide +kernel
  simp only [chkB38_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 57, r2, r3, r4, r5]) - hH (keyL [38, 57, r2, r3, r4, r5]) +
      hV (keyT [38, 57, r2, r3, r4, r5]) - hV (keyB [38, 57, r2, r3, r4, r5]) + FzF zq [38, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_57 :
    ∀ r2, r2 < 64 → allowed (code3 38 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 57, r2, r3, r4, r5]) - hH (keyL [38, 57, r2, r3, r4, r5]) +
      hV (keyT [38, 57, r2, r3, r4, r5]) - hV (keyB [38, 57, r2, r3, r4, r5]) + FzF zq [38, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_57 = true := by decide +kernel
  simp only [chkB38_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 58, r2, r3, r4, r5]) - hH (keyL [38, 58, r2, r3, r4, r5]) +
      hV (keyT [38, 58, r2, r3, r4, r5]) - hV (keyB [38, 58, r2, r3, r4, r5]) + FzF zq [38, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_58 :
    ∀ r2, r2 < 64 → allowed (code3 38 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 58, r2, r3, r4, r5]) - hH (keyL [38, 58, r2, r3, r4, r5]) +
      hV (keyT [38, 58, r2, r3, r4, r5]) - hV (keyB [38, 58, r2, r3, r4, r5]) + FzF zq [38, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_58 = true := by decide +kernel
  simp only [chkB38_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 59, r2, r3, r4, r5]) - hH (keyL [38, 59, r2, r3, r4, r5]) +
      hV (keyT [38, 59, r2, r3, r4, r5]) - hV (keyB [38, 59, r2, r3, r4, r5]) + FzF zq [38, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_59 :
    ∀ r2, r2 < 64 → allowed (code3 38 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 59, r2, r3, r4, r5]) - hH (keyL [38, 59, r2, r3, r4, r5]) +
      hV (keyT [38, 59, r2, r3, r4, r5]) - hV (keyB [38, 59, r2, r3, r4, r5]) + FzF zq [38, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_59 = true := by decide +kernel
  simp only [chkB38_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 60, r2, r3, r4, r5]) - hH (keyL [38, 60, r2, r3, r4, r5]) +
      hV (keyT [38, 60, r2, r3, r4, r5]) - hV (keyB [38, 60, r2, r3, r4, r5]) + FzF zq [38, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_60 :
    ∀ r2, r2 < 64 → allowed (code3 38 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 60, r2, r3, r4, r5]) - hH (keyL [38, 60, r2, r3, r4, r5]) +
      hV (keyT [38, 60, r2, r3, r4, r5]) - hV (keyB [38, 60, r2, r3, r4, r5]) + FzF zq [38, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_60 = true := by decide +kernel
  simp only [chkB38_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 61, r2, r3, r4, r5]) - hH (keyL [38, 61, r2, r3, r4, r5]) +
      hV (keyT [38, 61, r2, r3, r4, r5]) - hV (keyB [38, 61, r2, r3, r4, r5]) + FzF zq [38, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_61 :
    ∀ r2, r2 < 64 → allowed (code3 38 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 61, r2, r3, r4, r5]) - hH (keyL [38, 61, r2, r3, r4, r5]) +
      hV (keyT [38, 61, r2, r3, r4, r5]) - hV (keyB [38, 61, r2, r3, r4, r5]) + FzF zq [38, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_61 = true := by decide +kernel
  simp only [chkB38_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 62, r2, r3, r4, r5]) - hH (keyL [38, 62, r2, r3, r4, r5]) +
      hV (keyT [38, 62, r2, r3, r4, r5]) - hV (keyB [38, 62, r2, r3, r4, r5]) + FzF zq [38, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_62 :
    ∀ r2, r2 < 64 → allowed (code3 38 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 62, r2, r3, r4, r5]) - hH (keyL [38, 62, r2, r3, r4, r5]) +
      hV (keyT [38, 62, r2, r3, r4, r5]) - hV (keyB [38, 62, r2, r3, r4, r5]) + FzF zq [38, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_62 = true := by decide +kernel
  simp only [chkB38_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB38_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 38 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [38, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 63, r2, r3, r4, r5]) - hH (keyL [38, 63, r2, r3, r4, r5]) +
      hV (keyT [38, 63, r2, r3, r4, r5]) - hV (keyB [38, 63, r2, r3, r4, r5]) + FzF zq [38, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk38_63 :
    ∀ r2, r2 < 64 → allowed (code3 38 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, 63, r2, r3, r4, r5]) - hH (keyL [38, 63, r2, r3, r4, r5]) +
      hV (keyT [38, 63, r2, r3, r4, r5]) - hV (keyB [38, 63, r2, r3, r4, r5]) + FzF zq [38, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB38_63 = true := by decide +kernel
  simp only [chkB38_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 38 satisfies the certificate inequality. -/
theorem chk38 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 38 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [38, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [38, r1, r2, r3, r4, r5]) - hH (keyL [38, r1, r2, r3, r4, r5]) +
      hV (keyT [38, r1, r2, r3, r4, r5]) - hV (keyB [38, r1, r2, r3, r4, r5]) + FzF zq [38, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk38_0
  · exact chk38_1
  · exact chk38_2
  · exact chk38_3
  · exact chk38_4
  · exact chk38_5
  · exact chk38_6
  · exact chk38_7
  · exact chk38_8
  · exact chk38_9
  · exact chk38_10
  · exact chk38_11
  · exact chk38_12
  · exact chk38_13
  · exact chk38_14
  · exact chk38_15
  · exact chk38_16
  · exact chk38_17
  · exact chk38_18
  · exact chk38_19
  · exact chk38_20
  · exact chk38_21
  · exact chk38_22
  · exact chk38_23
  · exact chk38_24
  · exact chk38_25
  · exact chk38_26
  · exact chk38_27
  · exact chk38_28
  · exact chk38_29
  · exact chk38_30
  · exact chk38_31
  · exact chk38_32
  · exact chk38_33
  · exact chk38_34
  · exact chk38_35
  · exact chk38_36
  · exact chk38_37
  · exact chk38_38
  · exact chk38_39
  · exact chk38_40
  · exact chk38_41
  · exact chk38_42
  · exact chk38_43
  · exact chk38_44
  · exact chk38_45
  · exact chk38_46
  · exact chk38_47
  · exact chk38_48
  · exact chk38_49
  · exact chk38_50
  · exact chk38_51
  · exact chk38_52
  · exact chk38_53
  · exact chk38_54
  · exact chk38_55
  · exact chk38_56
  · exact chk38_57
  · exact chk38_58
  · exact chk38_59
  · exact chk38_60
  · exact chk38_61
  · exact chk38_62
  · exact chk38_63

end ThinCoupled.Proto6
