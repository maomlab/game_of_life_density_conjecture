import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB62_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 0, r2, r3, r4, r5]) - hH (keyL [62, 0, r2, r3, r4, r5]) +
      hV (keyT [62, 0, r2, r3, r4, r5]) - hV (keyB [62, 0, r2, r3, r4, r5]) + FzF zq [62, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_0 :
    ∀ r2, r2 < 64 → allowed (code3 62 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 0, r2, r3, r4, r5]) - hH (keyL [62, 0, r2, r3, r4, r5]) +
      hV (keyT [62, 0, r2, r3, r4, r5]) - hV (keyB [62, 0, r2, r3, r4, r5]) + FzF zq [62, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_0 = true := by decide +kernel
  simp only [chkB62_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 1, r2, r3, r4, r5]) - hH (keyL [62, 1, r2, r3, r4, r5]) +
      hV (keyT [62, 1, r2, r3, r4, r5]) - hV (keyB [62, 1, r2, r3, r4, r5]) + FzF zq [62, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_1 :
    ∀ r2, r2 < 64 → allowed (code3 62 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 1, r2, r3, r4, r5]) - hH (keyL [62, 1, r2, r3, r4, r5]) +
      hV (keyT [62, 1, r2, r3, r4, r5]) - hV (keyB [62, 1, r2, r3, r4, r5]) + FzF zq [62, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_1 = true := by decide +kernel
  simp only [chkB62_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 2, r2, r3, r4, r5]) - hH (keyL [62, 2, r2, r3, r4, r5]) +
      hV (keyT [62, 2, r2, r3, r4, r5]) - hV (keyB [62, 2, r2, r3, r4, r5]) + FzF zq [62, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_2 :
    ∀ r2, r2 < 64 → allowed (code3 62 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 2, r2, r3, r4, r5]) - hH (keyL [62, 2, r2, r3, r4, r5]) +
      hV (keyT [62, 2, r2, r3, r4, r5]) - hV (keyB [62, 2, r2, r3, r4, r5]) + FzF zq [62, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_2 = true := by decide +kernel
  simp only [chkB62_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 3, r2, r3, r4, r5]) - hH (keyL [62, 3, r2, r3, r4, r5]) +
      hV (keyT [62, 3, r2, r3, r4, r5]) - hV (keyB [62, 3, r2, r3, r4, r5]) + FzF zq [62, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_3 :
    ∀ r2, r2 < 64 → allowed (code3 62 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 3, r2, r3, r4, r5]) - hH (keyL [62, 3, r2, r3, r4, r5]) +
      hV (keyT [62, 3, r2, r3, r4, r5]) - hV (keyB [62, 3, r2, r3, r4, r5]) + FzF zq [62, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_3 = true := by decide +kernel
  simp only [chkB62_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 4, r2, r3, r4, r5]) - hH (keyL [62, 4, r2, r3, r4, r5]) +
      hV (keyT [62, 4, r2, r3, r4, r5]) - hV (keyB [62, 4, r2, r3, r4, r5]) + FzF zq [62, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_4 :
    ∀ r2, r2 < 64 → allowed (code3 62 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 4, r2, r3, r4, r5]) - hH (keyL [62, 4, r2, r3, r4, r5]) +
      hV (keyT [62, 4, r2, r3, r4, r5]) - hV (keyB [62, 4, r2, r3, r4, r5]) + FzF zq [62, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_4 = true := by decide +kernel
  simp only [chkB62_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 5, r2, r3, r4, r5]) - hH (keyL [62, 5, r2, r3, r4, r5]) +
      hV (keyT [62, 5, r2, r3, r4, r5]) - hV (keyB [62, 5, r2, r3, r4, r5]) + FzF zq [62, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_5 :
    ∀ r2, r2 < 64 → allowed (code3 62 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 5, r2, r3, r4, r5]) - hH (keyL [62, 5, r2, r3, r4, r5]) +
      hV (keyT [62, 5, r2, r3, r4, r5]) - hV (keyB [62, 5, r2, r3, r4, r5]) + FzF zq [62, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_5 = true := by decide +kernel
  simp only [chkB62_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 6, r2, r3, r4, r5]) - hH (keyL [62, 6, r2, r3, r4, r5]) +
      hV (keyT [62, 6, r2, r3, r4, r5]) - hV (keyB [62, 6, r2, r3, r4, r5]) + FzF zq [62, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_6 :
    ∀ r2, r2 < 64 → allowed (code3 62 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 6, r2, r3, r4, r5]) - hH (keyL [62, 6, r2, r3, r4, r5]) +
      hV (keyT [62, 6, r2, r3, r4, r5]) - hV (keyB [62, 6, r2, r3, r4, r5]) + FzF zq [62, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_6 = true := by decide +kernel
  simp only [chkB62_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 7, r2, r3, r4, r5]) - hH (keyL [62, 7, r2, r3, r4, r5]) +
      hV (keyT [62, 7, r2, r3, r4, r5]) - hV (keyB [62, 7, r2, r3, r4, r5]) + FzF zq [62, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_7 :
    ∀ r2, r2 < 64 → allowed (code3 62 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 7, r2, r3, r4, r5]) - hH (keyL [62, 7, r2, r3, r4, r5]) +
      hV (keyT [62, 7, r2, r3, r4, r5]) - hV (keyB [62, 7, r2, r3, r4, r5]) + FzF zq [62, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_7 = true := by decide +kernel
  simp only [chkB62_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 8, r2, r3, r4, r5]) - hH (keyL [62, 8, r2, r3, r4, r5]) +
      hV (keyT [62, 8, r2, r3, r4, r5]) - hV (keyB [62, 8, r2, r3, r4, r5]) + FzF zq [62, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_8 :
    ∀ r2, r2 < 64 → allowed (code3 62 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 8, r2, r3, r4, r5]) - hH (keyL [62, 8, r2, r3, r4, r5]) +
      hV (keyT [62, 8, r2, r3, r4, r5]) - hV (keyB [62, 8, r2, r3, r4, r5]) + FzF zq [62, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_8 = true := by decide +kernel
  simp only [chkB62_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 9, r2, r3, r4, r5]) - hH (keyL [62, 9, r2, r3, r4, r5]) +
      hV (keyT [62, 9, r2, r3, r4, r5]) - hV (keyB [62, 9, r2, r3, r4, r5]) + FzF zq [62, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_9 :
    ∀ r2, r2 < 64 → allowed (code3 62 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 9, r2, r3, r4, r5]) - hH (keyL [62, 9, r2, r3, r4, r5]) +
      hV (keyT [62, 9, r2, r3, r4, r5]) - hV (keyB [62, 9, r2, r3, r4, r5]) + FzF zq [62, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_9 = true := by decide +kernel
  simp only [chkB62_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 10, r2, r3, r4, r5]) - hH (keyL [62, 10, r2, r3, r4, r5]) +
      hV (keyT [62, 10, r2, r3, r4, r5]) - hV (keyB [62, 10, r2, r3, r4, r5]) + FzF zq [62, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_10 :
    ∀ r2, r2 < 64 → allowed (code3 62 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 10, r2, r3, r4, r5]) - hH (keyL [62, 10, r2, r3, r4, r5]) +
      hV (keyT [62, 10, r2, r3, r4, r5]) - hV (keyB [62, 10, r2, r3, r4, r5]) + FzF zq [62, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_10 = true := by decide +kernel
  simp only [chkB62_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 11, r2, r3, r4, r5]) - hH (keyL [62, 11, r2, r3, r4, r5]) +
      hV (keyT [62, 11, r2, r3, r4, r5]) - hV (keyB [62, 11, r2, r3, r4, r5]) + FzF zq [62, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_11 :
    ∀ r2, r2 < 64 → allowed (code3 62 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 11, r2, r3, r4, r5]) - hH (keyL [62, 11, r2, r3, r4, r5]) +
      hV (keyT [62, 11, r2, r3, r4, r5]) - hV (keyB [62, 11, r2, r3, r4, r5]) + FzF zq [62, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_11 = true := by decide +kernel
  simp only [chkB62_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 12, r2, r3, r4, r5]) - hH (keyL [62, 12, r2, r3, r4, r5]) +
      hV (keyT [62, 12, r2, r3, r4, r5]) - hV (keyB [62, 12, r2, r3, r4, r5]) + FzF zq [62, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_12 :
    ∀ r2, r2 < 64 → allowed (code3 62 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 12, r2, r3, r4, r5]) - hH (keyL [62, 12, r2, r3, r4, r5]) +
      hV (keyT [62, 12, r2, r3, r4, r5]) - hV (keyB [62, 12, r2, r3, r4, r5]) + FzF zq [62, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_12 = true := by decide +kernel
  simp only [chkB62_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 13, r2, r3, r4, r5]) - hH (keyL [62, 13, r2, r3, r4, r5]) +
      hV (keyT [62, 13, r2, r3, r4, r5]) - hV (keyB [62, 13, r2, r3, r4, r5]) + FzF zq [62, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_13 :
    ∀ r2, r2 < 64 → allowed (code3 62 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 13, r2, r3, r4, r5]) - hH (keyL [62, 13, r2, r3, r4, r5]) +
      hV (keyT [62, 13, r2, r3, r4, r5]) - hV (keyB [62, 13, r2, r3, r4, r5]) + FzF zq [62, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_13 = true := by decide +kernel
  simp only [chkB62_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 14, r2, r3, r4, r5]) - hH (keyL [62, 14, r2, r3, r4, r5]) +
      hV (keyT [62, 14, r2, r3, r4, r5]) - hV (keyB [62, 14, r2, r3, r4, r5]) + FzF zq [62, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_14 :
    ∀ r2, r2 < 64 → allowed (code3 62 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 14, r2, r3, r4, r5]) - hH (keyL [62, 14, r2, r3, r4, r5]) +
      hV (keyT [62, 14, r2, r3, r4, r5]) - hV (keyB [62, 14, r2, r3, r4, r5]) + FzF zq [62, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_14 = true := by decide +kernel
  simp only [chkB62_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 15, r2, r3, r4, r5]) - hH (keyL [62, 15, r2, r3, r4, r5]) +
      hV (keyT [62, 15, r2, r3, r4, r5]) - hV (keyB [62, 15, r2, r3, r4, r5]) + FzF zq [62, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_15 :
    ∀ r2, r2 < 64 → allowed (code3 62 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 15, r2, r3, r4, r5]) - hH (keyL [62, 15, r2, r3, r4, r5]) +
      hV (keyT [62, 15, r2, r3, r4, r5]) - hV (keyB [62, 15, r2, r3, r4, r5]) + FzF zq [62, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_15 = true := by decide +kernel
  simp only [chkB62_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 16, r2, r3, r4, r5]) - hH (keyL [62, 16, r2, r3, r4, r5]) +
      hV (keyT [62, 16, r2, r3, r4, r5]) - hV (keyB [62, 16, r2, r3, r4, r5]) + FzF zq [62, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_16 :
    ∀ r2, r2 < 64 → allowed (code3 62 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 16, r2, r3, r4, r5]) - hH (keyL [62, 16, r2, r3, r4, r5]) +
      hV (keyT [62, 16, r2, r3, r4, r5]) - hV (keyB [62, 16, r2, r3, r4, r5]) + FzF zq [62, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_16 = true := by decide +kernel
  simp only [chkB62_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 17, r2, r3, r4, r5]) - hH (keyL [62, 17, r2, r3, r4, r5]) +
      hV (keyT [62, 17, r2, r3, r4, r5]) - hV (keyB [62, 17, r2, r3, r4, r5]) + FzF zq [62, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_17 :
    ∀ r2, r2 < 64 → allowed (code3 62 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 17, r2, r3, r4, r5]) - hH (keyL [62, 17, r2, r3, r4, r5]) +
      hV (keyT [62, 17, r2, r3, r4, r5]) - hV (keyB [62, 17, r2, r3, r4, r5]) + FzF zq [62, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_17 = true := by decide +kernel
  simp only [chkB62_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 18, r2, r3, r4, r5]) - hH (keyL [62, 18, r2, r3, r4, r5]) +
      hV (keyT [62, 18, r2, r3, r4, r5]) - hV (keyB [62, 18, r2, r3, r4, r5]) + FzF zq [62, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_18 :
    ∀ r2, r2 < 64 → allowed (code3 62 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 18, r2, r3, r4, r5]) - hH (keyL [62, 18, r2, r3, r4, r5]) +
      hV (keyT [62, 18, r2, r3, r4, r5]) - hV (keyB [62, 18, r2, r3, r4, r5]) + FzF zq [62, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_18 = true := by decide +kernel
  simp only [chkB62_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 19, r2, r3, r4, r5]) - hH (keyL [62, 19, r2, r3, r4, r5]) +
      hV (keyT [62, 19, r2, r3, r4, r5]) - hV (keyB [62, 19, r2, r3, r4, r5]) + FzF zq [62, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_19 :
    ∀ r2, r2 < 64 → allowed (code3 62 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 19, r2, r3, r4, r5]) - hH (keyL [62, 19, r2, r3, r4, r5]) +
      hV (keyT [62, 19, r2, r3, r4, r5]) - hV (keyB [62, 19, r2, r3, r4, r5]) + FzF zq [62, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_19 = true := by decide +kernel
  simp only [chkB62_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 20, r2, r3, r4, r5]) - hH (keyL [62, 20, r2, r3, r4, r5]) +
      hV (keyT [62, 20, r2, r3, r4, r5]) - hV (keyB [62, 20, r2, r3, r4, r5]) + FzF zq [62, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_20 :
    ∀ r2, r2 < 64 → allowed (code3 62 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 20, r2, r3, r4, r5]) - hH (keyL [62, 20, r2, r3, r4, r5]) +
      hV (keyT [62, 20, r2, r3, r4, r5]) - hV (keyB [62, 20, r2, r3, r4, r5]) + FzF zq [62, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_20 = true := by decide +kernel
  simp only [chkB62_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 21, r2, r3, r4, r5]) - hH (keyL [62, 21, r2, r3, r4, r5]) +
      hV (keyT [62, 21, r2, r3, r4, r5]) - hV (keyB [62, 21, r2, r3, r4, r5]) + FzF zq [62, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_21 :
    ∀ r2, r2 < 64 → allowed (code3 62 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 21, r2, r3, r4, r5]) - hH (keyL [62, 21, r2, r3, r4, r5]) +
      hV (keyT [62, 21, r2, r3, r4, r5]) - hV (keyB [62, 21, r2, r3, r4, r5]) + FzF zq [62, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_21 = true := by decide +kernel
  simp only [chkB62_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 22, r2, r3, r4, r5]) - hH (keyL [62, 22, r2, r3, r4, r5]) +
      hV (keyT [62, 22, r2, r3, r4, r5]) - hV (keyB [62, 22, r2, r3, r4, r5]) + FzF zq [62, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_22 :
    ∀ r2, r2 < 64 → allowed (code3 62 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 22, r2, r3, r4, r5]) - hH (keyL [62, 22, r2, r3, r4, r5]) +
      hV (keyT [62, 22, r2, r3, r4, r5]) - hV (keyB [62, 22, r2, r3, r4, r5]) + FzF zq [62, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_22 = true := by decide +kernel
  simp only [chkB62_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 23, r2, r3, r4, r5]) - hH (keyL [62, 23, r2, r3, r4, r5]) +
      hV (keyT [62, 23, r2, r3, r4, r5]) - hV (keyB [62, 23, r2, r3, r4, r5]) + FzF zq [62, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_23 :
    ∀ r2, r2 < 64 → allowed (code3 62 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 23, r2, r3, r4, r5]) - hH (keyL [62, 23, r2, r3, r4, r5]) +
      hV (keyT [62, 23, r2, r3, r4, r5]) - hV (keyB [62, 23, r2, r3, r4, r5]) + FzF zq [62, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_23 = true := by decide +kernel
  simp only [chkB62_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 24, r2, r3, r4, r5]) - hH (keyL [62, 24, r2, r3, r4, r5]) +
      hV (keyT [62, 24, r2, r3, r4, r5]) - hV (keyB [62, 24, r2, r3, r4, r5]) + FzF zq [62, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_24 :
    ∀ r2, r2 < 64 → allowed (code3 62 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 24, r2, r3, r4, r5]) - hH (keyL [62, 24, r2, r3, r4, r5]) +
      hV (keyT [62, 24, r2, r3, r4, r5]) - hV (keyB [62, 24, r2, r3, r4, r5]) + FzF zq [62, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_24 = true := by decide +kernel
  simp only [chkB62_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 25, r2, r3, r4, r5]) - hH (keyL [62, 25, r2, r3, r4, r5]) +
      hV (keyT [62, 25, r2, r3, r4, r5]) - hV (keyB [62, 25, r2, r3, r4, r5]) + FzF zq [62, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_25 :
    ∀ r2, r2 < 64 → allowed (code3 62 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 25, r2, r3, r4, r5]) - hH (keyL [62, 25, r2, r3, r4, r5]) +
      hV (keyT [62, 25, r2, r3, r4, r5]) - hV (keyB [62, 25, r2, r3, r4, r5]) + FzF zq [62, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_25 = true := by decide +kernel
  simp only [chkB62_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 26, r2, r3, r4, r5]) - hH (keyL [62, 26, r2, r3, r4, r5]) +
      hV (keyT [62, 26, r2, r3, r4, r5]) - hV (keyB [62, 26, r2, r3, r4, r5]) + FzF zq [62, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_26 :
    ∀ r2, r2 < 64 → allowed (code3 62 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 26, r2, r3, r4, r5]) - hH (keyL [62, 26, r2, r3, r4, r5]) +
      hV (keyT [62, 26, r2, r3, r4, r5]) - hV (keyB [62, 26, r2, r3, r4, r5]) + FzF zq [62, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_26 = true := by decide +kernel
  simp only [chkB62_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 27, r2, r3, r4, r5]) - hH (keyL [62, 27, r2, r3, r4, r5]) +
      hV (keyT [62, 27, r2, r3, r4, r5]) - hV (keyB [62, 27, r2, r3, r4, r5]) + FzF zq [62, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_27 :
    ∀ r2, r2 < 64 → allowed (code3 62 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 27, r2, r3, r4, r5]) - hH (keyL [62, 27, r2, r3, r4, r5]) +
      hV (keyT [62, 27, r2, r3, r4, r5]) - hV (keyB [62, 27, r2, r3, r4, r5]) + FzF zq [62, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_27 = true := by decide +kernel
  simp only [chkB62_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 28, r2, r3, r4, r5]) - hH (keyL [62, 28, r2, r3, r4, r5]) +
      hV (keyT [62, 28, r2, r3, r4, r5]) - hV (keyB [62, 28, r2, r3, r4, r5]) + FzF zq [62, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_28 :
    ∀ r2, r2 < 64 → allowed (code3 62 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 28, r2, r3, r4, r5]) - hH (keyL [62, 28, r2, r3, r4, r5]) +
      hV (keyT [62, 28, r2, r3, r4, r5]) - hV (keyB [62, 28, r2, r3, r4, r5]) + FzF zq [62, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_28 = true := by decide +kernel
  simp only [chkB62_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 29, r2, r3, r4, r5]) - hH (keyL [62, 29, r2, r3, r4, r5]) +
      hV (keyT [62, 29, r2, r3, r4, r5]) - hV (keyB [62, 29, r2, r3, r4, r5]) + FzF zq [62, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_29 :
    ∀ r2, r2 < 64 → allowed (code3 62 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 29, r2, r3, r4, r5]) - hH (keyL [62, 29, r2, r3, r4, r5]) +
      hV (keyT [62, 29, r2, r3, r4, r5]) - hV (keyB [62, 29, r2, r3, r4, r5]) + FzF zq [62, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_29 = true := by decide +kernel
  simp only [chkB62_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 30, r2, r3, r4, r5]) - hH (keyL [62, 30, r2, r3, r4, r5]) +
      hV (keyT [62, 30, r2, r3, r4, r5]) - hV (keyB [62, 30, r2, r3, r4, r5]) + FzF zq [62, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_30 :
    ∀ r2, r2 < 64 → allowed (code3 62 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 30, r2, r3, r4, r5]) - hH (keyL [62, 30, r2, r3, r4, r5]) +
      hV (keyT [62, 30, r2, r3, r4, r5]) - hV (keyB [62, 30, r2, r3, r4, r5]) + FzF zq [62, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_30 = true := by decide +kernel
  simp only [chkB62_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 31, r2, r3, r4, r5]) - hH (keyL [62, 31, r2, r3, r4, r5]) +
      hV (keyT [62, 31, r2, r3, r4, r5]) - hV (keyB [62, 31, r2, r3, r4, r5]) + FzF zq [62, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_31 :
    ∀ r2, r2 < 64 → allowed (code3 62 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 31, r2, r3, r4, r5]) - hH (keyL [62, 31, r2, r3, r4, r5]) +
      hV (keyT [62, 31, r2, r3, r4, r5]) - hV (keyB [62, 31, r2, r3, r4, r5]) + FzF zq [62, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_31 = true := by decide +kernel
  simp only [chkB62_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 32, r2, r3, r4, r5]) - hH (keyL [62, 32, r2, r3, r4, r5]) +
      hV (keyT [62, 32, r2, r3, r4, r5]) - hV (keyB [62, 32, r2, r3, r4, r5]) + FzF zq [62, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_32 :
    ∀ r2, r2 < 64 → allowed (code3 62 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 32, r2, r3, r4, r5]) - hH (keyL [62, 32, r2, r3, r4, r5]) +
      hV (keyT [62, 32, r2, r3, r4, r5]) - hV (keyB [62, 32, r2, r3, r4, r5]) + FzF zq [62, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_32 = true := by decide +kernel
  simp only [chkB62_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 33, r2, r3, r4, r5]) - hH (keyL [62, 33, r2, r3, r4, r5]) +
      hV (keyT [62, 33, r2, r3, r4, r5]) - hV (keyB [62, 33, r2, r3, r4, r5]) + FzF zq [62, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_33 :
    ∀ r2, r2 < 64 → allowed (code3 62 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 33, r2, r3, r4, r5]) - hH (keyL [62, 33, r2, r3, r4, r5]) +
      hV (keyT [62, 33, r2, r3, r4, r5]) - hV (keyB [62, 33, r2, r3, r4, r5]) + FzF zq [62, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_33 = true := by decide +kernel
  simp only [chkB62_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 34, r2, r3, r4, r5]) - hH (keyL [62, 34, r2, r3, r4, r5]) +
      hV (keyT [62, 34, r2, r3, r4, r5]) - hV (keyB [62, 34, r2, r3, r4, r5]) + FzF zq [62, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_34 :
    ∀ r2, r2 < 64 → allowed (code3 62 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 34, r2, r3, r4, r5]) - hH (keyL [62, 34, r2, r3, r4, r5]) +
      hV (keyT [62, 34, r2, r3, r4, r5]) - hV (keyB [62, 34, r2, r3, r4, r5]) + FzF zq [62, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_34 = true := by decide +kernel
  simp only [chkB62_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 35, r2, r3, r4, r5]) - hH (keyL [62, 35, r2, r3, r4, r5]) +
      hV (keyT [62, 35, r2, r3, r4, r5]) - hV (keyB [62, 35, r2, r3, r4, r5]) + FzF zq [62, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_35 :
    ∀ r2, r2 < 64 → allowed (code3 62 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 35, r2, r3, r4, r5]) - hH (keyL [62, 35, r2, r3, r4, r5]) +
      hV (keyT [62, 35, r2, r3, r4, r5]) - hV (keyB [62, 35, r2, r3, r4, r5]) + FzF zq [62, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_35 = true := by decide +kernel
  simp only [chkB62_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 36, r2, r3, r4, r5]) - hH (keyL [62, 36, r2, r3, r4, r5]) +
      hV (keyT [62, 36, r2, r3, r4, r5]) - hV (keyB [62, 36, r2, r3, r4, r5]) + FzF zq [62, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_36 :
    ∀ r2, r2 < 64 → allowed (code3 62 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 36, r2, r3, r4, r5]) - hH (keyL [62, 36, r2, r3, r4, r5]) +
      hV (keyT [62, 36, r2, r3, r4, r5]) - hV (keyB [62, 36, r2, r3, r4, r5]) + FzF zq [62, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_36 = true := by decide +kernel
  simp only [chkB62_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 37, r2, r3, r4, r5]) - hH (keyL [62, 37, r2, r3, r4, r5]) +
      hV (keyT [62, 37, r2, r3, r4, r5]) - hV (keyB [62, 37, r2, r3, r4, r5]) + FzF zq [62, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_37 :
    ∀ r2, r2 < 64 → allowed (code3 62 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 37, r2, r3, r4, r5]) - hH (keyL [62, 37, r2, r3, r4, r5]) +
      hV (keyT [62, 37, r2, r3, r4, r5]) - hV (keyB [62, 37, r2, r3, r4, r5]) + FzF zq [62, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_37 = true := by decide +kernel
  simp only [chkB62_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 38, r2, r3, r4, r5]) - hH (keyL [62, 38, r2, r3, r4, r5]) +
      hV (keyT [62, 38, r2, r3, r4, r5]) - hV (keyB [62, 38, r2, r3, r4, r5]) + FzF zq [62, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_38 :
    ∀ r2, r2 < 64 → allowed (code3 62 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 38, r2, r3, r4, r5]) - hH (keyL [62, 38, r2, r3, r4, r5]) +
      hV (keyT [62, 38, r2, r3, r4, r5]) - hV (keyB [62, 38, r2, r3, r4, r5]) + FzF zq [62, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_38 = true := by decide +kernel
  simp only [chkB62_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 39, r2, r3, r4, r5]) - hH (keyL [62, 39, r2, r3, r4, r5]) +
      hV (keyT [62, 39, r2, r3, r4, r5]) - hV (keyB [62, 39, r2, r3, r4, r5]) + FzF zq [62, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_39 :
    ∀ r2, r2 < 64 → allowed (code3 62 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 39, r2, r3, r4, r5]) - hH (keyL [62, 39, r2, r3, r4, r5]) +
      hV (keyT [62, 39, r2, r3, r4, r5]) - hV (keyB [62, 39, r2, r3, r4, r5]) + FzF zq [62, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_39 = true := by decide +kernel
  simp only [chkB62_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 40, r2, r3, r4, r5]) - hH (keyL [62, 40, r2, r3, r4, r5]) +
      hV (keyT [62, 40, r2, r3, r4, r5]) - hV (keyB [62, 40, r2, r3, r4, r5]) + FzF zq [62, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_40 :
    ∀ r2, r2 < 64 → allowed (code3 62 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 40, r2, r3, r4, r5]) - hH (keyL [62, 40, r2, r3, r4, r5]) +
      hV (keyT [62, 40, r2, r3, r4, r5]) - hV (keyB [62, 40, r2, r3, r4, r5]) + FzF zq [62, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_40 = true := by decide +kernel
  simp only [chkB62_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 41, r2, r3, r4, r5]) - hH (keyL [62, 41, r2, r3, r4, r5]) +
      hV (keyT [62, 41, r2, r3, r4, r5]) - hV (keyB [62, 41, r2, r3, r4, r5]) + FzF zq [62, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_41 :
    ∀ r2, r2 < 64 → allowed (code3 62 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 41, r2, r3, r4, r5]) - hH (keyL [62, 41, r2, r3, r4, r5]) +
      hV (keyT [62, 41, r2, r3, r4, r5]) - hV (keyB [62, 41, r2, r3, r4, r5]) + FzF zq [62, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_41 = true := by decide +kernel
  simp only [chkB62_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 42, r2, r3, r4, r5]) - hH (keyL [62, 42, r2, r3, r4, r5]) +
      hV (keyT [62, 42, r2, r3, r4, r5]) - hV (keyB [62, 42, r2, r3, r4, r5]) + FzF zq [62, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_42 :
    ∀ r2, r2 < 64 → allowed (code3 62 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 42, r2, r3, r4, r5]) - hH (keyL [62, 42, r2, r3, r4, r5]) +
      hV (keyT [62, 42, r2, r3, r4, r5]) - hV (keyB [62, 42, r2, r3, r4, r5]) + FzF zq [62, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_42 = true := by decide +kernel
  simp only [chkB62_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 43, r2, r3, r4, r5]) - hH (keyL [62, 43, r2, r3, r4, r5]) +
      hV (keyT [62, 43, r2, r3, r4, r5]) - hV (keyB [62, 43, r2, r3, r4, r5]) + FzF zq [62, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_43 :
    ∀ r2, r2 < 64 → allowed (code3 62 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 43, r2, r3, r4, r5]) - hH (keyL [62, 43, r2, r3, r4, r5]) +
      hV (keyT [62, 43, r2, r3, r4, r5]) - hV (keyB [62, 43, r2, r3, r4, r5]) + FzF zq [62, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_43 = true := by decide +kernel
  simp only [chkB62_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 44, r2, r3, r4, r5]) - hH (keyL [62, 44, r2, r3, r4, r5]) +
      hV (keyT [62, 44, r2, r3, r4, r5]) - hV (keyB [62, 44, r2, r3, r4, r5]) + FzF zq [62, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_44 :
    ∀ r2, r2 < 64 → allowed (code3 62 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 44, r2, r3, r4, r5]) - hH (keyL [62, 44, r2, r3, r4, r5]) +
      hV (keyT [62, 44, r2, r3, r4, r5]) - hV (keyB [62, 44, r2, r3, r4, r5]) + FzF zq [62, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_44 = true := by decide +kernel
  simp only [chkB62_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 45, r2, r3, r4, r5]) - hH (keyL [62, 45, r2, r3, r4, r5]) +
      hV (keyT [62, 45, r2, r3, r4, r5]) - hV (keyB [62, 45, r2, r3, r4, r5]) + FzF zq [62, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_45 :
    ∀ r2, r2 < 64 → allowed (code3 62 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 45, r2, r3, r4, r5]) - hH (keyL [62, 45, r2, r3, r4, r5]) +
      hV (keyT [62, 45, r2, r3, r4, r5]) - hV (keyB [62, 45, r2, r3, r4, r5]) + FzF zq [62, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_45 = true := by decide +kernel
  simp only [chkB62_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 46, r2, r3, r4, r5]) - hH (keyL [62, 46, r2, r3, r4, r5]) +
      hV (keyT [62, 46, r2, r3, r4, r5]) - hV (keyB [62, 46, r2, r3, r4, r5]) + FzF zq [62, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_46 :
    ∀ r2, r2 < 64 → allowed (code3 62 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 46, r2, r3, r4, r5]) - hH (keyL [62, 46, r2, r3, r4, r5]) +
      hV (keyT [62, 46, r2, r3, r4, r5]) - hV (keyB [62, 46, r2, r3, r4, r5]) + FzF zq [62, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_46 = true := by decide +kernel
  simp only [chkB62_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 47, r2, r3, r4, r5]) - hH (keyL [62, 47, r2, r3, r4, r5]) +
      hV (keyT [62, 47, r2, r3, r4, r5]) - hV (keyB [62, 47, r2, r3, r4, r5]) + FzF zq [62, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_47 :
    ∀ r2, r2 < 64 → allowed (code3 62 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 47, r2, r3, r4, r5]) - hH (keyL [62, 47, r2, r3, r4, r5]) +
      hV (keyT [62, 47, r2, r3, r4, r5]) - hV (keyB [62, 47, r2, r3, r4, r5]) + FzF zq [62, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_47 = true := by decide +kernel
  simp only [chkB62_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 48, r2, r3, r4, r5]) - hH (keyL [62, 48, r2, r3, r4, r5]) +
      hV (keyT [62, 48, r2, r3, r4, r5]) - hV (keyB [62, 48, r2, r3, r4, r5]) + FzF zq [62, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_48 :
    ∀ r2, r2 < 64 → allowed (code3 62 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 48, r2, r3, r4, r5]) - hH (keyL [62, 48, r2, r3, r4, r5]) +
      hV (keyT [62, 48, r2, r3, r4, r5]) - hV (keyB [62, 48, r2, r3, r4, r5]) + FzF zq [62, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_48 = true := by decide +kernel
  simp only [chkB62_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 49, r2, r3, r4, r5]) - hH (keyL [62, 49, r2, r3, r4, r5]) +
      hV (keyT [62, 49, r2, r3, r4, r5]) - hV (keyB [62, 49, r2, r3, r4, r5]) + FzF zq [62, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_49 :
    ∀ r2, r2 < 64 → allowed (code3 62 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 49, r2, r3, r4, r5]) - hH (keyL [62, 49, r2, r3, r4, r5]) +
      hV (keyT [62, 49, r2, r3, r4, r5]) - hV (keyB [62, 49, r2, r3, r4, r5]) + FzF zq [62, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_49 = true := by decide +kernel
  simp only [chkB62_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 50, r2, r3, r4, r5]) - hH (keyL [62, 50, r2, r3, r4, r5]) +
      hV (keyT [62, 50, r2, r3, r4, r5]) - hV (keyB [62, 50, r2, r3, r4, r5]) + FzF zq [62, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_50 :
    ∀ r2, r2 < 64 → allowed (code3 62 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 50, r2, r3, r4, r5]) - hH (keyL [62, 50, r2, r3, r4, r5]) +
      hV (keyT [62, 50, r2, r3, r4, r5]) - hV (keyB [62, 50, r2, r3, r4, r5]) + FzF zq [62, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_50 = true := by decide +kernel
  simp only [chkB62_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 51, r2, r3, r4, r5]) - hH (keyL [62, 51, r2, r3, r4, r5]) +
      hV (keyT [62, 51, r2, r3, r4, r5]) - hV (keyB [62, 51, r2, r3, r4, r5]) + FzF zq [62, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_51 :
    ∀ r2, r2 < 64 → allowed (code3 62 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 51, r2, r3, r4, r5]) - hH (keyL [62, 51, r2, r3, r4, r5]) +
      hV (keyT [62, 51, r2, r3, r4, r5]) - hV (keyB [62, 51, r2, r3, r4, r5]) + FzF zq [62, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_51 = true := by decide +kernel
  simp only [chkB62_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 52, r2, r3, r4, r5]) - hH (keyL [62, 52, r2, r3, r4, r5]) +
      hV (keyT [62, 52, r2, r3, r4, r5]) - hV (keyB [62, 52, r2, r3, r4, r5]) + FzF zq [62, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_52 :
    ∀ r2, r2 < 64 → allowed (code3 62 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 52, r2, r3, r4, r5]) - hH (keyL [62, 52, r2, r3, r4, r5]) +
      hV (keyT [62, 52, r2, r3, r4, r5]) - hV (keyB [62, 52, r2, r3, r4, r5]) + FzF zq [62, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_52 = true := by decide +kernel
  simp only [chkB62_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 53, r2, r3, r4, r5]) - hH (keyL [62, 53, r2, r3, r4, r5]) +
      hV (keyT [62, 53, r2, r3, r4, r5]) - hV (keyB [62, 53, r2, r3, r4, r5]) + FzF zq [62, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_53 :
    ∀ r2, r2 < 64 → allowed (code3 62 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 53, r2, r3, r4, r5]) - hH (keyL [62, 53, r2, r3, r4, r5]) +
      hV (keyT [62, 53, r2, r3, r4, r5]) - hV (keyB [62, 53, r2, r3, r4, r5]) + FzF zq [62, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_53 = true := by decide +kernel
  simp only [chkB62_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 54, r2, r3, r4, r5]) - hH (keyL [62, 54, r2, r3, r4, r5]) +
      hV (keyT [62, 54, r2, r3, r4, r5]) - hV (keyB [62, 54, r2, r3, r4, r5]) + FzF zq [62, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_54 :
    ∀ r2, r2 < 64 → allowed (code3 62 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 54, r2, r3, r4, r5]) - hH (keyL [62, 54, r2, r3, r4, r5]) +
      hV (keyT [62, 54, r2, r3, r4, r5]) - hV (keyB [62, 54, r2, r3, r4, r5]) + FzF zq [62, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_54 = true := by decide +kernel
  simp only [chkB62_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 55, r2, r3, r4, r5]) - hH (keyL [62, 55, r2, r3, r4, r5]) +
      hV (keyT [62, 55, r2, r3, r4, r5]) - hV (keyB [62, 55, r2, r3, r4, r5]) + FzF zq [62, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_55 :
    ∀ r2, r2 < 64 → allowed (code3 62 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 55, r2, r3, r4, r5]) - hH (keyL [62, 55, r2, r3, r4, r5]) +
      hV (keyT [62, 55, r2, r3, r4, r5]) - hV (keyB [62, 55, r2, r3, r4, r5]) + FzF zq [62, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_55 = true := by decide +kernel
  simp only [chkB62_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 56, r2, r3, r4, r5]) - hH (keyL [62, 56, r2, r3, r4, r5]) +
      hV (keyT [62, 56, r2, r3, r4, r5]) - hV (keyB [62, 56, r2, r3, r4, r5]) + FzF zq [62, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_56 :
    ∀ r2, r2 < 64 → allowed (code3 62 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 56, r2, r3, r4, r5]) - hH (keyL [62, 56, r2, r3, r4, r5]) +
      hV (keyT [62, 56, r2, r3, r4, r5]) - hV (keyB [62, 56, r2, r3, r4, r5]) + FzF zq [62, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_56 = true := by decide +kernel
  simp only [chkB62_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 57, r2, r3, r4, r5]) - hH (keyL [62, 57, r2, r3, r4, r5]) +
      hV (keyT [62, 57, r2, r3, r4, r5]) - hV (keyB [62, 57, r2, r3, r4, r5]) + FzF zq [62, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_57 :
    ∀ r2, r2 < 64 → allowed (code3 62 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 57, r2, r3, r4, r5]) - hH (keyL [62, 57, r2, r3, r4, r5]) +
      hV (keyT [62, 57, r2, r3, r4, r5]) - hV (keyB [62, 57, r2, r3, r4, r5]) + FzF zq [62, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_57 = true := by decide +kernel
  simp only [chkB62_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 58, r2, r3, r4, r5]) - hH (keyL [62, 58, r2, r3, r4, r5]) +
      hV (keyT [62, 58, r2, r3, r4, r5]) - hV (keyB [62, 58, r2, r3, r4, r5]) + FzF zq [62, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_58 :
    ∀ r2, r2 < 64 → allowed (code3 62 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 58, r2, r3, r4, r5]) - hH (keyL [62, 58, r2, r3, r4, r5]) +
      hV (keyT [62, 58, r2, r3, r4, r5]) - hV (keyB [62, 58, r2, r3, r4, r5]) + FzF zq [62, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_58 = true := by decide +kernel
  simp only [chkB62_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 59, r2, r3, r4, r5]) - hH (keyL [62, 59, r2, r3, r4, r5]) +
      hV (keyT [62, 59, r2, r3, r4, r5]) - hV (keyB [62, 59, r2, r3, r4, r5]) + FzF zq [62, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_59 :
    ∀ r2, r2 < 64 → allowed (code3 62 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 59, r2, r3, r4, r5]) - hH (keyL [62, 59, r2, r3, r4, r5]) +
      hV (keyT [62, 59, r2, r3, r4, r5]) - hV (keyB [62, 59, r2, r3, r4, r5]) + FzF zq [62, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_59 = true := by decide +kernel
  simp only [chkB62_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 60, r2, r3, r4, r5]) - hH (keyL [62, 60, r2, r3, r4, r5]) +
      hV (keyT [62, 60, r2, r3, r4, r5]) - hV (keyB [62, 60, r2, r3, r4, r5]) + FzF zq [62, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_60 :
    ∀ r2, r2 < 64 → allowed (code3 62 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 60, r2, r3, r4, r5]) - hH (keyL [62, 60, r2, r3, r4, r5]) +
      hV (keyT [62, 60, r2, r3, r4, r5]) - hV (keyB [62, 60, r2, r3, r4, r5]) + FzF zq [62, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_60 = true := by decide +kernel
  simp only [chkB62_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 61, r2, r3, r4, r5]) - hH (keyL [62, 61, r2, r3, r4, r5]) +
      hV (keyT [62, 61, r2, r3, r4, r5]) - hV (keyB [62, 61, r2, r3, r4, r5]) + FzF zq [62, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_61 :
    ∀ r2, r2 < 64 → allowed (code3 62 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 61, r2, r3, r4, r5]) - hH (keyL [62, 61, r2, r3, r4, r5]) +
      hV (keyT [62, 61, r2, r3, r4, r5]) - hV (keyB [62, 61, r2, r3, r4, r5]) + FzF zq [62, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_61 = true := by decide +kernel
  simp only [chkB62_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 62, r2, r3, r4, r5]) - hH (keyL [62, 62, r2, r3, r4, r5]) +
      hV (keyT [62, 62, r2, r3, r4, r5]) - hV (keyB [62, 62, r2, r3, r4, r5]) + FzF zq [62, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_62 :
    ∀ r2, r2 < 64 → allowed (code3 62 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 62, r2, r3, r4, r5]) - hH (keyL [62, 62, r2, r3, r4, r5]) +
      hV (keyT [62, 62, r2, r3, r4, r5]) - hV (keyB [62, 62, r2, r3, r4, r5]) + FzF zq [62, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_62 = true := by decide +kernel
  simp only [chkB62_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB62_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 62 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [62, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 63, r2, r3, r4, r5]) - hH (keyL [62, 63, r2, r3, r4, r5]) +
      hV (keyT [62, 63, r2, r3, r4, r5]) - hV (keyB [62, 63, r2, r3, r4, r5]) + FzF zq [62, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk62_63 :
    ∀ r2, r2 < 64 → allowed (code3 62 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, 63, r2, r3, r4, r5]) - hH (keyL [62, 63, r2, r3, r4, r5]) +
      hV (keyT [62, 63, r2, r3, r4, r5]) - hV (keyB [62, 63, r2, r3, r4, r5]) + FzF zq [62, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB62_63 = true := by decide +kernel
  simp only [chkB62_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 62 satisfies the certificate inequality. -/
theorem chk62 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 62 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [62, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [62, r1, r2, r3, r4, r5]) - hH (keyL [62, r1, r2, r3, r4, r5]) +
      hV (keyT [62, r1, r2, r3, r4, r5]) - hV (keyB [62, r1, r2, r3, r4, r5]) + FzF zq [62, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk62_0
  · exact chk62_1
  · exact chk62_2
  · exact chk62_3
  · exact chk62_4
  · exact chk62_5
  · exact chk62_6
  · exact chk62_7
  · exact chk62_8
  · exact chk62_9
  · exact chk62_10
  · exact chk62_11
  · exact chk62_12
  · exact chk62_13
  · exact chk62_14
  · exact chk62_15
  · exact chk62_16
  · exact chk62_17
  · exact chk62_18
  · exact chk62_19
  · exact chk62_20
  · exact chk62_21
  · exact chk62_22
  · exact chk62_23
  · exact chk62_24
  · exact chk62_25
  · exact chk62_26
  · exact chk62_27
  · exact chk62_28
  · exact chk62_29
  · exact chk62_30
  · exact chk62_31
  · exact chk62_32
  · exact chk62_33
  · exact chk62_34
  · exact chk62_35
  · exact chk62_36
  · exact chk62_37
  · exact chk62_38
  · exact chk62_39
  · exact chk62_40
  · exact chk62_41
  · exact chk62_42
  · exact chk62_43
  · exact chk62_44
  · exact chk62_45
  · exact chk62_46
  · exact chk62_47
  · exact chk62_48
  · exact chk62_49
  · exact chk62_50
  · exact chk62_51
  · exact chk62_52
  · exact chk62_53
  · exact chk62_54
  · exact chk62_55
  · exact chk62_56
  · exact chk62_57
  · exact chk62_58
  · exact chk62_59
  · exact chk62_60
  · exact chk62_61
  · exact chk62_62
  · exact chk62_63

end ThinCoupled.Proto6
