import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB17_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 0, r2, r3, r4, r5]) - hH (keyL [17, 0, r2, r3, r4, r5]) +
      hV (keyT [17, 0, r2, r3, r4, r5]) - hV (keyB [17, 0, r2, r3, r4, r5]) + FzF zq [17, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_0 :
    ∀ r2, r2 < 64 → allowed (code3 17 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 0, r2, r3, r4, r5]) - hH (keyL [17, 0, r2, r3, r4, r5]) +
      hV (keyT [17, 0, r2, r3, r4, r5]) - hV (keyB [17, 0, r2, r3, r4, r5]) + FzF zq [17, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_0 = true := by decide +kernel
  simp only [chkB17_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 1, r2, r3, r4, r5]) - hH (keyL [17, 1, r2, r3, r4, r5]) +
      hV (keyT [17, 1, r2, r3, r4, r5]) - hV (keyB [17, 1, r2, r3, r4, r5]) + FzF zq [17, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_1 :
    ∀ r2, r2 < 64 → allowed (code3 17 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 1, r2, r3, r4, r5]) - hH (keyL [17, 1, r2, r3, r4, r5]) +
      hV (keyT [17, 1, r2, r3, r4, r5]) - hV (keyB [17, 1, r2, r3, r4, r5]) + FzF zq [17, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_1 = true := by decide +kernel
  simp only [chkB17_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 2, r2, r3, r4, r5]) - hH (keyL [17, 2, r2, r3, r4, r5]) +
      hV (keyT [17, 2, r2, r3, r4, r5]) - hV (keyB [17, 2, r2, r3, r4, r5]) + FzF zq [17, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_2 :
    ∀ r2, r2 < 64 → allowed (code3 17 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 2, r2, r3, r4, r5]) - hH (keyL [17, 2, r2, r3, r4, r5]) +
      hV (keyT [17, 2, r2, r3, r4, r5]) - hV (keyB [17, 2, r2, r3, r4, r5]) + FzF zq [17, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_2 = true := by decide +kernel
  simp only [chkB17_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 3, r2, r3, r4, r5]) - hH (keyL [17, 3, r2, r3, r4, r5]) +
      hV (keyT [17, 3, r2, r3, r4, r5]) - hV (keyB [17, 3, r2, r3, r4, r5]) + FzF zq [17, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_3 :
    ∀ r2, r2 < 64 → allowed (code3 17 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 3, r2, r3, r4, r5]) - hH (keyL [17, 3, r2, r3, r4, r5]) +
      hV (keyT [17, 3, r2, r3, r4, r5]) - hV (keyB [17, 3, r2, r3, r4, r5]) + FzF zq [17, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_3 = true := by decide +kernel
  simp only [chkB17_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 4, r2, r3, r4, r5]) - hH (keyL [17, 4, r2, r3, r4, r5]) +
      hV (keyT [17, 4, r2, r3, r4, r5]) - hV (keyB [17, 4, r2, r3, r4, r5]) + FzF zq [17, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_4 :
    ∀ r2, r2 < 64 → allowed (code3 17 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 4, r2, r3, r4, r5]) - hH (keyL [17, 4, r2, r3, r4, r5]) +
      hV (keyT [17, 4, r2, r3, r4, r5]) - hV (keyB [17, 4, r2, r3, r4, r5]) + FzF zq [17, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_4 = true := by decide +kernel
  simp only [chkB17_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 5, r2, r3, r4, r5]) - hH (keyL [17, 5, r2, r3, r4, r5]) +
      hV (keyT [17, 5, r2, r3, r4, r5]) - hV (keyB [17, 5, r2, r3, r4, r5]) + FzF zq [17, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_5 :
    ∀ r2, r2 < 64 → allowed (code3 17 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 5, r2, r3, r4, r5]) - hH (keyL [17, 5, r2, r3, r4, r5]) +
      hV (keyT [17, 5, r2, r3, r4, r5]) - hV (keyB [17, 5, r2, r3, r4, r5]) + FzF zq [17, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_5 = true := by decide +kernel
  simp only [chkB17_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 6, r2, r3, r4, r5]) - hH (keyL [17, 6, r2, r3, r4, r5]) +
      hV (keyT [17, 6, r2, r3, r4, r5]) - hV (keyB [17, 6, r2, r3, r4, r5]) + FzF zq [17, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_6 :
    ∀ r2, r2 < 64 → allowed (code3 17 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 6, r2, r3, r4, r5]) - hH (keyL [17, 6, r2, r3, r4, r5]) +
      hV (keyT [17, 6, r2, r3, r4, r5]) - hV (keyB [17, 6, r2, r3, r4, r5]) + FzF zq [17, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_6 = true := by decide +kernel
  simp only [chkB17_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 7, r2, r3, r4, r5]) - hH (keyL [17, 7, r2, r3, r4, r5]) +
      hV (keyT [17, 7, r2, r3, r4, r5]) - hV (keyB [17, 7, r2, r3, r4, r5]) + FzF zq [17, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_7 :
    ∀ r2, r2 < 64 → allowed (code3 17 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 7, r2, r3, r4, r5]) - hH (keyL [17, 7, r2, r3, r4, r5]) +
      hV (keyT [17, 7, r2, r3, r4, r5]) - hV (keyB [17, 7, r2, r3, r4, r5]) + FzF zq [17, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_7 = true := by decide +kernel
  simp only [chkB17_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 8, r2, r3, r4, r5]) - hH (keyL [17, 8, r2, r3, r4, r5]) +
      hV (keyT [17, 8, r2, r3, r4, r5]) - hV (keyB [17, 8, r2, r3, r4, r5]) + FzF zq [17, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_8 :
    ∀ r2, r2 < 64 → allowed (code3 17 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 8, r2, r3, r4, r5]) - hH (keyL [17, 8, r2, r3, r4, r5]) +
      hV (keyT [17, 8, r2, r3, r4, r5]) - hV (keyB [17, 8, r2, r3, r4, r5]) + FzF zq [17, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_8 = true := by decide +kernel
  simp only [chkB17_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 9, r2, r3, r4, r5]) - hH (keyL [17, 9, r2, r3, r4, r5]) +
      hV (keyT [17, 9, r2, r3, r4, r5]) - hV (keyB [17, 9, r2, r3, r4, r5]) + FzF zq [17, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_9 :
    ∀ r2, r2 < 64 → allowed (code3 17 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 9, r2, r3, r4, r5]) - hH (keyL [17, 9, r2, r3, r4, r5]) +
      hV (keyT [17, 9, r2, r3, r4, r5]) - hV (keyB [17, 9, r2, r3, r4, r5]) + FzF zq [17, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_9 = true := by decide +kernel
  simp only [chkB17_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 10, r2, r3, r4, r5]) - hH (keyL [17, 10, r2, r3, r4, r5]) +
      hV (keyT [17, 10, r2, r3, r4, r5]) - hV (keyB [17, 10, r2, r3, r4, r5]) + FzF zq [17, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_10 :
    ∀ r2, r2 < 64 → allowed (code3 17 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 10, r2, r3, r4, r5]) - hH (keyL [17, 10, r2, r3, r4, r5]) +
      hV (keyT [17, 10, r2, r3, r4, r5]) - hV (keyB [17, 10, r2, r3, r4, r5]) + FzF zq [17, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_10 = true := by decide +kernel
  simp only [chkB17_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 11, r2, r3, r4, r5]) - hH (keyL [17, 11, r2, r3, r4, r5]) +
      hV (keyT [17, 11, r2, r3, r4, r5]) - hV (keyB [17, 11, r2, r3, r4, r5]) + FzF zq [17, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_11 :
    ∀ r2, r2 < 64 → allowed (code3 17 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 11, r2, r3, r4, r5]) - hH (keyL [17, 11, r2, r3, r4, r5]) +
      hV (keyT [17, 11, r2, r3, r4, r5]) - hV (keyB [17, 11, r2, r3, r4, r5]) + FzF zq [17, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_11 = true := by decide +kernel
  simp only [chkB17_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 12, r2, r3, r4, r5]) - hH (keyL [17, 12, r2, r3, r4, r5]) +
      hV (keyT [17, 12, r2, r3, r4, r5]) - hV (keyB [17, 12, r2, r3, r4, r5]) + FzF zq [17, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_12 :
    ∀ r2, r2 < 64 → allowed (code3 17 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 12, r2, r3, r4, r5]) - hH (keyL [17, 12, r2, r3, r4, r5]) +
      hV (keyT [17, 12, r2, r3, r4, r5]) - hV (keyB [17, 12, r2, r3, r4, r5]) + FzF zq [17, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_12 = true := by decide +kernel
  simp only [chkB17_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 13, r2, r3, r4, r5]) - hH (keyL [17, 13, r2, r3, r4, r5]) +
      hV (keyT [17, 13, r2, r3, r4, r5]) - hV (keyB [17, 13, r2, r3, r4, r5]) + FzF zq [17, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_13 :
    ∀ r2, r2 < 64 → allowed (code3 17 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 13, r2, r3, r4, r5]) - hH (keyL [17, 13, r2, r3, r4, r5]) +
      hV (keyT [17, 13, r2, r3, r4, r5]) - hV (keyB [17, 13, r2, r3, r4, r5]) + FzF zq [17, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_13 = true := by decide +kernel
  simp only [chkB17_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 14, r2, r3, r4, r5]) - hH (keyL [17, 14, r2, r3, r4, r5]) +
      hV (keyT [17, 14, r2, r3, r4, r5]) - hV (keyB [17, 14, r2, r3, r4, r5]) + FzF zq [17, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_14 :
    ∀ r2, r2 < 64 → allowed (code3 17 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 14, r2, r3, r4, r5]) - hH (keyL [17, 14, r2, r3, r4, r5]) +
      hV (keyT [17, 14, r2, r3, r4, r5]) - hV (keyB [17, 14, r2, r3, r4, r5]) + FzF zq [17, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_14 = true := by decide +kernel
  simp only [chkB17_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 15, r2, r3, r4, r5]) - hH (keyL [17, 15, r2, r3, r4, r5]) +
      hV (keyT [17, 15, r2, r3, r4, r5]) - hV (keyB [17, 15, r2, r3, r4, r5]) + FzF zq [17, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_15 :
    ∀ r2, r2 < 64 → allowed (code3 17 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 15, r2, r3, r4, r5]) - hH (keyL [17, 15, r2, r3, r4, r5]) +
      hV (keyT [17, 15, r2, r3, r4, r5]) - hV (keyB [17, 15, r2, r3, r4, r5]) + FzF zq [17, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_15 = true := by decide +kernel
  simp only [chkB17_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 16, r2, r3, r4, r5]) - hH (keyL [17, 16, r2, r3, r4, r5]) +
      hV (keyT [17, 16, r2, r3, r4, r5]) - hV (keyB [17, 16, r2, r3, r4, r5]) + FzF zq [17, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_16 :
    ∀ r2, r2 < 64 → allowed (code3 17 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 16, r2, r3, r4, r5]) - hH (keyL [17, 16, r2, r3, r4, r5]) +
      hV (keyT [17, 16, r2, r3, r4, r5]) - hV (keyB [17, 16, r2, r3, r4, r5]) + FzF zq [17, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_16 = true := by decide +kernel
  simp only [chkB17_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 17, r2, r3, r4, r5]) - hH (keyL [17, 17, r2, r3, r4, r5]) +
      hV (keyT [17, 17, r2, r3, r4, r5]) - hV (keyB [17, 17, r2, r3, r4, r5]) + FzF zq [17, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_17 :
    ∀ r2, r2 < 64 → allowed (code3 17 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 17, r2, r3, r4, r5]) - hH (keyL [17, 17, r2, r3, r4, r5]) +
      hV (keyT [17, 17, r2, r3, r4, r5]) - hV (keyB [17, 17, r2, r3, r4, r5]) + FzF zq [17, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_17 = true := by decide +kernel
  simp only [chkB17_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 18, r2, r3, r4, r5]) - hH (keyL [17, 18, r2, r3, r4, r5]) +
      hV (keyT [17, 18, r2, r3, r4, r5]) - hV (keyB [17, 18, r2, r3, r4, r5]) + FzF zq [17, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_18 :
    ∀ r2, r2 < 64 → allowed (code3 17 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 18, r2, r3, r4, r5]) - hH (keyL [17, 18, r2, r3, r4, r5]) +
      hV (keyT [17, 18, r2, r3, r4, r5]) - hV (keyB [17, 18, r2, r3, r4, r5]) + FzF zq [17, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_18 = true := by decide +kernel
  simp only [chkB17_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 19, r2, r3, r4, r5]) - hH (keyL [17, 19, r2, r3, r4, r5]) +
      hV (keyT [17, 19, r2, r3, r4, r5]) - hV (keyB [17, 19, r2, r3, r4, r5]) + FzF zq [17, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_19 :
    ∀ r2, r2 < 64 → allowed (code3 17 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 19, r2, r3, r4, r5]) - hH (keyL [17, 19, r2, r3, r4, r5]) +
      hV (keyT [17, 19, r2, r3, r4, r5]) - hV (keyB [17, 19, r2, r3, r4, r5]) + FzF zq [17, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_19 = true := by decide +kernel
  simp only [chkB17_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 20, r2, r3, r4, r5]) - hH (keyL [17, 20, r2, r3, r4, r5]) +
      hV (keyT [17, 20, r2, r3, r4, r5]) - hV (keyB [17, 20, r2, r3, r4, r5]) + FzF zq [17, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_20 :
    ∀ r2, r2 < 64 → allowed (code3 17 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 20, r2, r3, r4, r5]) - hH (keyL [17, 20, r2, r3, r4, r5]) +
      hV (keyT [17, 20, r2, r3, r4, r5]) - hV (keyB [17, 20, r2, r3, r4, r5]) + FzF zq [17, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_20 = true := by decide +kernel
  simp only [chkB17_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 21, r2, r3, r4, r5]) - hH (keyL [17, 21, r2, r3, r4, r5]) +
      hV (keyT [17, 21, r2, r3, r4, r5]) - hV (keyB [17, 21, r2, r3, r4, r5]) + FzF zq [17, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_21 :
    ∀ r2, r2 < 64 → allowed (code3 17 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 21, r2, r3, r4, r5]) - hH (keyL [17, 21, r2, r3, r4, r5]) +
      hV (keyT [17, 21, r2, r3, r4, r5]) - hV (keyB [17, 21, r2, r3, r4, r5]) + FzF zq [17, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_21 = true := by decide +kernel
  simp only [chkB17_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 22, r2, r3, r4, r5]) - hH (keyL [17, 22, r2, r3, r4, r5]) +
      hV (keyT [17, 22, r2, r3, r4, r5]) - hV (keyB [17, 22, r2, r3, r4, r5]) + FzF zq [17, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_22 :
    ∀ r2, r2 < 64 → allowed (code3 17 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 22, r2, r3, r4, r5]) - hH (keyL [17, 22, r2, r3, r4, r5]) +
      hV (keyT [17, 22, r2, r3, r4, r5]) - hV (keyB [17, 22, r2, r3, r4, r5]) + FzF zq [17, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_22 = true := by decide +kernel
  simp only [chkB17_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 23, r2, r3, r4, r5]) - hH (keyL [17, 23, r2, r3, r4, r5]) +
      hV (keyT [17, 23, r2, r3, r4, r5]) - hV (keyB [17, 23, r2, r3, r4, r5]) + FzF zq [17, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_23 :
    ∀ r2, r2 < 64 → allowed (code3 17 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 23, r2, r3, r4, r5]) - hH (keyL [17, 23, r2, r3, r4, r5]) +
      hV (keyT [17, 23, r2, r3, r4, r5]) - hV (keyB [17, 23, r2, r3, r4, r5]) + FzF zq [17, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_23 = true := by decide +kernel
  simp only [chkB17_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 24, r2, r3, r4, r5]) - hH (keyL [17, 24, r2, r3, r4, r5]) +
      hV (keyT [17, 24, r2, r3, r4, r5]) - hV (keyB [17, 24, r2, r3, r4, r5]) + FzF zq [17, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_24 :
    ∀ r2, r2 < 64 → allowed (code3 17 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 24, r2, r3, r4, r5]) - hH (keyL [17, 24, r2, r3, r4, r5]) +
      hV (keyT [17, 24, r2, r3, r4, r5]) - hV (keyB [17, 24, r2, r3, r4, r5]) + FzF zq [17, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_24 = true := by decide +kernel
  simp only [chkB17_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 25, r2, r3, r4, r5]) - hH (keyL [17, 25, r2, r3, r4, r5]) +
      hV (keyT [17, 25, r2, r3, r4, r5]) - hV (keyB [17, 25, r2, r3, r4, r5]) + FzF zq [17, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_25 :
    ∀ r2, r2 < 64 → allowed (code3 17 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 25, r2, r3, r4, r5]) - hH (keyL [17, 25, r2, r3, r4, r5]) +
      hV (keyT [17, 25, r2, r3, r4, r5]) - hV (keyB [17, 25, r2, r3, r4, r5]) + FzF zq [17, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_25 = true := by decide +kernel
  simp only [chkB17_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 26, r2, r3, r4, r5]) - hH (keyL [17, 26, r2, r3, r4, r5]) +
      hV (keyT [17, 26, r2, r3, r4, r5]) - hV (keyB [17, 26, r2, r3, r4, r5]) + FzF zq [17, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_26 :
    ∀ r2, r2 < 64 → allowed (code3 17 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 26, r2, r3, r4, r5]) - hH (keyL [17, 26, r2, r3, r4, r5]) +
      hV (keyT [17, 26, r2, r3, r4, r5]) - hV (keyB [17, 26, r2, r3, r4, r5]) + FzF zq [17, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_26 = true := by decide +kernel
  simp only [chkB17_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 27, r2, r3, r4, r5]) - hH (keyL [17, 27, r2, r3, r4, r5]) +
      hV (keyT [17, 27, r2, r3, r4, r5]) - hV (keyB [17, 27, r2, r3, r4, r5]) + FzF zq [17, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_27 :
    ∀ r2, r2 < 64 → allowed (code3 17 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 27, r2, r3, r4, r5]) - hH (keyL [17, 27, r2, r3, r4, r5]) +
      hV (keyT [17, 27, r2, r3, r4, r5]) - hV (keyB [17, 27, r2, r3, r4, r5]) + FzF zq [17, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_27 = true := by decide +kernel
  simp only [chkB17_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 28, r2, r3, r4, r5]) - hH (keyL [17, 28, r2, r3, r4, r5]) +
      hV (keyT [17, 28, r2, r3, r4, r5]) - hV (keyB [17, 28, r2, r3, r4, r5]) + FzF zq [17, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_28 :
    ∀ r2, r2 < 64 → allowed (code3 17 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 28, r2, r3, r4, r5]) - hH (keyL [17, 28, r2, r3, r4, r5]) +
      hV (keyT [17, 28, r2, r3, r4, r5]) - hV (keyB [17, 28, r2, r3, r4, r5]) + FzF zq [17, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_28 = true := by decide +kernel
  simp only [chkB17_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 29, r2, r3, r4, r5]) - hH (keyL [17, 29, r2, r3, r4, r5]) +
      hV (keyT [17, 29, r2, r3, r4, r5]) - hV (keyB [17, 29, r2, r3, r4, r5]) + FzF zq [17, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_29 :
    ∀ r2, r2 < 64 → allowed (code3 17 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 29, r2, r3, r4, r5]) - hH (keyL [17, 29, r2, r3, r4, r5]) +
      hV (keyT [17, 29, r2, r3, r4, r5]) - hV (keyB [17, 29, r2, r3, r4, r5]) + FzF zq [17, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_29 = true := by decide +kernel
  simp only [chkB17_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 30, r2, r3, r4, r5]) - hH (keyL [17, 30, r2, r3, r4, r5]) +
      hV (keyT [17, 30, r2, r3, r4, r5]) - hV (keyB [17, 30, r2, r3, r4, r5]) + FzF zq [17, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_30 :
    ∀ r2, r2 < 64 → allowed (code3 17 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 30, r2, r3, r4, r5]) - hH (keyL [17, 30, r2, r3, r4, r5]) +
      hV (keyT [17, 30, r2, r3, r4, r5]) - hV (keyB [17, 30, r2, r3, r4, r5]) + FzF zq [17, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_30 = true := by decide +kernel
  simp only [chkB17_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 31, r2, r3, r4, r5]) - hH (keyL [17, 31, r2, r3, r4, r5]) +
      hV (keyT [17, 31, r2, r3, r4, r5]) - hV (keyB [17, 31, r2, r3, r4, r5]) + FzF zq [17, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_31 :
    ∀ r2, r2 < 64 → allowed (code3 17 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 31, r2, r3, r4, r5]) - hH (keyL [17, 31, r2, r3, r4, r5]) +
      hV (keyT [17, 31, r2, r3, r4, r5]) - hV (keyB [17, 31, r2, r3, r4, r5]) + FzF zq [17, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_31 = true := by decide +kernel
  simp only [chkB17_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 32, r2, r3, r4, r5]) - hH (keyL [17, 32, r2, r3, r4, r5]) +
      hV (keyT [17, 32, r2, r3, r4, r5]) - hV (keyB [17, 32, r2, r3, r4, r5]) + FzF zq [17, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_32 :
    ∀ r2, r2 < 64 → allowed (code3 17 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 32, r2, r3, r4, r5]) - hH (keyL [17, 32, r2, r3, r4, r5]) +
      hV (keyT [17, 32, r2, r3, r4, r5]) - hV (keyB [17, 32, r2, r3, r4, r5]) + FzF zq [17, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_32 = true := by decide +kernel
  simp only [chkB17_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 33, r2, r3, r4, r5]) - hH (keyL [17, 33, r2, r3, r4, r5]) +
      hV (keyT [17, 33, r2, r3, r4, r5]) - hV (keyB [17, 33, r2, r3, r4, r5]) + FzF zq [17, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_33 :
    ∀ r2, r2 < 64 → allowed (code3 17 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 33, r2, r3, r4, r5]) - hH (keyL [17, 33, r2, r3, r4, r5]) +
      hV (keyT [17, 33, r2, r3, r4, r5]) - hV (keyB [17, 33, r2, r3, r4, r5]) + FzF zq [17, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_33 = true := by decide +kernel
  simp only [chkB17_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 34, r2, r3, r4, r5]) - hH (keyL [17, 34, r2, r3, r4, r5]) +
      hV (keyT [17, 34, r2, r3, r4, r5]) - hV (keyB [17, 34, r2, r3, r4, r5]) + FzF zq [17, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_34 :
    ∀ r2, r2 < 64 → allowed (code3 17 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 34, r2, r3, r4, r5]) - hH (keyL [17, 34, r2, r3, r4, r5]) +
      hV (keyT [17, 34, r2, r3, r4, r5]) - hV (keyB [17, 34, r2, r3, r4, r5]) + FzF zq [17, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_34 = true := by decide +kernel
  simp only [chkB17_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 35, r2, r3, r4, r5]) - hH (keyL [17, 35, r2, r3, r4, r5]) +
      hV (keyT [17, 35, r2, r3, r4, r5]) - hV (keyB [17, 35, r2, r3, r4, r5]) + FzF zq [17, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_35 :
    ∀ r2, r2 < 64 → allowed (code3 17 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 35, r2, r3, r4, r5]) - hH (keyL [17, 35, r2, r3, r4, r5]) +
      hV (keyT [17, 35, r2, r3, r4, r5]) - hV (keyB [17, 35, r2, r3, r4, r5]) + FzF zq [17, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_35 = true := by decide +kernel
  simp only [chkB17_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 36, r2, r3, r4, r5]) - hH (keyL [17, 36, r2, r3, r4, r5]) +
      hV (keyT [17, 36, r2, r3, r4, r5]) - hV (keyB [17, 36, r2, r3, r4, r5]) + FzF zq [17, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_36 :
    ∀ r2, r2 < 64 → allowed (code3 17 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 36, r2, r3, r4, r5]) - hH (keyL [17, 36, r2, r3, r4, r5]) +
      hV (keyT [17, 36, r2, r3, r4, r5]) - hV (keyB [17, 36, r2, r3, r4, r5]) + FzF zq [17, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_36 = true := by decide +kernel
  simp only [chkB17_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 37, r2, r3, r4, r5]) - hH (keyL [17, 37, r2, r3, r4, r5]) +
      hV (keyT [17, 37, r2, r3, r4, r5]) - hV (keyB [17, 37, r2, r3, r4, r5]) + FzF zq [17, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_37 :
    ∀ r2, r2 < 64 → allowed (code3 17 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 37, r2, r3, r4, r5]) - hH (keyL [17, 37, r2, r3, r4, r5]) +
      hV (keyT [17, 37, r2, r3, r4, r5]) - hV (keyB [17, 37, r2, r3, r4, r5]) + FzF zq [17, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_37 = true := by decide +kernel
  simp only [chkB17_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 38, r2, r3, r4, r5]) - hH (keyL [17, 38, r2, r3, r4, r5]) +
      hV (keyT [17, 38, r2, r3, r4, r5]) - hV (keyB [17, 38, r2, r3, r4, r5]) + FzF zq [17, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_38 :
    ∀ r2, r2 < 64 → allowed (code3 17 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 38, r2, r3, r4, r5]) - hH (keyL [17, 38, r2, r3, r4, r5]) +
      hV (keyT [17, 38, r2, r3, r4, r5]) - hV (keyB [17, 38, r2, r3, r4, r5]) + FzF zq [17, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_38 = true := by decide +kernel
  simp only [chkB17_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 39, r2, r3, r4, r5]) - hH (keyL [17, 39, r2, r3, r4, r5]) +
      hV (keyT [17, 39, r2, r3, r4, r5]) - hV (keyB [17, 39, r2, r3, r4, r5]) + FzF zq [17, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_39 :
    ∀ r2, r2 < 64 → allowed (code3 17 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 39, r2, r3, r4, r5]) - hH (keyL [17, 39, r2, r3, r4, r5]) +
      hV (keyT [17, 39, r2, r3, r4, r5]) - hV (keyB [17, 39, r2, r3, r4, r5]) + FzF zq [17, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_39 = true := by decide +kernel
  simp only [chkB17_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 40, r2, r3, r4, r5]) - hH (keyL [17, 40, r2, r3, r4, r5]) +
      hV (keyT [17, 40, r2, r3, r4, r5]) - hV (keyB [17, 40, r2, r3, r4, r5]) + FzF zq [17, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_40 :
    ∀ r2, r2 < 64 → allowed (code3 17 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 40, r2, r3, r4, r5]) - hH (keyL [17, 40, r2, r3, r4, r5]) +
      hV (keyT [17, 40, r2, r3, r4, r5]) - hV (keyB [17, 40, r2, r3, r4, r5]) + FzF zq [17, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_40 = true := by decide +kernel
  simp only [chkB17_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 41, r2, r3, r4, r5]) - hH (keyL [17, 41, r2, r3, r4, r5]) +
      hV (keyT [17, 41, r2, r3, r4, r5]) - hV (keyB [17, 41, r2, r3, r4, r5]) + FzF zq [17, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_41 :
    ∀ r2, r2 < 64 → allowed (code3 17 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 41, r2, r3, r4, r5]) - hH (keyL [17, 41, r2, r3, r4, r5]) +
      hV (keyT [17, 41, r2, r3, r4, r5]) - hV (keyB [17, 41, r2, r3, r4, r5]) + FzF zq [17, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_41 = true := by decide +kernel
  simp only [chkB17_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 42, r2, r3, r4, r5]) - hH (keyL [17, 42, r2, r3, r4, r5]) +
      hV (keyT [17, 42, r2, r3, r4, r5]) - hV (keyB [17, 42, r2, r3, r4, r5]) + FzF zq [17, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_42 :
    ∀ r2, r2 < 64 → allowed (code3 17 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 42, r2, r3, r4, r5]) - hH (keyL [17, 42, r2, r3, r4, r5]) +
      hV (keyT [17, 42, r2, r3, r4, r5]) - hV (keyB [17, 42, r2, r3, r4, r5]) + FzF zq [17, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_42 = true := by decide +kernel
  simp only [chkB17_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 43, r2, r3, r4, r5]) - hH (keyL [17, 43, r2, r3, r4, r5]) +
      hV (keyT [17, 43, r2, r3, r4, r5]) - hV (keyB [17, 43, r2, r3, r4, r5]) + FzF zq [17, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_43 :
    ∀ r2, r2 < 64 → allowed (code3 17 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 43, r2, r3, r4, r5]) - hH (keyL [17, 43, r2, r3, r4, r5]) +
      hV (keyT [17, 43, r2, r3, r4, r5]) - hV (keyB [17, 43, r2, r3, r4, r5]) + FzF zq [17, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_43 = true := by decide +kernel
  simp only [chkB17_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 44, r2, r3, r4, r5]) - hH (keyL [17, 44, r2, r3, r4, r5]) +
      hV (keyT [17, 44, r2, r3, r4, r5]) - hV (keyB [17, 44, r2, r3, r4, r5]) + FzF zq [17, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_44 :
    ∀ r2, r2 < 64 → allowed (code3 17 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 44, r2, r3, r4, r5]) - hH (keyL [17, 44, r2, r3, r4, r5]) +
      hV (keyT [17, 44, r2, r3, r4, r5]) - hV (keyB [17, 44, r2, r3, r4, r5]) + FzF zq [17, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_44 = true := by decide +kernel
  simp only [chkB17_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 45, r2, r3, r4, r5]) - hH (keyL [17, 45, r2, r3, r4, r5]) +
      hV (keyT [17, 45, r2, r3, r4, r5]) - hV (keyB [17, 45, r2, r3, r4, r5]) + FzF zq [17, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_45 :
    ∀ r2, r2 < 64 → allowed (code3 17 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 45, r2, r3, r4, r5]) - hH (keyL [17, 45, r2, r3, r4, r5]) +
      hV (keyT [17, 45, r2, r3, r4, r5]) - hV (keyB [17, 45, r2, r3, r4, r5]) + FzF zq [17, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_45 = true := by decide +kernel
  simp only [chkB17_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 46, r2, r3, r4, r5]) - hH (keyL [17, 46, r2, r3, r4, r5]) +
      hV (keyT [17, 46, r2, r3, r4, r5]) - hV (keyB [17, 46, r2, r3, r4, r5]) + FzF zq [17, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_46 :
    ∀ r2, r2 < 64 → allowed (code3 17 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 46, r2, r3, r4, r5]) - hH (keyL [17, 46, r2, r3, r4, r5]) +
      hV (keyT [17, 46, r2, r3, r4, r5]) - hV (keyB [17, 46, r2, r3, r4, r5]) + FzF zq [17, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_46 = true := by decide +kernel
  simp only [chkB17_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 47, r2, r3, r4, r5]) - hH (keyL [17, 47, r2, r3, r4, r5]) +
      hV (keyT [17, 47, r2, r3, r4, r5]) - hV (keyB [17, 47, r2, r3, r4, r5]) + FzF zq [17, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_47 :
    ∀ r2, r2 < 64 → allowed (code3 17 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 47, r2, r3, r4, r5]) - hH (keyL [17, 47, r2, r3, r4, r5]) +
      hV (keyT [17, 47, r2, r3, r4, r5]) - hV (keyB [17, 47, r2, r3, r4, r5]) + FzF zq [17, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_47 = true := by decide +kernel
  simp only [chkB17_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 48, r2, r3, r4, r5]) - hH (keyL [17, 48, r2, r3, r4, r5]) +
      hV (keyT [17, 48, r2, r3, r4, r5]) - hV (keyB [17, 48, r2, r3, r4, r5]) + FzF zq [17, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_48 :
    ∀ r2, r2 < 64 → allowed (code3 17 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 48, r2, r3, r4, r5]) - hH (keyL [17, 48, r2, r3, r4, r5]) +
      hV (keyT [17, 48, r2, r3, r4, r5]) - hV (keyB [17, 48, r2, r3, r4, r5]) + FzF zq [17, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_48 = true := by decide +kernel
  simp only [chkB17_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 49, r2, r3, r4, r5]) - hH (keyL [17, 49, r2, r3, r4, r5]) +
      hV (keyT [17, 49, r2, r3, r4, r5]) - hV (keyB [17, 49, r2, r3, r4, r5]) + FzF zq [17, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_49 :
    ∀ r2, r2 < 64 → allowed (code3 17 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 49, r2, r3, r4, r5]) - hH (keyL [17, 49, r2, r3, r4, r5]) +
      hV (keyT [17, 49, r2, r3, r4, r5]) - hV (keyB [17, 49, r2, r3, r4, r5]) + FzF zq [17, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_49 = true := by decide +kernel
  simp only [chkB17_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 50, r2, r3, r4, r5]) - hH (keyL [17, 50, r2, r3, r4, r5]) +
      hV (keyT [17, 50, r2, r3, r4, r5]) - hV (keyB [17, 50, r2, r3, r4, r5]) + FzF zq [17, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_50 :
    ∀ r2, r2 < 64 → allowed (code3 17 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 50, r2, r3, r4, r5]) - hH (keyL [17, 50, r2, r3, r4, r5]) +
      hV (keyT [17, 50, r2, r3, r4, r5]) - hV (keyB [17, 50, r2, r3, r4, r5]) + FzF zq [17, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_50 = true := by decide +kernel
  simp only [chkB17_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 51, r2, r3, r4, r5]) - hH (keyL [17, 51, r2, r3, r4, r5]) +
      hV (keyT [17, 51, r2, r3, r4, r5]) - hV (keyB [17, 51, r2, r3, r4, r5]) + FzF zq [17, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_51 :
    ∀ r2, r2 < 64 → allowed (code3 17 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 51, r2, r3, r4, r5]) - hH (keyL [17, 51, r2, r3, r4, r5]) +
      hV (keyT [17, 51, r2, r3, r4, r5]) - hV (keyB [17, 51, r2, r3, r4, r5]) + FzF zq [17, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_51 = true := by decide +kernel
  simp only [chkB17_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 52, r2, r3, r4, r5]) - hH (keyL [17, 52, r2, r3, r4, r5]) +
      hV (keyT [17, 52, r2, r3, r4, r5]) - hV (keyB [17, 52, r2, r3, r4, r5]) + FzF zq [17, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_52 :
    ∀ r2, r2 < 64 → allowed (code3 17 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 52, r2, r3, r4, r5]) - hH (keyL [17, 52, r2, r3, r4, r5]) +
      hV (keyT [17, 52, r2, r3, r4, r5]) - hV (keyB [17, 52, r2, r3, r4, r5]) + FzF zq [17, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_52 = true := by decide +kernel
  simp only [chkB17_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 53, r2, r3, r4, r5]) - hH (keyL [17, 53, r2, r3, r4, r5]) +
      hV (keyT [17, 53, r2, r3, r4, r5]) - hV (keyB [17, 53, r2, r3, r4, r5]) + FzF zq [17, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_53 :
    ∀ r2, r2 < 64 → allowed (code3 17 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 53, r2, r3, r4, r5]) - hH (keyL [17, 53, r2, r3, r4, r5]) +
      hV (keyT [17, 53, r2, r3, r4, r5]) - hV (keyB [17, 53, r2, r3, r4, r5]) + FzF zq [17, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_53 = true := by decide +kernel
  simp only [chkB17_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 54, r2, r3, r4, r5]) - hH (keyL [17, 54, r2, r3, r4, r5]) +
      hV (keyT [17, 54, r2, r3, r4, r5]) - hV (keyB [17, 54, r2, r3, r4, r5]) + FzF zq [17, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_54 :
    ∀ r2, r2 < 64 → allowed (code3 17 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 54, r2, r3, r4, r5]) - hH (keyL [17, 54, r2, r3, r4, r5]) +
      hV (keyT [17, 54, r2, r3, r4, r5]) - hV (keyB [17, 54, r2, r3, r4, r5]) + FzF zq [17, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_54 = true := by decide +kernel
  simp only [chkB17_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 55, r2, r3, r4, r5]) - hH (keyL [17, 55, r2, r3, r4, r5]) +
      hV (keyT [17, 55, r2, r3, r4, r5]) - hV (keyB [17, 55, r2, r3, r4, r5]) + FzF zq [17, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_55 :
    ∀ r2, r2 < 64 → allowed (code3 17 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 55, r2, r3, r4, r5]) - hH (keyL [17, 55, r2, r3, r4, r5]) +
      hV (keyT [17, 55, r2, r3, r4, r5]) - hV (keyB [17, 55, r2, r3, r4, r5]) + FzF zq [17, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_55 = true := by decide +kernel
  simp only [chkB17_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 56, r2, r3, r4, r5]) - hH (keyL [17, 56, r2, r3, r4, r5]) +
      hV (keyT [17, 56, r2, r3, r4, r5]) - hV (keyB [17, 56, r2, r3, r4, r5]) + FzF zq [17, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_56 :
    ∀ r2, r2 < 64 → allowed (code3 17 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 56, r2, r3, r4, r5]) - hH (keyL [17, 56, r2, r3, r4, r5]) +
      hV (keyT [17, 56, r2, r3, r4, r5]) - hV (keyB [17, 56, r2, r3, r4, r5]) + FzF zq [17, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_56 = true := by decide +kernel
  simp only [chkB17_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 57, r2, r3, r4, r5]) - hH (keyL [17, 57, r2, r3, r4, r5]) +
      hV (keyT [17, 57, r2, r3, r4, r5]) - hV (keyB [17, 57, r2, r3, r4, r5]) + FzF zq [17, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_57 :
    ∀ r2, r2 < 64 → allowed (code3 17 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 57, r2, r3, r4, r5]) - hH (keyL [17, 57, r2, r3, r4, r5]) +
      hV (keyT [17, 57, r2, r3, r4, r5]) - hV (keyB [17, 57, r2, r3, r4, r5]) + FzF zq [17, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_57 = true := by decide +kernel
  simp only [chkB17_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 58, r2, r3, r4, r5]) - hH (keyL [17, 58, r2, r3, r4, r5]) +
      hV (keyT [17, 58, r2, r3, r4, r5]) - hV (keyB [17, 58, r2, r3, r4, r5]) + FzF zq [17, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_58 :
    ∀ r2, r2 < 64 → allowed (code3 17 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 58, r2, r3, r4, r5]) - hH (keyL [17, 58, r2, r3, r4, r5]) +
      hV (keyT [17, 58, r2, r3, r4, r5]) - hV (keyB [17, 58, r2, r3, r4, r5]) + FzF zq [17, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_58 = true := by decide +kernel
  simp only [chkB17_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 59, r2, r3, r4, r5]) - hH (keyL [17, 59, r2, r3, r4, r5]) +
      hV (keyT [17, 59, r2, r3, r4, r5]) - hV (keyB [17, 59, r2, r3, r4, r5]) + FzF zq [17, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_59 :
    ∀ r2, r2 < 64 → allowed (code3 17 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 59, r2, r3, r4, r5]) - hH (keyL [17, 59, r2, r3, r4, r5]) +
      hV (keyT [17, 59, r2, r3, r4, r5]) - hV (keyB [17, 59, r2, r3, r4, r5]) + FzF zq [17, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_59 = true := by decide +kernel
  simp only [chkB17_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 60, r2, r3, r4, r5]) - hH (keyL [17, 60, r2, r3, r4, r5]) +
      hV (keyT [17, 60, r2, r3, r4, r5]) - hV (keyB [17, 60, r2, r3, r4, r5]) + FzF zq [17, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_60 :
    ∀ r2, r2 < 64 → allowed (code3 17 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 60, r2, r3, r4, r5]) - hH (keyL [17, 60, r2, r3, r4, r5]) +
      hV (keyT [17, 60, r2, r3, r4, r5]) - hV (keyB [17, 60, r2, r3, r4, r5]) + FzF zq [17, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_60 = true := by decide +kernel
  simp only [chkB17_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 61, r2, r3, r4, r5]) - hH (keyL [17, 61, r2, r3, r4, r5]) +
      hV (keyT [17, 61, r2, r3, r4, r5]) - hV (keyB [17, 61, r2, r3, r4, r5]) + FzF zq [17, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_61 :
    ∀ r2, r2 < 64 → allowed (code3 17 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 61, r2, r3, r4, r5]) - hH (keyL [17, 61, r2, r3, r4, r5]) +
      hV (keyT [17, 61, r2, r3, r4, r5]) - hV (keyB [17, 61, r2, r3, r4, r5]) + FzF zq [17, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_61 = true := by decide +kernel
  simp only [chkB17_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 62, r2, r3, r4, r5]) - hH (keyL [17, 62, r2, r3, r4, r5]) +
      hV (keyT [17, 62, r2, r3, r4, r5]) - hV (keyB [17, 62, r2, r3, r4, r5]) + FzF zq [17, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_62 :
    ∀ r2, r2 < 64 → allowed (code3 17 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 62, r2, r3, r4, r5]) - hH (keyL [17, 62, r2, r3, r4, r5]) +
      hV (keyT [17, 62, r2, r3, r4, r5]) - hV (keyB [17, 62, r2, r3, r4, r5]) + FzF zq [17, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_62 = true := by decide +kernel
  simp only [chkB17_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB17_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 17 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [17, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 63, r2, r3, r4, r5]) - hH (keyL [17, 63, r2, r3, r4, r5]) +
      hV (keyT [17, 63, r2, r3, r4, r5]) - hV (keyB [17, 63, r2, r3, r4, r5]) + FzF zq [17, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk17_63 :
    ∀ r2, r2 < 64 → allowed (code3 17 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, 63, r2, r3, r4, r5]) - hH (keyL [17, 63, r2, r3, r4, r5]) +
      hV (keyT [17, 63, r2, r3, r4, r5]) - hV (keyB [17, 63, r2, r3, r4, r5]) + FzF zq [17, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB17_63 = true := by decide +kernel
  simp only [chkB17_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 17 satisfies the certificate inequality. -/
theorem chk17 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 17 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [17, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [17, r1, r2, r3, r4, r5]) - hH (keyL [17, r1, r2, r3, r4, r5]) +
      hV (keyT [17, r1, r2, r3, r4, r5]) - hV (keyB [17, r1, r2, r3, r4, r5]) + FzF zq [17, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk17_0
  · exact chk17_1
  · exact chk17_2
  · exact chk17_3
  · exact chk17_4
  · exact chk17_5
  · exact chk17_6
  · exact chk17_7
  · exact chk17_8
  · exact chk17_9
  · exact chk17_10
  · exact chk17_11
  · exact chk17_12
  · exact chk17_13
  · exact chk17_14
  · exact chk17_15
  · exact chk17_16
  · exact chk17_17
  · exact chk17_18
  · exact chk17_19
  · exact chk17_20
  · exact chk17_21
  · exact chk17_22
  · exact chk17_23
  · exact chk17_24
  · exact chk17_25
  · exact chk17_26
  · exact chk17_27
  · exact chk17_28
  · exact chk17_29
  · exact chk17_30
  · exact chk17_31
  · exact chk17_32
  · exact chk17_33
  · exact chk17_34
  · exact chk17_35
  · exact chk17_36
  · exact chk17_37
  · exact chk17_38
  · exact chk17_39
  · exact chk17_40
  · exact chk17_41
  · exact chk17_42
  · exact chk17_43
  · exact chk17_44
  · exact chk17_45
  · exact chk17_46
  · exact chk17_47
  · exact chk17_48
  · exact chk17_49
  · exact chk17_50
  · exact chk17_51
  · exact chk17_52
  · exact chk17_53
  · exact chk17_54
  · exact chk17_55
  · exact chk17_56
  · exact chk17_57
  · exact chk17_58
  · exact chk17_59
  · exact chk17_60
  · exact chk17_61
  · exact chk17_62
  · exact chk17_63

end ThinCoupled.Proto6
