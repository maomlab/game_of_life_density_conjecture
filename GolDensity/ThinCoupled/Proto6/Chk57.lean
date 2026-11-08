import GolDensity.ThinCoupled.Proto6.Tables
import GolDensity.ThinCoupled.Fast

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.Proto6
open ThinCoupled

noncomputable def chkB57_0 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 0 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 0 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 0, r2, r3, r4, r5]) - hH (keyL [57, 0, r2, r3, r4, r5]) +
      hV (keyT [57, 0, r2, r3, r4, r5]) - hV (keyB [57, 0, r2, r3, r4, r5]) + FzF zq [57, 0, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_0 :
    ∀ r2, r2 < 64 → allowed (code3 57 0 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 0 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 0, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 0, r2, r3, r4, r5]) - hH (keyL [57, 0, r2, r3, r4, r5]) +
      hV (keyT [57, 0, r2, r3, r4, r5]) - hV (keyB [57, 0, r2, r3, r4, r5]) + FzF zq [57, 0, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_0 = true := by decide +kernel
  simp only [chkB57_0, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_1 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 1 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 1 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 1, r2, r3, r4, r5]) - hH (keyL [57, 1, r2, r3, r4, r5]) +
      hV (keyT [57, 1, r2, r3, r4, r5]) - hV (keyB [57, 1, r2, r3, r4, r5]) + FzF zq [57, 1, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_1 :
    ∀ r2, r2 < 64 → allowed (code3 57 1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 1, r2, r3, r4, r5]) - hH (keyL [57, 1, r2, r3, r4, r5]) +
      hV (keyT [57, 1, r2, r3, r4, r5]) - hV (keyB [57, 1, r2, r3, r4, r5]) + FzF zq [57, 1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_1 = true := by decide +kernel
  simp only [chkB57_1, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_2 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 2 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 2 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 2, r2, r3, r4, r5]) - hH (keyL [57, 2, r2, r3, r4, r5]) +
      hV (keyT [57, 2, r2, r3, r4, r5]) - hV (keyB [57, 2, r2, r3, r4, r5]) + FzF zq [57, 2, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_2 :
    ∀ r2, r2 < 64 → allowed (code3 57 2 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 2 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 2, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 2, r2, r3, r4, r5]) - hH (keyL [57, 2, r2, r3, r4, r5]) +
      hV (keyT [57, 2, r2, r3, r4, r5]) - hV (keyB [57, 2, r2, r3, r4, r5]) + FzF zq [57, 2, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_2 = true := by decide +kernel
  simp only [chkB57_2, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_3 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 3 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 3 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 3, r2, r3, r4, r5]) - hH (keyL [57, 3, r2, r3, r4, r5]) +
      hV (keyT [57, 3, r2, r3, r4, r5]) - hV (keyB [57, 3, r2, r3, r4, r5]) + FzF zq [57, 3, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_3 :
    ∀ r2, r2 < 64 → allowed (code3 57 3 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 3 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 3, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 3, r2, r3, r4, r5]) - hH (keyL [57, 3, r2, r3, r4, r5]) +
      hV (keyT [57, 3, r2, r3, r4, r5]) - hV (keyB [57, 3, r2, r3, r4, r5]) + FzF zq [57, 3, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_3 = true := by decide +kernel
  simp only [chkB57_3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_4 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 4 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 4 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 4, r2, r3, r4, r5]) - hH (keyL [57, 4, r2, r3, r4, r5]) +
      hV (keyT [57, 4, r2, r3, r4, r5]) - hV (keyB [57, 4, r2, r3, r4, r5]) + FzF zq [57, 4, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_4 :
    ∀ r2, r2 < 64 → allowed (code3 57 4 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 4 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 4, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 4, r2, r3, r4, r5]) - hH (keyL [57, 4, r2, r3, r4, r5]) +
      hV (keyT [57, 4, r2, r3, r4, r5]) - hV (keyB [57, 4, r2, r3, r4, r5]) + FzF zq [57, 4, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_4 = true := by decide +kernel
  simp only [chkB57_4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_5 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 5 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 5 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 5, r2, r3, r4, r5]) - hH (keyL [57, 5, r2, r3, r4, r5]) +
      hV (keyT [57, 5, r2, r3, r4, r5]) - hV (keyB [57, 5, r2, r3, r4, r5]) + FzF zq [57, 5, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_5 :
    ∀ r2, r2 < 64 → allowed (code3 57 5 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 5 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 5, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 5, r2, r3, r4, r5]) - hH (keyL [57, 5, r2, r3, r4, r5]) +
      hV (keyT [57, 5, r2, r3, r4, r5]) - hV (keyB [57, 5, r2, r3, r4, r5]) + FzF zq [57, 5, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_5 = true := by decide +kernel
  simp only [chkB57_5, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_6 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 6 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 6 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 6, r2, r3, r4, r5]) - hH (keyL [57, 6, r2, r3, r4, r5]) +
      hV (keyT [57, 6, r2, r3, r4, r5]) - hV (keyB [57, 6, r2, r3, r4, r5]) + FzF zq [57, 6, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_6 :
    ∀ r2, r2 < 64 → allowed (code3 57 6 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 6 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 6, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 6, r2, r3, r4, r5]) - hH (keyL [57, 6, r2, r3, r4, r5]) +
      hV (keyT [57, 6, r2, r3, r4, r5]) - hV (keyB [57, 6, r2, r3, r4, r5]) + FzF zq [57, 6, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_6 = true := by decide +kernel
  simp only [chkB57_6, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_7 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 7 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 7 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 7, r2, r3, r4, r5]) - hH (keyL [57, 7, r2, r3, r4, r5]) +
      hV (keyT [57, 7, r2, r3, r4, r5]) - hV (keyB [57, 7, r2, r3, r4, r5]) + FzF zq [57, 7, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_7 :
    ∀ r2, r2 < 64 → allowed (code3 57 7 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 7 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 7, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 7, r2, r3, r4, r5]) - hH (keyL [57, 7, r2, r3, r4, r5]) +
      hV (keyT [57, 7, r2, r3, r4, r5]) - hV (keyB [57, 7, r2, r3, r4, r5]) + FzF zq [57, 7, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_7 = true := by decide +kernel
  simp only [chkB57_7, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_8 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 8 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 8 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 8, r2, r3, r4, r5]) - hH (keyL [57, 8, r2, r3, r4, r5]) +
      hV (keyT [57, 8, r2, r3, r4, r5]) - hV (keyB [57, 8, r2, r3, r4, r5]) + FzF zq [57, 8, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_8 :
    ∀ r2, r2 < 64 → allowed (code3 57 8 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 8 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 8, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 8, r2, r3, r4, r5]) - hH (keyL [57, 8, r2, r3, r4, r5]) +
      hV (keyT [57, 8, r2, r3, r4, r5]) - hV (keyB [57, 8, r2, r3, r4, r5]) + FzF zq [57, 8, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_8 = true := by decide +kernel
  simp only [chkB57_8, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_9 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 9 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 9 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 9, r2, r3, r4, r5]) - hH (keyL [57, 9, r2, r3, r4, r5]) +
      hV (keyT [57, 9, r2, r3, r4, r5]) - hV (keyB [57, 9, r2, r3, r4, r5]) + FzF zq [57, 9, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_9 :
    ∀ r2, r2 < 64 → allowed (code3 57 9 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 9 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 9, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 9, r2, r3, r4, r5]) - hH (keyL [57, 9, r2, r3, r4, r5]) +
      hV (keyT [57, 9, r2, r3, r4, r5]) - hV (keyB [57, 9, r2, r3, r4, r5]) + FzF zq [57, 9, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_9 = true := by decide +kernel
  simp only [chkB57_9, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_10 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 10 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 10 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 10, r2, r3, r4, r5]) - hH (keyL [57, 10, r2, r3, r4, r5]) +
      hV (keyT [57, 10, r2, r3, r4, r5]) - hV (keyB [57, 10, r2, r3, r4, r5]) + FzF zq [57, 10, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_10 :
    ∀ r2, r2 < 64 → allowed (code3 57 10 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 10 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 10, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 10, r2, r3, r4, r5]) - hH (keyL [57, 10, r2, r3, r4, r5]) +
      hV (keyT [57, 10, r2, r3, r4, r5]) - hV (keyB [57, 10, r2, r3, r4, r5]) + FzF zq [57, 10, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_10 = true := by decide +kernel
  simp only [chkB57_10, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_11 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 11 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 11 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 11, r2, r3, r4, r5]) - hH (keyL [57, 11, r2, r3, r4, r5]) +
      hV (keyT [57, 11, r2, r3, r4, r5]) - hV (keyB [57, 11, r2, r3, r4, r5]) + FzF zq [57, 11, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_11 :
    ∀ r2, r2 < 64 → allowed (code3 57 11 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 11 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 11, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 11, r2, r3, r4, r5]) - hH (keyL [57, 11, r2, r3, r4, r5]) +
      hV (keyT [57, 11, r2, r3, r4, r5]) - hV (keyB [57, 11, r2, r3, r4, r5]) + FzF zq [57, 11, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_11 = true := by decide +kernel
  simp only [chkB57_11, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_12 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 12 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 12 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 12, r2, r3, r4, r5]) - hH (keyL [57, 12, r2, r3, r4, r5]) +
      hV (keyT [57, 12, r2, r3, r4, r5]) - hV (keyB [57, 12, r2, r3, r4, r5]) + FzF zq [57, 12, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_12 :
    ∀ r2, r2 < 64 → allowed (code3 57 12 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 12 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 12, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 12, r2, r3, r4, r5]) - hH (keyL [57, 12, r2, r3, r4, r5]) +
      hV (keyT [57, 12, r2, r3, r4, r5]) - hV (keyB [57, 12, r2, r3, r4, r5]) + FzF zq [57, 12, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_12 = true := by decide +kernel
  simp only [chkB57_12, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_13 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 13 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 13 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 13, r2, r3, r4, r5]) - hH (keyL [57, 13, r2, r3, r4, r5]) +
      hV (keyT [57, 13, r2, r3, r4, r5]) - hV (keyB [57, 13, r2, r3, r4, r5]) + FzF zq [57, 13, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_13 :
    ∀ r2, r2 < 64 → allowed (code3 57 13 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 13 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 13, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 13, r2, r3, r4, r5]) - hH (keyL [57, 13, r2, r3, r4, r5]) +
      hV (keyT [57, 13, r2, r3, r4, r5]) - hV (keyB [57, 13, r2, r3, r4, r5]) + FzF zq [57, 13, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_13 = true := by decide +kernel
  simp only [chkB57_13, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_14 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 14 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 14 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 14, r2, r3, r4, r5]) - hH (keyL [57, 14, r2, r3, r4, r5]) +
      hV (keyT [57, 14, r2, r3, r4, r5]) - hV (keyB [57, 14, r2, r3, r4, r5]) + FzF zq [57, 14, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_14 :
    ∀ r2, r2 < 64 → allowed (code3 57 14 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 14 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 14, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 14, r2, r3, r4, r5]) - hH (keyL [57, 14, r2, r3, r4, r5]) +
      hV (keyT [57, 14, r2, r3, r4, r5]) - hV (keyB [57, 14, r2, r3, r4, r5]) + FzF zq [57, 14, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_14 = true := by decide +kernel
  simp only [chkB57_14, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_15 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 15 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 15 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 15, r2, r3, r4, r5]) - hH (keyL [57, 15, r2, r3, r4, r5]) +
      hV (keyT [57, 15, r2, r3, r4, r5]) - hV (keyB [57, 15, r2, r3, r4, r5]) + FzF zq [57, 15, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_15 :
    ∀ r2, r2 < 64 → allowed (code3 57 15 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 15 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 15, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 15, r2, r3, r4, r5]) - hH (keyL [57, 15, r2, r3, r4, r5]) +
      hV (keyT [57, 15, r2, r3, r4, r5]) - hV (keyB [57, 15, r2, r3, r4, r5]) + FzF zq [57, 15, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_15 = true := by decide +kernel
  simp only [chkB57_15, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_16 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 16 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 16 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 16, r2, r3, r4, r5]) - hH (keyL [57, 16, r2, r3, r4, r5]) +
      hV (keyT [57, 16, r2, r3, r4, r5]) - hV (keyB [57, 16, r2, r3, r4, r5]) + FzF zq [57, 16, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_16 :
    ∀ r2, r2 < 64 → allowed (code3 57 16 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 16 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 16, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 16, r2, r3, r4, r5]) - hH (keyL [57, 16, r2, r3, r4, r5]) +
      hV (keyT [57, 16, r2, r3, r4, r5]) - hV (keyB [57, 16, r2, r3, r4, r5]) + FzF zq [57, 16, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_16 = true := by decide +kernel
  simp only [chkB57_16, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_17 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 17 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 17 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 17, r2, r3, r4, r5]) - hH (keyL [57, 17, r2, r3, r4, r5]) +
      hV (keyT [57, 17, r2, r3, r4, r5]) - hV (keyB [57, 17, r2, r3, r4, r5]) + FzF zq [57, 17, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_17 :
    ∀ r2, r2 < 64 → allowed (code3 57 17 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 17 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 17, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 17, r2, r3, r4, r5]) - hH (keyL [57, 17, r2, r3, r4, r5]) +
      hV (keyT [57, 17, r2, r3, r4, r5]) - hV (keyB [57, 17, r2, r3, r4, r5]) + FzF zq [57, 17, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_17 = true := by decide +kernel
  simp only [chkB57_17, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_18 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 18 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 18 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 18, r2, r3, r4, r5]) - hH (keyL [57, 18, r2, r3, r4, r5]) +
      hV (keyT [57, 18, r2, r3, r4, r5]) - hV (keyB [57, 18, r2, r3, r4, r5]) + FzF zq [57, 18, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_18 :
    ∀ r2, r2 < 64 → allowed (code3 57 18 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 18 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 18, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 18, r2, r3, r4, r5]) - hH (keyL [57, 18, r2, r3, r4, r5]) +
      hV (keyT [57, 18, r2, r3, r4, r5]) - hV (keyB [57, 18, r2, r3, r4, r5]) + FzF zq [57, 18, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_18 = true := by decide +kernel
  simp only [chkB57_18, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_19 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 19 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 19 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 19, r2, r3, r4, r5]) - hH (keyL [57, 19, r2, r3, r4, r5]) +
      hV (keyT [57, 19, r2, r3, r4, r5]) - hV (keyB [57, 19, r2, r3, r4, r5]) + FzF zq [57, 19, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_19 :
    ∀ r2, r2 < 64 → allowed (code3 57 19 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 19 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 19, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 19, r2, r3, r4, r5]) - hH (keyL [57, 19, r2, r3, r4, r5]) +
      hV (keyT [57, 19, r2, r3, r4, r5]) - hV (keyB [57, 19, r2, r3, r4, r5]) + FzF zq [57, 19, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_19 = true := by decide +kernel
  simp only [chkB57_19, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_20 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 20 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 20 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 20, r2, r3, r4, r5]) - hH (keyL [57, 20, r2, r3, r4, r5]) +
      hV (keyT [57, 20, r2, r3, r4, r5]) - hV (keyB [57, 20, r2, r3, r4, r5]) + FzF zq [57, 20, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_20 :
    ∀ r2, r2 < 64 → allowed (code3 57 20 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 20 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 20, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 20, r2, r3, r4, r5]) - hH (keyL [57, 20, r2, r3, r4, r5]) +
      hV (keyT [57, 20, r2, r3, r4, r5]) - hV (keyB [57, 20, r2, r3, r4, r5]) + FzF zq [57, 20, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_20 = true := by decide +kernel
  simp only [chkB57_20, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_21 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 21 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 21 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 21, r2, r3, r4, r5]) - hH (keyL [57, 21, r2, r3, r4, r5]) +
      hV (keyT [57, 21, r2, r3, r4, r5]) - hV (keyB [57, 21, r2, r3, r4, r5]) + FzF zq [57, 21, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_21 :
    ∀ r2, r2 < 64 → allowed (code3 57 21 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 21 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 21, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 21, r2, r3, r4, r5]) - hH (keyL [57, 21, r2, r3, r4, r5]) +
      hV (keyT [57, 21, r2, r3, r4, r5]) - hV (keyB [57, 21, r2, r3, r4, r5]) + FzF zq [57, 21, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_21 = true := by decide +kernel
  simp only [chkB57_21, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_22 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 22 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 22 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 22, r2, r3, r4, r5]) - hH (keyL [57, 22, r2, r3, r4, r5]) +
      hV (keyT [57, 22, r2, r3, r4, r5]) - hV (keyB [57, 22, r2, r3, r4, r5]) + FzF zq [57, 22, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_22 :
    ∀ r2, r2 < 64 → allowed (code3 57 22 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 22 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 22, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 22, r2, r3, r4, r5]) - hH (keyL [57, 22, r2, r3, r4, r5]) +
      hV (keyT [57, 22, r2, r3, r4, r5]) - hV (keyB [57, 22, r2, r3, r4, r5]) + FzF zq [57, 22, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_22 = true := by decide +kernel
  simp only [chkB57_22, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_23 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 23 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 23 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 23, r2, r3, r4, r5]) - hH (keyL [57, 23, r2, r3, r4, r5]) +
      hV (keyT [57, 23, r2, r3, r4, r5]) - hV (keyB [57, 23, r2, r3, r4, r5]) + FzF zq [57, 23, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_23 :
    ∀ r2, r2 < 64 → allowed (code3 57 23 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 23 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 23, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 23, r2, r3, r4, r5]) - hH (keyL [57, 23, r2, r3, r4, r5]) +
      hV (keyT [57, 23, r2, r3, r4, r5]) - hV (keyB [57, 23, r2, r3, r4, r5]) + FzF zq [57, 23, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_23 = true := by decide +kernel
  simp only [chkB57_23, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_24 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 24 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 24 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 24, r2, r3, r4, r5]) - hH (keyL [57, 24, r2, r3, r4, r5]) +
      hV (keyT [57, 24, r2, r3, r4, r5]) - hV (keyB [57, 24, r2, r3, r4, r5]) + FzF zq [57, 24, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_24 :
    ∀ r2, r2 < 64 → allowed (code3 57 24 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 24 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 24, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 24, r2, r3, r4, r5]) - hH (keyL [57, 24, r2, r3, r4, r5]) +
      hV (keyT [57, 24, r2, r3, r4, r5]) - hV (keyB [57, 24, r2, r3, r4, r5]) + FzF zq [57, 24, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_24 = true := by decide +kernel
  simp only [chkB57_24, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_25 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 25 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 25 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 25, r2, r3, r4, r5]) - hH (keyL [57, 25, r2, r3, r4, r5]) +
      hV (keyT [57, 25, r2, r3, r4, r5]) - hV (keyB [57, 25, r2, r3, r4, r5]) + FzF zq [57, 25, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_25 :
    ∀ r2, r2 < 64 → allowed (code3 57 25 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 25 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 25, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 25, r2, r3, r4, r5]) - hH (keyL [57, 25, r2, r3, r4, r5]) +
      hV (keyT [57, 25, r2, r3, r4, r5]) - hV (keyB [57, 25, r2, r3, r4, r5]) + FzF zq [57, 25, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_25 = true := by decide +kernel
  simp only [chkB57_25, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_26 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 26 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 26 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 26, r2, r3, r4, r5]) - hH (keyL [57, 26, r2, r3, r4, r5]) +
      hV (keyT [57, 26, r2, r3, r4, r5]) - hV (keyB [57, 26, r2, r3, r4, r5]) + FzF zq [57, 26, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_26 :
    ∀ r2, r2 < 64 → allowed (code3 57 26 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 26 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 26, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 26, r2, r3, r4, r5]) - hH (keyL [57, 26, r2, r3, r4, r5]) +
      hV (keyT [57, 26, r2, r3, r4, r5]) - hV (keyB [57, 26, r2, r3, r4, r5]) + FzF zq [57, 26, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_26 = true := by decide +kernel
  simp only [chkB57_26, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_27 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 27 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 27 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 27, r2, r3, r4, r5]) - hH (keyL [57, 27, r2, r3, r4, r5]) +
      hV (keyT [57, 27, r2, r3, r4, r5]) - hV (keyB [57, 27, r2, r3, r4, r5]) + FzF zq [57, 27, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_27 :
    ∀ r2, r2 < 64 → allowed (code3 57 27 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 27 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 27, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 27, r2, r3, r4, r5]) - hH (keyL [57, 27, r2, r3, r4, r5]) +
      hV (keyT [57, 27, r2, r3, r4, r5]) - hV (keyB [57, 27, r2, r3, r4, r5]) + FzF zq [57, 27, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_27 = true := by decide +kernel
  simp only [chkB57_27, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_28 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 28 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 28 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 28, r2, r3, r4, r5]) - hH (keyL [57, 28, r2, r3, r4, r5]) +
      hV (keyT [57, 28, r2, r3, r4, r5]) - hV (keyB [57, 28, r2, r3, r4, r5]) + FzF zq [57, 28, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_28 :
    ∀ r2, r2 < 64 → allowed (code3 57 28 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 28 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 28, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 28, r2, r3, r4, r5]) - hH (keyL [57, 28, r2, r3, r4, r5]) +
      hV (keyT [57, 28, r2, r3, r4, r5]) - hV (keyB [57, 28, r2, r3, r4, r5]) + FzF zq [57, 28, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_28 = true := by decide +kernel
  simp only [chkB57_28, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_29 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 29 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 29 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 29, r2, r3, r4, r5]) - hH (keyL [57, 29, r2, r3, r4, r5]) +
      hV (keyT [57, 29, r2, r3, r4, r5]) - hV (keyB [57, 29, r2, r3, r4, r5]) + FzF zq [57, 29, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_29 :
    ∀ r2, r2 < 64 → allowed (code3 57 29 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 29 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 29, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 29, r2, r3, r4, r5]) - hH (keyL [57, 29, r2, r3, r4, r5]) +
      hV (keyT [57, 29, r2, r3, r4, r5]) - hV (keyB [57, 29, r2, r3, r4, r5]) + FzF zq [57, 29, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_29 = true := by decide +kernel
  simp only [chkB57_29, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_30 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 30 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 30 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 30, r2, r3, r4, r5]) - hH (keyL [57, 30, r2, r3, r4, r5]) +
      hV (keyT [57, 30, r2, r3, r4, r5]) - hV (keyB [57, 30, r2, r3, r4, r5]) + FzF zq [57, 30, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_30 :
    ∀ r2, r2 < 64 → allowed (code3 57 30 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 30 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 30, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 30, r2, r3, r4, r5]) - hH (keyL [57, 30, r2, r3, r4, r5]) +
      hV (keyT [57, 30, r2, r3, r4, r5]) - hV (keyB [57, 30, r2, r3, r4, r5]) + FzF zq [57, 30, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_30 = true := by decide +kernel
  simp only [chkB57_30, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_31 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 31 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 31 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 31, r2, r3, r4, r5]) - hH (keyL [57, 31, r2, r3, r4, r5]) +
      hV (keyT [57, 31, r2, r3, r4, r5]) - hV (keyB [57, 31, r2, r3, r4, r5]) + FzF zq [57, 31, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_31 :
    ∀ r2, r2 < 64 → allowed (code3 57 31 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 31 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 31, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 31, r2, r3, r4, r5]) - hH (keyL [57, 31, r2, r3, r4, r5]) +
      hV (keyT [57, 31, r2, r3, r4, r5]) - hV (keyB [57, 31, r2, r3, r4, r5]) + FzF zq [57, 31, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_31 = true := by decide +kernel
  simp only [chkB57_31, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_32 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 32 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 32 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 32, r2, r3, r4, r5]) - hH (keyL [57, 32, r2, r3, r4, r5]) +
      hV (keyT [57, 32, r2, r3, r4, r5]) - hV (keyB [57, 32, r2, r3, r4, r5]) + FzF zq [57, 32, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_32 :
    ∀ r2, r2 < 64 → allowed (code3 57 32 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 32 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 32, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 32, r2, r3, r4, r5]) - hH (keyL [57, 32, r2, r3, r4, r5]) +
      hV (keyT [57, 32, r2, r3, r4, r5]) - hV (keyB [57, 32, r2, r3, r4, r5]) + FzF zq [57, 32, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_32 = true := by decide +kernel
  simp only [chkB57_32, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_33 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 33 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 33 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 33, r2, r3, r4, r5]) - hH (keyL [57, 33, r2, r3, r4, r5]) +
      hV (keyT [57, 33, r2, r3, r4, r5]) - hV (keyB [57, 33, r2, r3, r4, r5]) + FzF zq [57, 33, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_33 :
    ∀ r2, r2 < 64 → allowed (code3 57 33 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 33 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 33, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 33, r2, r3, r4, r5]) - hH (keyL [57, 33, r2, r3, r4, r5]) +
      hV (keyT [57, 33, r2, r3, r4, r5]) - hV (keyB [57, 33, r2, r3, r4, r5]) + FzF zq [57, 33, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_33 = true := by decide +kernel
  simp only [chkB57_33, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_34 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 34 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 34 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 34, r2, r3, r4, r5]) - hH (keyL [57, 34, r2, r3, r4, r5]) +
      hV (keyT [57, 34, r2, r3, r4, r5]) - hV (keyB [57, 34, r2, r3, r4, r5]) + FzF zq [57, 34, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_34 :
    ∀ r2, r2 < 64 → allowed (code3 57 34 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 34 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 34, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 34, r2, r3, r4, r5]) - hH (keyL [57, 34, r2, r3, r4, r5]) +
      hV (keyT [57, 34, r2, r3, r4, r5]) - hV (keyB [57, 34, r2, r3, r4, r5]) + FzF zq [57, 34, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_34 = true := by decide +kernel
  simp only [chkB57_34, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_35 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 35 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 35 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 35, r2, r3, r4, r5]) - hH (keyL [57, 35, r2, r3, r4, r5]) +
      hV (keyT [57, 35, r2, r3, r4, r5]) - hV (keyB [57, 35, r2, r3, r4, r5]) + FzF zq [57, 35, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_35 :
    ∀ r2, r2 < 64 → allowed (code3 57 35 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 35 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 35, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 35, r2, r3, r4, r5]) - hH (keyL [57, 35, r2, r3, r4, r5]) +
      hV (keyT [57, 35, r2, r3, r4, r5]) - hV (keyB [57, 35, r2, r3, r4, r5]) + FzF zq [57, 35, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_35 = true := by decide +kernel
  simp only [chkB57_35, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_36 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 36 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 36 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 36, r2, r3, r4, r5]) - hH (keyL [57, 36, r2, r3, r4, r5]) +
      hV (keyT [57, 36, r2, r3, r4, r5]) - hV (keyB [57, 36, r2, r3, r4, r5]) + FzF zq [57, 36, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_36 :
    ∀ r2, r2 < 64 → allowed (code3 57 36 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 36 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 36, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 36, r2, r3, r4, r5]) - hH (keyL [57, 36, r2, r3, r4, r5]) +
      hV (keyT [57, 36, r2, r3, r4, r5]) - hV (keyB [57, 36, r2, r3, r4, r5]) + FzF zq [57, 36, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_36 = true := by decide +kernel
  simp only [chkB57_36, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_37 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 37 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 37 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 37, r2, r3, r4, r5]) - hH (keyL [57, 37, r2, r3, r4, r5]) +
      hV (keyT [57, 37, r2, r3, r4, r5]) - hV (keyB [57, 37, r2, r3, r4, r5]) + FzF zq [57, 37, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_37 :
    ∀ r2, r2 < 64 → allowed (code3 57 37 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 37 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 37, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 37, r2, r3, r4, r5]) - hH (keyL [57, 37, r2, r3, r4, r5]) +
      hV (keyT [57, 37, r2, r3, r4, r5]) - hV (keyB [57, 37, r2, r3, r4, r5]) + FzF zq [57, 37, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_37 = true := by decide +kernel
  simp only [chkB57_37, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_38 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 38 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 38 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 38, r2, r3, r4, r5]) - hH (keyL [57, 38, r2, r3, r4, r5]) +
      hV (keyT [57, 38, r2, r3, r4, r5]) - hV (keyB [57, 38, r2, r3, r4, r5]) + FzF zq [57, 38, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_38 :
    ∀ r2, r2 < 64 → allowed (code3 57 38 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 38 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 38, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 38, r2, r3, r4, r5]) - hH (keyL [57, 38, r2, r3, r4, r5]) +
      hV (keyT [57, 38, r2, r3, r4, r5]) - hV (keyB [57, 38, r2, r3, r4, r5]) + FzF zq [57, 38, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_38 = true := by decide +kernel
  simp only [chkB57_38, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_39 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 39 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 39 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 39, r2, r3, r4, r5]) - hH (keyL [57, 39, r2, r3, r4, r5]) +
      hV (keyT [57, 39, r2, r3, r4, r5]) - hV (keyB [57, 39, r2, r3, r4, r5]) + FzF zq [57, 39, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_39 :
    ∀ r2, r2 < 64 → allowed (code3 57 39 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 39 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 39, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 39, r2, r3, r4, r5]) - hH (keyL [57, 39, r2, r3, r4, r5]) +
      hV (keyT [57, 39, r2, r3, r4, r5]) - hV (keyB [57, 39, r2, r3, r4, r5]) + FzF zq [57, 39, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_39 = true := by decide +kernel
  simp only [chkB57_39, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_40 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 40 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 40 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 40, r2, r3, r4, r5]) - hH (keyL [57, 40, r2, r3, r4, r5]) +
      hV (keyT [57, 40, r2, r3, r4, r5]) - hV (keyB [57, 40, r2, r3, r4, r5]) + FzF zq [57, 40, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_40 :
    ∀ r2, r2 < 64 → allowed (code3 57 40 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 40 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 40, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 40, r2, r3, r4, r5]) - hH (keyL [57, 40, r2, r3, r4, r5]) +
      hV (keyT [57, 40, r2, r3, r4, r5]) - hV (keyB [57, 40, r2, r3, r4, r5]) + FzF zq [57, 40, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_40 = true := by decide +kernel
  simp only [chkB57_40, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_41 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 41 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 41 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 41, r2, r3, r4, r5]) - hH (keyL [57, 41, r2, r3, r4, r5]) +
      hV (keyT [57, 41, r2, r3, r4, r5]) - hV (keyB [57, 41, r2, r3, r4, r5]) + FzF zq [57, 41, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_41 :
    ∀ r2, r2 < 64 → allowed (code3 57 41 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 41 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 41, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 41, r2, r3, r4, r5]) - hH (keyL [57, 41, r2, r3, r4, r5]) +
      hV (keyT [57, 41, r2, r3, r4, r5]) - hV (keyB [57, 41, r2, r3, r4, r5]) + FzF zq [57, 41, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_41 = true := by decide +kernel
  simp only [chkB57_41, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_42 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 42 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 42 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 42, r2, r3, r4, r5]) - hH (keyL [57, 42, r2, r3, r4, r5]) +
      hV (keyT [57, 42, r2, r3, r4, r5]) - hV (keyB [57, 42, r2, r3, r4, r5]) + FzF zq [57, 42, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_42 :
    ∀ r2, r2 < 64 → allowed (code3 57 42 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 42 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 42, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 42, r2, r3, r4, r5]) - hH (keyL [57, 42, r2, r3, r4, r5]) +
      hV (keyT [57, 42, r2, r3, r4, r5]) - hV (keyB [57, 42, r2, r3, r4, r5]) + FzF zq [57, 42, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_42 = true := by decide +kernel
  simp only [chkB57_42, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_43 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 43 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 43 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 43, r2, r3, r4, r5]) - hH (keyL [57, 43, r2, r3, r4, r5]) +
      hV (keyT [57, 43, r2, r3, r4, r5]) - hV (keyB [57, 43, r2, r3, r4, r5]) + FzF zq [57, 43, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_43 :
    ∀ r2, r2 < 64 → allowed (code3 57 43 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 43 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 43, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 43, r2, r3, r4, r5]) - hH (keyL [57, 43, r2, r3, r4, r5]) +
      hV (keyT [57, 43, r2, r3, r4, r5]) - hV (keyB [57, 43, r2, r3, r4, r5]) + FzF zq [57, 43, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_43 = true := by decide +kernel
  simp only [chkB57_43, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_44 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 44 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 44 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 44, r2, r3, r4, r5]) - hH (keyL [57, 44, r2, r3, r4, r5]) +
      hV (keyT [57, 44, r2, r3, r4, r5]) - hV (keyB [57, 44, r2, r3, r4, r5]) + FzF zq [57, 44, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_44 :
    ∀ r2, r2 < 64 → allowed (code3 57 44 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 44 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 44, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 44, r2, r3, r4, r5]) - hH (keyL [57, 44, r2, r3, r4, r5]) +
      hV (keyT [57, 44, r2, r3, r4, r5]) - hV (keyB [57, 44, r2, r3, r4, r5]) + FzF zq [57, 44, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_44 = true := by decide +kernel
  simp only [chkB57_44, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_45 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 45 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 45 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 45, r2, r3, r4, r5]) - hH (keyL [57, 45, r2, r3, r4, r5]) +
      hV (keyT [57, 45, r2, r3, r4, r5]) - hV (keyB [57, 45, r2, r3, r4, r5]) + FzF zq [57, 45, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_45 :
    ∀ r2, r2 < 64 → allowed (code3 57 45 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 45 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 45, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 45, r2, r3, r4, r5]) - hH (keyL [57, 45, r2, r3, r4, r5]) +
      hV (keyT [57, 45, r2, r3, r4, r5]) - hV (keyB [57, 45, r2, r3, r4, r5]) + FzF zq [57, 45, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_45 = true := by decide +kernel
  simp only [chkB57_45, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_46 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 46 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 46 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 46, r2, r3, r4, r5]) - hH (keyL [57, 46, r2, r3, r4, r5]) +
      hV (keyT [57, 46, r2, r3, r4, r5]) - hV (keyB [57, 46, r2, r3, r4, r5]) + FzF zq [57, 46, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_46 :
    ∀ r2, r2 < 64 → allowed (code3 57 46 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 46 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 46, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 46, r2, r3, r4, r5]) - hH (keyL [57, 46, r2, r3, r4, r5]) +
      hV (keyT [57, 46, r2, r3, r4, r5]) - hV (keyB [57, 46, r2, r3, r4, r5]) + FzF zq [57, 46, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_46 = true := by decide +kernel
  simp only [chkB57_46, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_47 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 47 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 47 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 47, r2, r3, r4, r5]) - hH (keyL [57, 47, r2, r3, r4, r5]) +
      hV (keyT [57, 47, r2, r3, r4, r5]) - hV (keyB [57, 47, r2, r3, r4, r5]) + FzF zq [57, 47, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_47 :
    ∀ r2, r2 < 64 → allowed (code3 57 47 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 47 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 47, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 47, r2, r3, r4, r5]) - hH (keyL [57, 47, r2, r3, r4, r5]) +
      hV (keyT [57, 47, r2, r3, r4, r5]) - hV (keyB [57, 47, r2, r3, r4, r5]) + FzF zq [57, 47, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_47 = true := by decide +kernel
  simp only [chkB57_47, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_48 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 48 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 48 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 48, r2, r3, r4, r5]) - hH (keyL [57, 48, r2, r3, r4, r5]) +
      hV (keyT [57, 48, r2, r3, r4, r5]) - hV (keyB [57, 48, r2, r3, r4, r5]) + FzF zq [57, 48, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_48 :
    ∀ r2, r2 < 64 → allowed (code3 57 48 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 48 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 48, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 48, r2, r3, r4, r5]) - hH (keyL [57, 48, r2, r3, r4, r5]) +
      hV (keyT [57, 48, r2, r3, r4, r5]) - hV (keyB [57, 48, r2, r3, r4, r5]) + FzF zq [57, 48, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_48 = true := by decide +kernel
  simp only [chkB57_48, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_49 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 49 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 49 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 49, r2, r3, r4, r5]) - hH (keyL [57, 49, r2, r3, r4, r5]) +
      hV (keyT [57, 49, r2, r3, r4, r5]) - hV (keyB [57, 49, r2, r3, r4, r5]) + FzF zq [57, 49, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_49 :
    ∀ r2, r2 < 64 → allowed (code3 57 49 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 49 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 49, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 49, r2, r3, r4, r5]) - hH (keyL [57, 49, r2, r3, r4, r5]) +
      hV (keyT [57, 49, r2, r3, r4, r5]) - hV (keyB [57, 49, r2, r3, r4, r5]) + FzF zq [57, 49, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_49 = true := by decide +kernel
  simp only [chkB57_49, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_50 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 50 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 50 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 50, r2, r3, r4, r5]) - hH (keyL [57, 50, r2, r3, r4, r5]) +
      hV (keyT [57, 50, r2, r3, r4, r5]) - hV (keyB [57, 50, r2, r3, r4, r5]) + FzF zq [57, 50, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_50 :
    ∀ r2, r2 < 64 → allowed (code3 57 50 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 50 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 50, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 50, r2, r3, r4, r5]) - hH (keyL [57, 50, r2, r3, r4, r5]) +
      hV (keyT [57, 50, r2, r3, r4, r5]) - hV (keyB [57, 50, r2, r3, r4, r5]) + FzF zq [57, 50, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_50 = true := by decide +kernel
  simp only [chkB57_50, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_51 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 51 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 51 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 51, r2, r3, r4, r5]) - hH (keyL [57, 51, r2, r3, r4, r5]) +
      hV (keyT [57, 51, r2, r3, r4, r5]) - hV (keyB [57, 51, r2, r3, r4, r5]) + FzF zq [57, 51, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_51 :
    ∀ r2, r2 < 64 → allowed (code3 57 51 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 51 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 51, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 51, r2, r3, r4, r5]) - hH (keyL [57, 51, r2, r3, r4, r5]) +
      hV (keyT [57, 51, r2, r3, r4, r5]) - hV (keyB [57, 51, r2, r3, r4, r5]) + FzF zq [57, 51, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_51 = true := by decide +kernel
  simp only [chkB57_51, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_52 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 52 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 52 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 52, r2, r3, r4, r5]) - hH (keyL [57, 52, r2, r3, r4, r5]) +
      hV (keyT [57, 52, r2, r3, r4, r5]) - hV (keyB [57, 52, r2, r3, r4, r5]) + FzF zq [57, 52, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_52 :
    ∀ r2, r2 < 64 → allowed (code3 57 52 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 52 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 52, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 52, r2, r3, r4, r5]) - hH (keyL [57, 52, r2, r3, r4, r5]) +
      hV (keyT [57, 52, r2, r3, r4, r5]) - hV (keyB [57, 52, r2, r3, r4, r5]) + FzF zq [57, 52, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_52 = true := by decide +kernel
  simp only [chkB57_52, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_53 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 53 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 53 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 53, r2, r3, r4, r5]) - hH (keyL [57, 53, r2, r3, r4, r5]) +
      hV (keyT [57, 53, r2, r3, r4, r5]) - hV (keyB [57, 53, r2, r3, r4, r5]) + FzF zq [57, 53, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_53 :
    ∀ r2, r2 < 64 → allowed (code3 57 53 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 53 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 53, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 53, r2, r3, r4, r5]) - hH (keyL [57, 53, r2, r3, r4, r5]) +
      hV (keyT [57, 53, r2, r3, r4, r5]) - hV (keyB [57, 53, r2, r3, r4, r5]) + FzF zq [57, 53, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_53 = true := by decide +kernel
  simp only [chkB57_53, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_54 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 54 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 54 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 54, r2, r3, r4, r5]) - hH (keyL [57, 54, r2, r3, r4, r5]) +
      hV (keyT [57, 54, r2, r3, r4, r5]) - hV (keyB [57, 54, r2, r3, r4, r5]) + FzF zq [57, 54, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_54 :
    ∀ r2, r2 < 64 → allowed (code3 57 54 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 54 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 54, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 54, r2, r3, r4, r5]) - hH (keyL [57, 54, r2, r3, r4, r5]) +
      hV (keyT [57, 54, r2, r3, r4, r5]) - hV (keyB [57, 54, r2, r3, r4, r5]) + FzF zq [57, 54, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_54 = true := by decide +kernel
  simp only [chkB57_54, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_55 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 55 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 55 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 55, r2, r3, r4, r5]) - hH (keyL [57, 55, r2, r3, r4, r5]) +
      hV (keyT [57, 55, r2, r3, r4, r5]) - hV (keyB [57, 55, r2, r3, r4, r5]) + FzF zq [57, 55, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_55 :
    ∀ r2, r2 < 64 → allowed (code3 57 55 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 55 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 55, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 55, r2, r3, r4, r5]) - hH (keyL [57, 55, r2, r3, r4, r5]) +
      hV (keyT [57, 55, r2, r3, r4, r5]) - hV (keyB [57, 55, r2, r3, r4, r5]) + FzF zq [57, 55, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_55 = true := by decide +kernel
  simp only [chkB57_55, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_56 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 56 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 56 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 56, r2, r3, r4, r5]) - hH (keyL [57, 56, r2, r3, r4, r5]) +
      hV (keyT [57, 56, r2, r3, r4, r5]) - hV (keyB [57, 56, r2, r3, r4, r5]) + FzF zq [57, 56, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_56 :
    ∀ r2, r2 < 64 → allowed (code3 57 56 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 56 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 56, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 56, r2, r3, r4, r5]) - hH (keyL [57, 56, r2, r3, r4, r5]) +
      hV (keyT [57, 56, r2, r3, r4, r5]) - hV (keyB [57, 56, r2, r3, r4, r5]) + FzF zq [57, 56, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_56 = true := by decide +kernel
  simp only [chkB57_56, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_57 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 57 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 57 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 57, r2, r3, r4, r5]) - hH (keyL [57, 57, r2, r3, r4, r5]) +
      hV (keyT [57, 57, r2, r3, r4, r5]) - hV (keyB [57, 57, r2, r3, r4, r5]) + FzF zq [57, 57, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_57 :
    ∀ r2, r2 < 64 → allowed (code3 57 57 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 57 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 57, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 57, r2, r3, r4, r5]) - hH (keyL [57, 57, r2, r3, r4, r5]) +
      hV (keyT [57, 57, r2, r3, r4, r5]) - hV (keyB [57, 57, r2, r3, r4, r5]) + FzF zq [57, 57, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_57 = true := by decide +kernel
  simp only [chkB57_57, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_58 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 58 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 58 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 58, r2, r3, r4, r5]) - hH (keyL [57, 58, r2, r3, r4, r5]) +
      hV (keyT [57, 58, r2, r3, r4, r5]) - hV (keyB [57, 58, r2, r3, r4, r5]) + FzF zq [57, 58, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_58 :
    ∀ r2, r2 < 64 → allowed (code3 57 58 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 58 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 58, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 58, r2, r3, r4, r5]) - hH (keyL [57, 58, r2, r3, r4, r5]) +
      hV (keyT [57, 58, r2, r3, r4, r5]) - hV (keyB [57, 58, r2, r3, r4, r5]) + FzF zq [57, 58, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_58 = true := by decide +kernel
  simp only [chkB57_58, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_59 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 59 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 59 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 59, r2, r3, r4, r5]) - hH (keyL [57, 59, r2, r3, r4, r5]) +
      hV (keyT [57, 59, r2, r3, r4, r5]) - hV (keyB [57, 59, r2, r3, r4, r5]) + FzF zq [57, 59, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_59 :
    ∀ r2, r2 < 64 → allowed (code3 57 59 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 59 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 59, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 59, r2, r3, r4, r5]) - hH (keyL [57, 59, r2, r3, r4, r5]) +
      hV (keyT [57, 59, r2, r3, r4, r5]) - hV (keyB [57, 59, r2, r3, r4, r5]) + FzF zq [57, 59, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_59 = true := by decide +kernel
  simp only [chkB57_59, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_60 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 60 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 60 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 60, r2, r3, r4, r5]) - hH (keyL [57, 60, r2, r3, r4, r5]) +
      hV (keyT [57, 60, r2, r3, r4, r5]) - hV (keyB [57, 60, r2, r3, r4, r5]) + FzF zq [57, 60, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_60 :
    ∀ r2, r2 < 64 → allowed (code3 57 60 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 60 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 60, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 60, r2, r3, r4, r5]) - hH (keyL [57, 60, r2, r3, r4, r5]) +
      hV (keyT [57, 60, r2, r3, r4, r5]) - hV (keyB [57, 60, r2, r3, r4, r5]) + FzF zq [57, 60, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_60 = true := by decide +kernel
  simp only [chkB57_60, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_61 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 61 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 61 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 61, r2, r3, r4, r5]) - hH (keyL [57, 61, r2, r3, r4, r5]) +
      hV (keyT [57, 61, r2, r3, r4, r5]) - hV (keyB [57, 61, r2, r3, r4, r5]) + FzF zq [57, 61, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_61 :
    ∀ r2, r2 < 64 → allowed (code3 57 61 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 61 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 61, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 61, r2, r3, r4, r5]) - hH (keyL [57, 61, r2, r3, r4, r5]) +
      hV (keyT [57, 61, r2, r3, r4, r5]) - hV (keyB [57, 61, r2, r3, r4, r5]) + FzF zq [57, 61, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_61 = true := by decide +kernel
  simp only [chkB57_61, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_62 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 62 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 62 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 62, r2, r3, r4, r5]) - hH (keyL [57, 62, r2, r3, r4, r5]) +
      hV (keyT [57, 62, r2, r3, r4, r5]) - hV (keyB [57, 62, r2, r3, r4, r5]) + FzF zq [57, 62, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_62 :
    ∀ r2, r2 < 64 → allowed (code3 57 62 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 62 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 62, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 62, r2, r3, r4, r5]) - hH (keyL [57, 62, r2, r3, r4, r5]) +
      hV (keyT [57, 62, r2, r3, r4, r5]) - hV (keyB [57, 62, r2, r3, r4, r5]) + FzF zq [57, 62, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_62 = true := by decide +kernel
  simp only [chkB57_62, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

noncomputable def chkB57_63 : Bool :=
  (List.range 64).all fun r2 => (!allowed (code3 57 63 r2) ||
      (List.range 64).all fun r3 => (!allowed (code3 63 r2 r3) ||
      (List.range 64).all fun r4 => (!allowed (code3 r2 r3 r4) ||
      (List.range 64).all fun r5 => (!allowed (code3 r3 r4 r5) ||
      decide ((midSum 6 [57, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 63, r2, r3, r4, r5]) - hH (keyL [57, 63, r2, r3, r4, r5]) +
      hV (keyT [57, 63, r2, r3, r4, r5]) - hV (keyB [57, 63, r2, r3, r4, r5]) + FzF zq [57, 63, r2, r3, r4, r5]) ≤ 12 * D * cn)))))

theorem chk57_63 :
    ∀ r2, r2 < 64 → allowed (code3 57 63 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 63 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, 63, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, 63, r2, r3, r4, r5]) - hH (keyL [57, 63, r2, r3, r4, r5]) +
      hV (keyT [57, 63, r2, r3, r4, r5]) - hV (keyB [57, 63, r2, r3, r4, r5]) + FzF zq [57, 63, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  have h : chkB57_63 = true := by decide +kernel
  simp only [chkB57_63, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  simp only [imp_bool_iff]
  exact h

/-- Every allowed 3x6 word with bottom row 57 satisfies the certificate inequality. -/
theorem chk57 :
    ∀ r1, r1 < 64 →
    ∀ r2, r2 < 64 → allowed (code3 57 r1 r2) = true →
    ∀ r3, r3 < 64 → allowed (code3 r1 r2 r3) = true →
    ∀ r4, r4 < 64 → allowed (code3 r2 r3 r4) = true →
    ∀ r5, r5 < 64 → allowed (code3 r3 r4 r5) = true →
    (midSum 6 [57, r1, r2, r3, r4, r5] : ℤ) * D * D + 12 * D * (hH (keyR [57, r1, r2, r3, r4, r5]) - hH (keyL [57, r1, r2, r3, r4, r5]) +
      hV (keyT [57, r1, r2, r3, r4, r5]) - hV (keyB [57, r1, r2, r3, r4, r5]) + FzF zq [57, r1, r2, r3, r4, r5]) ≤ 12 * D * cn := by
  intro r1 h1
  interval_cases r1
  · exact chk57_0
  · exact chk57_1
  · exact chk57_2
  · exact chk57_3
  · exact chk57_4
  · exact chk57_5
  · exact chk57_6
  · exact chk57_7
  · exact chk57_8
  · exact chk57_9
  · exact chk57_10
  · exact chk57_11
  · exact chk57_12
  · exact chk57_13
  · exact chk57_14
  · exact chk57_15
  · exact chk57_16
  · exact chk57_17
  · exact chk57_18
  · exact chk57_19
  · exact chk57_20
  · exact chk57_21
  · exact chk57_22
  · exact chk57_23
  · exact chk57_24
  · exact chk57_25
  · exact chk57_26
  · exact chk57_27
  · exact chk57_28
  · exact chk57_29
  · exact chk57_30
  · exact chk57_31
  · exact chk57_32
  · exact chk57_33
  · exact chk57_34
  · exact chk57_35
  · exact chk57_36
  · exact chk57_37
  · exact chk57_38
  · exact chk57_39
  · exact chk57_40
  · exact chk57_41
  · exact chk57_42
  · exact chk57_43
  · exact chk57_44
  · exact chk57_45
  · exact chk57_46
  · exact chk57_47
  · exact chk57_48
  · exact chk57_49
  · exact chk57_50
  · exact chk57_51
  · exact chk57_52
  · exact chk57_53
  · exact chk57_54
  · exact chk57_55
  · exact chk57_56
  · exact chk57_57
  · exact chk57_58
  · exact chk57_59
  · exact chk57_60
  · exact chk57_61
  · exact chk57_62
  · exact chk57_63

end ThinCoupled.Proto6
