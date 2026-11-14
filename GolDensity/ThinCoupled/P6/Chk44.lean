import GolDensity.ThinCoupled.P6.Tables

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ThinCoupled.P6
open ThinCoupled

noncomputable def cB44_0 : Bool :=
  (succ 44 0).all fun r2 =>
      (succ 0 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 0 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 0 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (0 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (0 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 0 r2 + zrS 0 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_0 :
    ∀ r2 ∈ succ 44 0,
    ∀ r3 ∈ succ 0 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 0 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 0 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (0 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (0 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 0 r2 + zrS 0 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_0 = true := by decide +kernel
  simp only [cB44_0, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_1 : Bool :=
  (succ 44 1).all fun r2 =>
      (succ 1 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 1 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 1 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (1 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (1 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 1 r2 + zrS 1 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_1 :
    ∀ r2 ∈ succ 44 1,
    ∀ r3 ∈ succ 1 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 1 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 1 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (1 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (1 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 1 r2 + zrS 1 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_1 = true := by decide +kernel
  simp only [cB44_1, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_2 : Bool :=
  (succ 44 2).all fun r2 =>
      (succ 2 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 2 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 2 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (2 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (2 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 2 r2 + zrS 2 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_2 :
    ∀ r2 ∈ succ 44 2,
    ∀ r3 ∈ succ 2 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 2 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 2 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (2 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (2 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 2 r2 + zrS 2 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_2 = true := by decide +kernel
  simp only [cB44_2, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_3 : Bool :=
  (succ 44 3).all fun r2 =>
      (succ 3 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 3 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 3 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (3 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (3 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 3 r2 + zrS 3 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_3 :
    ∀ r2 ∈ succ 44 3,
    ∀ r3 ∈ succ 3 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 3 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 3 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (3 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (3 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 3 r2 + zrS 3 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_3 = true := by decide +kernel
  simp only [cB44_3, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_4 : Bool :=
  (succ 44 4).all fun r2 =>
      (succ 4 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 4 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 4 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (4 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (4 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 4 r2 + zrS 4 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_4 :
    ∀ r2 ∈ succ 44 4,
    ∀ r3 ∈ succ 4 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 4 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 4 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (4 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (4 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 4 r2 + zrS 4 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_4 = true := by decide +kernel
  simp only [cB44_4, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_5 : Bool :=
  (succ 44 5).all fun r2 =>
      (succ 5 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 5 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 5 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (5 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (5 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 5 r2 + zrS 5 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_5 :
    ∀ r2 ∈ succ 44 5,
    ∀ r3 ∈ succ 5 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 5 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 5 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (5 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (5 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 5 r2 + zrS 5 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_5 = true := by decide +kernel
  simp only [cB44_5, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_6 : Bool :=
  (succ 44 6).all fun r2 =>
      (succ 6 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 6 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 6 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (6 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (6 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 6 r2 + zrS 6 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_6 :
    ∀ r2 ∈ succ 44 6,
    ∀ r3 ∈ succ 6 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 6 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 6 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (6 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (6 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 6 r2 + zrS 6 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_6 = true := by decide +kernel
  simp only [cB44_6, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_7 : Bool :=
  (succ 44 7).all fun r2 =>
      (succ 7 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 7 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 7 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (7 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (7 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 7 r2 + zrS 7 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_7 :
    ∀ r2 ∈ succ 44 7,
    ∀ r3 ∈ succ 7 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 7 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 7 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (7 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (7 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 7 r2 + zrS 7 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_7 = true := by decide +kernel
  simp only [cB44_7, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_8 : Bool :=
  (succ 44 8).all fun r2 =>
      (succ 8 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 8 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 8 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (8 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (8 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 8 r2 + zrS 8 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_8 :
    ∀ r2 ∈ succ 44 8,
    ∀ r3 ∈ succ 8 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 8 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 8 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (8 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (8 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 8 r2 + zrS 8 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_8 = true := by decide +kernel
  simp only [cB44_8, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_9 : Bool :=
  (succ 44 9).all fun r2 =>
      (succ 9 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 9 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 9 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (9 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (9 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 9 r2 + zrS 9 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_9 :
    ∀ r2 ∈ succ 44 9,
    ∀ r3 ∈ succ 9 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 9 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 9 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (9 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (9 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 9 r2 + zrS 9 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_9 = true := by decide +kernel
  simp only [cB44_9, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_10 : Bool :=
  (succ 44 10).all fun r2 =>
      (succ 10 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 10 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 10 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (10 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (10 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 10 r2 + zrS 10 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_10 :
    ∀ r2 ∈ succ 44 10,
    ∀ r3 ∈ succ 10 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 10 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 10 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (10 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (10 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 10 r2 + zrS 10 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_10 = true := by decide +kernel
  simp only [cB44_10, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_11 : Bool :=
  (succ 44 11).all fun r2 =>
      (succ 11 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 11 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 11 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (11 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (11 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 11 r2 + zrS 11 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_11 :
    ∀ r2 ∈ succ 44 11,
    ∀ r3 ∈ succ 11 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 11 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 11 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (11 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (11 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 11 r2 + zrS 11 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_11 = true := by decide +kernel
  simp only [cB44_11, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_12 : Bool :=
  (succ 44 12).all fun r2 =>
      (succ 12 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 12 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 12 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (12 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (12 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 12 r2 + zrS 12 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_12 :
    ∀ r2 ∈ succ 44 12,
    ∀ r3 ∈ succ 12 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 12 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 12 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (12 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (12 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 12 r2 + zrS 12 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_12 = true := by decide +kernel
  simp only [cB44_12, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_13 : Bool :=
  (succ 44 13).all fun r2 =>
      (succ 13 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 13 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 13 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (13 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (13 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 13 r2 + zrS 13 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_13 :
    ∀ r2 ∈ succ 44 13,
    ∀ r3 ∈ succ 13 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 13 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 13 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (13 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (13 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 13 r2 + zrS 13 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_13 = true := by decide +kernel
  simp only [cB44_13, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_14 : Bool :=
  (succ 44 14).all fun r2 =>
      (succ 14 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 14 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 14 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (14 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (14 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 14 r2 + zrS 14 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_14 :
    ∀ r2 ∈ succ 44 14,
    ∀ r3 ∈ succ 14 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 14 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 14 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (14 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (14 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 14 r2 + zrS 14 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_14 = true := by decide +kernel
  simp only [cB44_14, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_15 : Bool :=
  (succ 44 15).all fun r2 =>
      (succ 15 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 15 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 15 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (15 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (15 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 15 r2 + zrS 15 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_15 :
    ∀ r2 ∈ succ 44 15,
    ∀ r3 ∈ succ 15 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 15 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 15 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (15 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (15 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 15 r2 + zrS 15 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_15 = true := by decide +kernel
  simp only [cB44_15, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_16 : Bool :=
  (succ 44 16).all fun r2 =>
      (succ 16 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 16 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 16 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (16 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (16 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 16 r2 + zrS 16 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_16 :
    ∀ r2 ∈ succ 44 16,
    ∀ r3 ∈ succ 16 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 16 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 16 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (16 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (16 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 16 r2 + zrS 16 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_16 = true := by decide +kernel
  simp only [cB44_16, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_17 : Bool :=
  (succ 44 17).all fun r2 =>
      (succ 17 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 17 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 17 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (17 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (17 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 17 r2 + zrS 17 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_17 :
    ∀ r2 ∈ succ 44 17,
    ∀ r3 ∈ succ 17 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 17 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 17 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (17 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (17 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 17 r2 + zrS 17 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_17 = true := by decide +kernel
  simp only [cB44_17, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_18 : Bool :=
  (succ 44 18).all fun r2 =>
      (succ 18 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 18 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 18 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (18 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (18 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 18 r2 + zrS 18 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_18 :
    ∀ r2 ∈ succ 44 18,
    ∀ r3 ∈ succ 18 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 18 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 18 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (18 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (18 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 18 r2 + zrS 18 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_18 = true := by decide +kernel
  simp only [cB44_18, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_19 : Bool :=
  (succ 44 19).all fun r2 =>
      (succ 19 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 19 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 19 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (19 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (19 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 19 r2 + zrS 19 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_19 :
    ∀ r2 ∈ succ 44 19,
    ∀ r3 ∈ succ 19 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 19 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 19 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (19 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (19 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 19 r2 + zrS 19 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_19 = true := by decide +kernel
  simp only [cB44_19, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_20 : Bool :=
  (succ 44 20).all fun r2 =>
      (succ 20 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 20 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 20 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (20 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (20 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 20 r2 + zrS 20 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_20 :
    ∀ r2 ∈ succ 44 20,
    ∀ r3 ∈ succ 20 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 20 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 20 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (20 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (20 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 20 r2 + zrS 20 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_20 = true := by decide +kernel
  simp only [cB44_20, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_21 : Bool :=
  (succ 44 21).all fun r2 =>
      (succ 21 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 21 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 21 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (21 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (21 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 21 r2 + zrS 21 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_21 :
    ∀ r2 ∈ succ 44 21,
    ∀ r3 ∈ succ 21 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 21 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 21 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (21 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (21 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 21 r2 + zrS 21 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_21 = true := by decide +kernel
  simp only [cB44_21, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_22 : Bool :=
  (succ 44 22).all fun r2 =>
      (succ 22 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 22 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 22 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (22 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (22 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 22 r2 + zrS 22 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_22 :
    ∀ r2 ∈ succ 44 22,
    ∀ r3 ∈ succ 22 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 22 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 22 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (22 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (22 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 22 r2 + zrS 22 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_22 = true := by decide +kernel
  simp only [cB44_22, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_23 : Bool :=
  (succ 44 23).all fun r2 =>
      (succ 23 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 23 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 23 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (23 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (23 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 23 r2 + zrS 23 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_23 :
    ∀ r2 ∈ succ 44 23,
    ∀ r3 ∈ succ 23 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 23 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 23 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (23 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (23 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 23 r2 + zrS 23 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_23 = true := by decide +kernel
  simp only [cB44_23, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_24 : Bool :=
  (succ 44 24).all fun r2 =>
      (succ 24 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 24 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 24 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (24 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (24 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 24 r2 + zrS 24 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_24 :
    ∀ r2 ∈ succ 44 24,
    ∀ r3 ∈ succ 24 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 24 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 24 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (24 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (24 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 24 r2 + zrS 24 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_24 = true := by decide +kernel
  simp only [cB44_24, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_25 : Bool :=
  (succ 44 25).all fun r2 =>
      (succ 25 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 25 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 25 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (25 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (25 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 25 r2 + zrS 25 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_25 :
    ∀ r2 ∈ succ 44 25,
    ∀ r3 ∈ succ 25 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 25 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 25 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (25 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (25 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 25 r2 + zrS 25 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_25 = true := by decide +kernel
  simp only [cB44_25, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_26 : Bool :=
  (succ 44 26).all fun r2 =>
      (succ 26 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 26 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 26 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (26 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (26 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 26 r2 + zrS 26 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_26 :
    ∀ r2 ∈ succ 44 26,
    ∀ r3 ∈ succ 26 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 26 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 26 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (26 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (26 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 26 r2 + zrS 26 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_26 = true := by decide +kernel
  simp only [cB44_26, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_27 : Bool :=
  (succ 44 27).all fun r2 =>
      (succ 27 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 27 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 27 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (27 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (27 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 27 r2 + zrS 27 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_27 :
    ∀ r2 ∈ succ 44 27,
    ∀ r3 ∈ succ 27 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 27 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 27 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (27 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (27 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 27 r2 + zrS 27 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_27 = true := by decide +kernel
  simp only [cB44_27, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_28 : Bool :=
  (succ 44 28).all fun r2 =>
      (succ 28 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 28 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 28 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (28 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (28 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 28 r2 + zrS 28 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_28 :
    ∀ r2 ∈ succ 44 28,
    ∀ r3 ∈ succ 28 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 28 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 28 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (28 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (28 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 28 r2 + zrS 28 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_28 = true := by decide +kernel
  simp only [cB44_28, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_29 : Bool :=
  (succ 44 29).all fun r2 =>
      (succ 29 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 29 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 29 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (29 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (29 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 29 r2 + zrS 29 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_29 :
    ∀ r2 ∈ succ 44 29,
    ∀ r3 ∈ succ 29 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 29 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 29 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (29 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (29 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 29 r2 + zrS 29 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_29 = true := by decide +kernel
  simp only [cB44_29, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_30 : Bool :=
  (succ 44 30).all fun r2 =>
      (succ 30 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 30 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 30 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (30 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (30 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 30 r2 + zrS 30 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_30 :
    ∀ r2 ∈ succ 44 30,
    ∀ r3 ∈ succ 30 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 30 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 30 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (30 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (30 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 30 r2 + zrS 30 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_30 = true := by decide +kernel
  simp only [cB44_30, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_31 : Bool :=
  (succ 44 31).all fun r2 =>
      (succ 31 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 31 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 31 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (31 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (31 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 31 r2 + zrS 31 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_31 :
    ∀ r2 ∈ succ 44 31,
    ∀ r3 ∈ succ 31 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 31 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 31 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (31 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (31 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 31 r2 + zrS 31 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_31 = true := by decide +kernel
  simp only [cB44_31, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_32 : Bool :=
  (succ 44 32).all fun r2 =>
      (succ 32 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 32 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 32 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (32 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (32 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 32 r2 + zrS 32 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_32 :
    ∀ r2 ∈ succ 44 32,
    ∀ r3 ∈ succ 32 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 32 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 32 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (32 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (32 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 32 r2 + zrS 32 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_32 = true := by decide +kernel
  simp only [cB44_32, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_33 : Bool :=
  (succ 44 33).all fun r2 =>
      (succ 33 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 33 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 33 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (33 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (33 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 33 r2 + zrS 33 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_33 :
    ∀ r2 ∈ succ 44 33,
    ∀ r3 ∈ succ 33 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 33 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 33 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (33 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (33 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 33 r2 + zrS 33 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_33 = true := by decide +kernel
  simp only [cB44_33, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_34 : Bool :=
  (succ 44 34).all fun r2 =>
      (succ 34 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 34 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 34 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (34 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (34 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 34 r2 + zrS 34 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_34 :
    ∀ r2 ∈ succ 44 34,
    ∀ r3 ∈ succ 34 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 34 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 34 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (34 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (34 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 34 r2 + zrS 34 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_34 = true := by decide +kernel
  simp only [cB44_34, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_35 : Bool :=
  (succ 44 35).all fun r2 =>
      (succ 35 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 35 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 35 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (35 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (35 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 35 r2 + zrS 35 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_35 :
    ∀ r2 ∈ succ 44 35,
    ∀ r3 ∈ succ 35 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 35 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 35 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (35 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (35 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 35 r2 + zrS 35 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_35 = true := by decide +kernel
  simp only [cB44_35, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_36 : Bool :=
  (succ 44 36).all fun r2 =>
      (succ 36 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 36 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 36 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (36 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (36 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 36 r2 + zrS 36 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_36 :
    ∀ r2 ∈ succ 44 36,
    ∀ r3 ∈ succ 36 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 36 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 36 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (36 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (36 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 36 r2 + zrS 36 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_36 = true := by decide +kernel
  simp only [cB44_36, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_37 : Bool :=
  (succ 44 37).all fun r2 =>
      (succ 37 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 37 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 37 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (37 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (37 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 37 r2 + zrS 37 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_37 :
    ∀ r2 ∈ succ 44 37,
    ∀ r3 ∈ succ 37 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 37 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 37 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (37 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (37 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 37 r2 + zrS 37 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_37 = true := by decide +kernel
  simp only [cB44_37, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_38 : Bool :=
  (succ 44 38).all fun r2 =>
      (succ 38 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 38 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 38 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (38 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (38 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 38 r2 + zrS 38 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_38 :
    ∀ r2 ∈ succ 44 38,
    ∀ r3 ∈ succ 38 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 38 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 38 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (38 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (38 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 38 r2 + zrS 38 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_38 = true := by decide +kernel
  simp only [cB44_38, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_39 : Bool :=
  (succ 44 39).all fun r2 =>
      (succ 39 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 39 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 39 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (39 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (39 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 39 r2 + zrS 39 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_39 :
    ∀ r2 ∈ succ 44 39,
    ∀ r3 ∈ succ 39 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 39 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 39 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (39 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (39 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 39 r2 + zrS 39 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_39 = true := by decide +kernel
  simp only [cB44_39, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_40 : Bool :=
  (succ 44 40).all fun r2 =>
      (succ 40 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 40 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 40 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (40 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (40 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 40 r2 + zrS 40 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_40 :
    ∀ r2 ∈ succ 44 40,
    ∀ r3 ∈ succ 40 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 40 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 40 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (40 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (40 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 40 r2 + zrS 40 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_40 = true := by decide +kernel
  simp only [cB44_40, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_41 : Bool :=
  (succ 44 41).all fun r2 =>
      (succ 41 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 41 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 41 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (41 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (41 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 41 r2 + zrS 41 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_41 :
    ∀ r2 ∈ succ 44 41,
    ∀ r3 ∈ succ 41 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 41 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 41 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (41 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (41 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 41 r2 + zrS 41 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_41 = true := by decide +kernel
  simp only [cB44_41, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_42 : Bool :=
  (succ 44 42).all fun r2 =>
      (succ 42 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 42 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 42 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (42 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (42 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 42 r2 + zrS 42 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_42 :
    ∀ r2 ∈ succ 44 42,
    ∀ r3 ∈ succ 42 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 42 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 42 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (42 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (42 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 42 r2 + zrS 42 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_42 = true := by decide +kernel
  simp only [cB44_42, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_43 : Bool :=
  (succ 44 43).all fun r2 =>
      (succ 43 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 43 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 43 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (43 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (43 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 43 r2 + zrS 43 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_43 :
    ∀ r2 ∈ succ 44 43,
    ∀ r3 ∈ succ 43 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 43 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 43 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (43 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (43 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 43 r2 + zrS 43 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_43 = true := by decide +kernel
  simp only [cB44_43, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_44 : Bool :=
  (succ 44 44).all fun r2 =>
      (succ 44 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 44 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 44 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (44 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (44 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 44 r2 + zrS 44 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_44 :
    ∀ r2 ∈ succ 44 44,
    ∀ r3 ∈ succ 44 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 44 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 44 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (44 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (44 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 44 r2 + zrS 44 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_44 = true := by decide +kernel
  simp only [cB44_44, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_45 : Bool :=
  (succ 44 45).all fun r2 =>
      (succ 45 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 45 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 45 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (45 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (45 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 45 r2 + zrS 45 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_45 :
    ∀ r2 ∈ succ 44 45,
    ∀ r3 ∈ succ 45 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 45 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 45 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (45 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (45 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 45 r2 + zrS 45 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_45 = true := by decide +kernel
  simp only [cB44_45, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_46 : Bool :=
  (succ 44 46).all fun r2 =>
      (succ 46 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 46 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 46 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (46 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (46 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 46 r2 + zrS 46 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_46 :
    ∀ r2 ∈ succ 44 46,
    ∀ r3 ∈ succ 46 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 46 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 46 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (46 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (46 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 46 r2 + zrS 46 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_46 = true := by decide +kernel
  simp only [cB44_46, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_47 : Bool :=
  (succ 44 47).all fun r2 =>
      (succ 47 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 47 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 47 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (47 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (47 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 47 r2 + zrS 47 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_47 :
    ∀ r2 ∈ succ 44 47,
    ∀ r3 ∈ succ 47 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 47 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 47 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (47 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (47 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 47 r2 + zrS 47 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_47 = true := by decide +kernel
  simp only [cB44_47, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_48 : Bool :=
  (succ 44 48).all fun r2 =>
      (succ 48 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 48 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 48 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (48 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (48 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 48 r2 + zrS 48 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_48 :
    ∀ r2 ∈ succ 44 48,
    ∀ r3 ∈ succ 48 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 48 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 48 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (48 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (48 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 48 r2 + zrS 48 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_48 = true := by decide +kernel
  simp only [cB44_48, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_49 : Bool :=
  (succ 44 49).all fun r2 =>
      (succ 49 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 49 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 49 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (49 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (49 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 49 r2 + zrS 49 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_49 :
    ∀ r2 ∈ succ 44 49,
    ∀ r3 ∈ succ 49 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 49 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 49 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (49 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (49 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 49 r2 + zrS 49 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_49 = true := by decide +kernel
  simp only [cB44_49, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_50 : Bool :=
  (succ 44 50).all fun r2 =>
      (succ 50 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 50 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 50 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (50 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (50 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 50 r2 + zrS 50 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_50 :
    ∀ r2 ∈ succ 44 50,
    ∀ r3 ∈ succ 50 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 50 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 50 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (50 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (50 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 50 r2 + zrS 50 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_50 = true := by decide +kernel
  simp only [cB44_50, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_51 : Bool :=
  (succ 44 51).all fun r2 =>
      (succ 51 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 51 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 51 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (51 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (51 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 51 r2 + zrS 51 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_51 :
    ∀ r2 ∈ succ 44 51,
    ∀ r3 ∈ succ 51 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 51 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 51 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (51 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (51 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 51 r2 + zrS 51 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_51 = true := by decide +kernel
  simp only [cB44_51, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_52 : Bool :=
  (succ 44 52).all fun r2 =>
      (succ 52 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 52 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 52 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (52 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (52 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 52 r2 + zrS 52 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_52 :
    ∀ r2 ∈ succ 44 52,
    ∀ r3 ∈ succ 52 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 52 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 52 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (52 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (52 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 52 r2 + zrS 52 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_52 = true := by decide +kernel
  simp only [cB44_52, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_53 : Bool :=
  (succ 44 53).all fun r2 =>
      (succ 53 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 53 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 53 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (53 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (53 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 53 r2 + zrS 53 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_53 :
    ∀ r2 ∈ succ 44 53,
    ∀ r3 ∈ succ 53 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 53 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 53 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (53 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (53 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 53 r2 + zrS 53 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_53 = true := by decide +kernel
  simp only [cB44_53, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_54 : Bool :=
  (succ 44 54).all fun r2 =>
      (succ 54 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 54 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 54 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (54 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (54 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 54 r2 + zrS 54 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_54 :
    ∀ r2 ∈ succ 44 54,
    ∀ r3 ∈ succ 54 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 54 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 54 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (54 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (54 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 54 r2 + zrS 54 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_54 = true := by decide +kernel
  simp only [cB44_54, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_55 : Bool :=
  (succ 44 55).all fun r2 =>
      (succ 55 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 55 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 55 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (55 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (55 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 55 r2 + zrS 55 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_55 :
    ∀ r2 ∈ succ 44 55,
    ∀ r3 ∈ succ 55 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 55 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 55 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (55 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (55 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 55 r2 + zrS 55 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_55 = true := by decide +kernel
  simp only [cB44_55, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_56 : Bool :=
  (succ 44 56).all fun r2 =>
      (succ 56 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 56 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 56 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (56 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (56 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 56 r2 + zrS 56 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_56 :
    ∀ r2 ∈ succ 44 56,
    ∀ r3 ∈ succ 56 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 56 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 56 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (56 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (56 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 56 r2 + zrS 56 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_56 = true := by decide +kernel
  simp only [cB44_56, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_57 : Bool :=
  (succ 44 57).all fun r2 =>
      (succ 57 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 57 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 57 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (57 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (57 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 57 r2 + zrS 57 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_57 :
    ∀ r2 ∈ succ 44 57,
    ∀ r3 ∈ succ 57 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 57 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 57 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (57 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (57 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 57 r2 + zrS 57 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_57 = true := by decide +kernel
  simp only [cB44_57, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_58 : Bool :=
  (succ 44 58).all fun r2 =>
      (succ 58 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 58 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 58 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (58 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (58 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 58 r2 + zrS 58 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_58 :
    ∀ r2 ∈ succ 44 58,
    ∀ r3 ∈ succ 58 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 58 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 58 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (58 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (58 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 58 r2 + zrS 58 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_58 = true := by decide +kernel
  simp only [cB44_58, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_59 : Bool :=
  (succ 44 59).all fun r2 =>
      (succ 59 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 59 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 59 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (59 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (59 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 59 r2 + zrS 59 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_59 :
    ∀ r2 ∈ succ 44 59,
    ∀ r3 ∈ succ 59 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 59 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 59 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (59 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (59 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 59 r2 + zrS 59 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_59 = true := by decide +kernel
  simp only [cB44_59, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_60 : Bool :=
  (succ 44 60).all fun r2 =>
      (succ 60 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 60 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 60 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (60 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (60 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 60 r2 + zrS 60 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_60 :
    ∀ r2 ∈ succ 44 60,
    ∀ r3 ∈ succ 60 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 60 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 60 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (60 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (60 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 60 r2 + zrS 60 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_60 = true := by decide +kernel
  simp only [cB44_60, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_61 : Bool :=
  (succ 44 61).all fun r2 =>
      (succ 61 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 61 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 61 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (61 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (61 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 61 r2 + zrS 61 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_61 :
    ∀ r2 ∈ succ 44 61,
    ∀ r3 ∈ succ 61 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 61 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 61 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (61 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (61 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 61 r2 + zrS 61 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_61 = true := by decide +kernel
  simp only [cB44_61, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_62 : Bool :=
  (succ 44 62).all fun r2 =>
      (succ 62 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 62 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 62 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (62 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (62 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 62 r2 + zrS 62 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_62 :
    ∀ r2 ∈ succ 44 62,
    ∀ r3 ∈ succ 62 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 62 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 62 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (62 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (62 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 62 r2 + zrS 62 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_62 = true := by decide +kernel
  simp only [cB44_62, List.all_eq_true, decide_eq_true_eq] at h
  exact h

noncomputable def cB44_63 : Bool :=
  (succ 44 63).all fun r2 =>
      (succ 63 r2).all fun r3 =>
      (succ r2 r3).all fun r4 =>
      (succ r3 r4).all fun r5 =>
      decide (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 63 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 63 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (63 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (63 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 63 r2 + zrS 63 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ))

theorem c44_63 :
    ∀ r2 ∈ succ 44 63,
    ∀ r3 ∈ succ 63 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR 63 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL 63 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (63 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (63 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 63 r2 + zrS 63 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  have h : cB44_63 = true := by decide +kernel
  simp only [cB44_63, List.all_eq_true, decide_eq_true_eq] at h
  exact h

theorem c44 :
    ∀ r1, r1 < 64 →
    ∀ r2 ∈ succ 44 r1,
    ∀ r3 ∈ succ r1 r2,
    ∀ r4 ∈ succ r2 r3,
    ∀ r5 ∈ succ r3 r4,
    (((pcF r2 + pcF r3 : ℕ) : ℤ) * Q + (slotZ (HPf (tR 44 + 16 * (tR r1 + 16 * (tR r2 + 16 * (tR r3 + 16 * tR r4))))) (tR r5) - slotZ (HPf (tL 44 + 16 * (tL r1 + 16 * (tL r2 + 16 * (tL r3 + 16 * tL r4))))) (tL r5) +
      slotZ (VPf (r1 + 64 * (r2 + 64 * (r3 + 64 * r4)))) r5 - slotZ (VPf (44 + 64 * (r1 + 64 * (r2 + 64 * r3)))) r4 + (zrS 44 r1 r2 + zrS r1 r2 r3 + zrS r2 r3 r4 + zrS r3 r4 r5)) ≤ (cn : ℤ)) := by
  intro r1 h1
  interval_cases r1
  · exact c44_0
  · exact c44_1
  · exact c44_2
  · exact c44_3
  · exact c44_4
  · exact c44_5
  · exact c44_6
  · exact c44_7
  · exact c44_8
  · exact c44_9
  · exact c44_10
  · exact c44_11
  · exact c44_12
  · exact c44_13
  · exact c44_14
  · exact c44_15
  · exact c44_16
  · exact c44_17
  · exact c44_18
  · exact c44_19
  · exact c44_20
  · exact c44_21
  · exact c44_22
  · exact c44_23
  · exact c44_24
  · exact c44_25
  · exact c44_26
  · exact c44_27
  · exact c44_28
  · exact c44_29
  · exact c44_30
  · exact c44_31
  · exact c44_32
  · exact c44_33
  · exact c44_34
  · exact c44_35
  · exact c44_36
  · exact c44_37
  · exact c44_38
  · exact c44_39
  · exact c44_40
  · exact c44_41
  · exact c44_42
  · exact c44_43
  · exact c44_44
  · exact c44_45
  · exact c44_46
  · exact c44_47
  · exact c44_48
  · exact c44_49
  · exact c44_50
  · exact c44_51
  · exact c44_52
  · exact c44_53
  · exact c44_54
  · exact c44_55
  · exact c44_56
  · exact c44_57
  · exact c44_58
  · exact c44_59
  · exact c44_60
  · exact c44_61
  · exact c44_62
  · exact c44_63

end ThinCoupled.P6
