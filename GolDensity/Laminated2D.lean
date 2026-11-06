import GolDensity.Laminated
import GolDensity.Certs.Lam2DChk0

/-!
# Laminated configurations: 2 free rows between dead slabs

`search/laminated_lean.py 2 dead`: the threshold planes of the Bellman–Ford potentials
(`GolDensity/Certs/Lam2DData.lean`), one kernel check per parity and middle column
(`GolDensity/Certs/Lam2DChk*.lean`), and `Lam.laminated_density_le_half`.
-/

set_option maxRecDepth 100000

theorem lam2D_nested0 : Bitslice.nestedOK lam2DT0 = true := by decide +kernel
theorem lam2D_nested1 : Bitslice.nestedOK lam2DT1 = true := by decide +kernel

theorem lam2D_blk0_0 : ∀ M, 0 ≤ M → M < 16 → Lam.lchk 2 (fun _ _ => false) 4 false lam2DT0 lam2DT1 M = true :=
  (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 false lam2DT0 lam2DT1 M = true) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 false lam2DT0 lam2DT1 M = true) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 false lam2DT0 lam2DT1 M = true) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 false lam2DT0 lam2DT1 M = true) (VBits.range_one 1 rfl lam2D_chk0_0) (VBits.range_one 2 rfl lam2D_chk0_1)) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 false lam2DT0 lam2DT1 M = true) (VBits.range_one 3 rfl lam2D_chk0_2) (VBits.range_one 4 rfl lam2D_chk0_3))) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 false lam2DT0 lam2DT1 M = true) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 false lam2DT0 lam2DT1 M = true) (VBits.range_one 5 rfl lam2D_chk0_4) (VBits.range_one 6 rfl lam2D_chk0_5)) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 false lam2DT0 lam2DT1 M = true) (VBits.range_one 7 rfl lam2D_chk0_6) (VBits.range_one 8 rfl lam2D_chk0_7)))) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 false lam2DT0 lam2DT1 M = true) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 false lam2DT0 lam2DT1 M = true) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 false lam2DT0 lam2DT1 M = true) (VBits.range_one 9 rfl lam2D_chk0_8) (VBits.range_one 10 rfl lam2D_chk0_9)) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 false lam2DT0 lam2DT1 M = true) (VBits.range_one 11 rfl lam2D_chk0_10) (VBits.range_one 12 rfl lam2D_chk0_11))) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 false lam2DT0 lam2DT1 M = true) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 false lam2DT0 lam2DT1 M = true) (VBits.range_one 13 rfl lam2D_chk0_12) (VBits.range_one 14 rfl lam2D_chk0_13)) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 false lam2DT0 lam2DT1 M = true) (VBits.range_one 15 rfl lam2D_chk0_14) (VBits.range_one 16 rfl lam2D_chk0_15)))))

theorem lam2D_all0 : ∀ M < 2 ^ (2 * 2), Lam.lchk 2 (fun _ _ => false) 4 false lam2DT0 lam2DT1 M = true :=
  VBits.forall_lt_of_range lam2D_blk0_0

theorem lam2D_blk1_0 : ∀ M, 0 ≤ M → M < 16 → Lam.lchk 2 (fun _ _ => false) 4 true lam2DT1 lam2DT0 M = true :=
  (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 true lam2DT1 lam2DT0 M = true) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 true lam2DT1 lam2DT0 M = true) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 true lam2DT1 lam2DT0 M = true) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 true lam2DT1 lam2DT0 M = true) (VBits.range_one 1 rfl lam2D_chk1_0) (VBits.range_one 2 rfl lam2D_chk1_1)) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 true lam2DT1 lam2DT0 M = true) (VBits.range_one 3 rfl lam2D_chk1_2) (VBits.range_one 4 rfl lam2D_chk1_3))) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 true lam2DT1 lam2DT0 M = true) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 true lam2DT1 lam2DT0 M = true) (VBits.range_one 5 rfl lam2D_chk1_4) (VBits.range_one 6 rfl lam2D_chk1_5)) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 true lam2DT1 lam2DT0 M = true) (VBits.range_one 7 rfl lam2D_chk1_6) (VBits.range_one 8 rfl lam2D_chk1_7)))) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 true lam2DT1 lam2DT0 M = true) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 true lam2DT1 lam2DT0 M = true) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 true lam2DT1 lam2DT0 M = true) (VBits.range_one 9 rfl lam2D_chk1_8) (VBits.range_one 10 rfl lam2D_chk1_9)) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 true lam2DT1 lam2DT0 M = true) (VBits.range_one 11 rfl lam2D_chk1_10) (VBits.range_one 12 rfl lam2D_chk1_11))) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 true lam2DT1 lam2DT0 M = true) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 true lam2DT1 lam2DT0 M = true) (VBits.range_one 13 rfl lam2D_chk1_12) (VBits.range_one 14 rfl lam2D_chk1_13)) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ _ => false) 4 true lam2DT1 lam2DT0 M = true) (VBits.range_one 15 rfl lam2D_chk1_14) (VBits.range_one 16 rfl lam2D_chk1_15)))))

theorem lam2D_all1 : ∀ M < 2 ^ (2 * 2), Lam.lchk 2 (fun _ _ => false) 4 true lam2DT1 lam2DT0 M = true :=
  VBits.forall_lt_of_range lam2D_blk1_0

/-- **Laminated configurations with 2 free rows between dead slabs have density at most `1/2`.** -/
theorem laminated_dead_2_density_le_half : Lam.LamBound 2 (fun _ _ => false) (1 / 2) :=
  Lam.laminated_density_le_half (b := 4) lam2DT1 lam2DT0 lam2D_nested1 lam2D_nested0 (by decide) lam2D_all1 lam2D_all0
