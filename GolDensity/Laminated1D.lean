import GolDensity.Laminated
import GolDensity.Certs.Lam1DChk0

/-!
# Laminated configurations: 1 free row between dead slabs

`search/laminated_lean.py 1 dead`: the threshold planes of the Bellman–Ford potentials
(`GolDensity/Certs/Lam1DData.lean`), one kernel check per parity and middle column
(`GolDensity/Certs/Lam1DChk*.lean`), and `Lam.laminated_density_le_half`.
-/

set_option maxRecDepth 100000

theorem lam1D_nested0 : Bitslice.nestedOK lam1DT0 = true := by decide +kernel
theorem lam1D_nested1 : Bitslice.nestedOK lam1DT1 = true := by decide +kernel

theorem lam1D_blk0_0 : ∀ M, 0 ≤ M → M < 4 → Lam.lchk 1 (fun _ _ => false) 3 false lam1DT0 lam1DT1 M = true :=
  (VBits.range_join (P := fun M => Lam.lchk 1 (fun _ _ => false) 3 false lam1DT0 lam1DT1 M = true) (VBits.range_join (P := fun M => Lam.lchk 1 (fun _ _ => false) 3 false lam1DT0 lam1DT1 M = true) (VBits.range_one 1 rfl lam1D_chk0_0) (VBits.range_one 2 rfl lam1D_chk0_1)) (VBits.range_join (P := fun M => Lam.lchk 1 (fun _ _ => false) 3 false lam1DT0 lam1DT1 M = true) (VBits.range_one 3 rfl lam1D_chk0_2) (VBits.range_one 4 rfl lam1D_chk0_3)))

theorem lam1D_all0 : ∀ M < 2 ^ (2 * 1), Lam.lchk 1 (fun _ _ => false) 3 false lam1DT0 lam1DT1 M = true :=
  VBits.forall_lt_of_range lam1D_blk0_0

theorem lam1D_blk1_0 : ∀ M, 0 ≤ M → M < 4 → Lam.lchk 1 (fun _ _ => false) 3 true lam1DT1 lam1DT0 M = true :=
  (VBits.range_join (P := fun M => Lam.lchk 1 (fun _ _ => false) 3 true lam1DT1 lam1DT0 M = true) (VBits.range_join (P := fun M => Lam.lchk 1 (fun _ _ => false) 3 true lam1DT1 lam1DT0 M = true) (VBits.range_one 1 rfl lam1D_chk1_0) (VBits.range_one 2 rfl lam1D_chk1_1)) (VBits.range_join (P := fun M => Lam.lchk 1 (fun _ _ => false) 3 true lam1DT1 lam1DT0 M = true) (VBits.range_one 3 rfl lam1D_chk1_2) (VBits.range_one 4 rfl lam1D_chk1_3)))

theorem lam1D_all1 : ∀ M < 2 ^ (2 * 1), Lam.lchk 1 (fun _ _ => false) 3 true lam1DT1 lam1DT0 M = true :=
  VBits.forall_lt_of_range lam1D_blk1_0

/-- **Laminated configurations with 1 free row between dead slabs have density at most `1/2`.** -/
theorem laminated_dead_1_density_le_half : Lam.LamBound 1 (fun _ _ => false) (1 / 2) :=
  Lam.laminated_density_le_half (b := 3) lam1DT1 lam1DT0 lam1D_nested1 lam1D_nested0 (by decide) lam1D_all1 lam1D_all0
