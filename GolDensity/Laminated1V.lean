import GolDensity.Laminated
import GolDensity.Certs.Lam1VChk0

/-!
# Laminated configurations: 1 free row between vstripes slabs

`search/laminated_lean.py 1 vstripes`: the threshold planes of the Bellman–Ford potentials
(`GolDensity/Certs/Lam1VData.lean`), one kernel check per parity and middle column
(`GolDensity/Certs/Lam1VChk*.lean`), and `Lam.laminated_density_le_half`.
-/

set_option maxRecDepth 100000

theorem lam1V_nested0 : Bitslice.nestedOK lam1VT0 = true := by decide +kernel
theorem lam1V_nested1 : Bitslice.nestedOK lam1VT1 = true := by decide +kernel

theorem lam1V_blk0_0 : ∀ M, 0 ≤ M → M < 4 → Lam.lchk 1 (fun e _ => e) 1 false lam1VT0 lam1VT1 M = true :=
  (VBits.range_join (P := fun M => Lam.lchk 1 (fun e _ => e) 1 false lam1VT0 lam1VT1 M = true) (VBits.range_join (P := fun M => Lam.lchk 1 (fun e _ => e) 1 false lam1VT0 lam1VT1 M = true) (VBits.range_one 1 rfl lam1V_chk0_0) (VBits.range_one 2 rfl lam1V_chk0_1)) (VBits.range_join (P := fun M => Lam.lchk 1 (fun e _ => e) 1 false lam1VT0 lam1VT1 M = true) (VBits.range_one 3 rfl lam1V_chk0_2) (VBits.range_one 4 rfl lam1V_chk0_3)))

theorem lam1V_all0 : ∀ M < 2 ^ (2 * 1), Lam.lchk 1 (fun e _ => e) 1 false lam1VT0 lam1VT1 M = true :=
  VBits.forall_lt_of_range lam1V_blk0_0

theorem lam1V_blk1_0 : ∀ M, 0 ≤ M → M < 4 → Lam.lchk 1 (fun e _ => e) 1 true lam1VT1 lam1VT0 M = true :=
  (VBits.range_join (P := fun M => Lam.lchk 1 (fun e _ => e) 1 true lam1VT1 lam1VT0 M = true) (VBits.range_join (P := fun M => Lam.lchk 1 (fun e _ => e) 1 true lam1VT1 lam1VT0 M = true) (VBits.range_one 1 rfl lam1V_chk1_0) (VBits.range_one 2 rfl lam1V_chk1_1)) (VBits.range_join (P := fun M => Lam.lchk 1 (fun e _ => e) 1 true lam1VT1 lam1VT0 M = true) (VBits.range_one 3 rfl lam1V_chk1_2) (VBits.range_one 4 rfl lam1V_chk1_3)))

theorem lam1V_all1 : ∀ M < 2 ^ (2 * 1), Lam.lchk 1 (fun e _ => e) 1 true lam1VT1 lam1VT0 M = true :=
  VBits.forall_lt_of_range lam1V_blk1_0

/-- **Laminated configurations with 1 free row between vstripes slabs have density at most `1/2`.** -/
theorem laminated_vstripes_1_density_le_half : Lam.LamBound 1 (fun e _ => e) (1 / 2) :=
  Lam.laminated_density_le_half (b := 1) lam1VT1 lam1VT0 lam1V_nested1 lam1V_nested0 (by decide) lam1V_all1 lam1V_all0
