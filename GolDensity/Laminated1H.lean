import GolDensity.Laminated
import GolDensity.Certs.Lam1HChk0

/-!
# Laminated configurations: 1 free row between hstripes slabs

`search/laminated_lean.py 1 hstripes`: the threshold planes of the Bellman–Ford potentials
(`GolDensity/Certs/Lam1HData.lean`), one kernel check per parity and middle column
(`GolDensity/Certs/Lam1HChk*.lean`), and `Lam.laminated_density_le_half`.
-/

set_option maxRecDepth 100000

theorem lam1H_nested0 : Bitslice.nestedOK lam1HT0 = true := by decide +kernel
theorem lam1H_nested1 : Bitslice.nestedOK lam1HT1 = true := by decide +kernel

theorem lam1H_blk0_0 : ∀ M, 0 ≤ M → M < 4 → Lam.lchk 1 (fun _ j => decide (j = 0)) 1 false lam1HT0 lam1HT1 M = true :=
  (VBits.range_join (P := fun M => Lam.lchk 1 (fun _ j => decide (j = 0)) 1 false lam1HT0 lam1HT1 M = true) (VBits.range_join (P := fun M => Lam.lchk 1 (fun _ j => decide (j = 0)) 1 false lam1HT0 lam1HT1 M = true) (VBits.range_one 1 rfl lam1H_chk0_0) (VBits.range_one 2 rfl lam1H_chk0_1)) (VBits.range_join (P := fun M => Lam.lchk 1 (fun _ j => decide (j = 0)) 1 false lam1HT0 lam1HT1 M = true) (VBits.range_one 3 rfl lam1H_chk0_2) (VBits.range_one 4 rfl lam1H_chk0_3)))

theorem lam1H_all0 : ∀ M < 2 ^ (2 * 1), Lam.lchk 1 (fun _ j => decide (j = 0)) 1 false lam1HT0 lam1HT1 M = true :=
  VBits.forall_lt_of_range lam1H_blk0_0

theorem lam1H_blk1_0 : ∀ M, 0 ≤ M → M < 4 → Lam.lchk 1 (fun _ j => decide (j = 0)) 1 true lam1HT1 lam1HT0 M = true :=
  (VBits.range_join (P := fun M => Lam.lchk 1 (fun _ j => decide (j = 0)) 1 true lam1HT1 lam1HT0 M = true) (VBits.range_join (P := fun M => Lam.lchk 1 (fun _ j => decide (j = 0)) 1 true lam1HT1 lam1HT0 M = true) (VBits.range_one 1 rfl lam1H_chk1_0) (VBits.range_one 2 rfl lam1H_chk1_1)) (VBits.range_join (P := fun M => Lam.lchk 1 (fun _ j => decide (j = 0)) 1 true lam1HT1 lam1HT0 M = true) (VBits.range_one 3 rfl lam1H_chk1_2) (VBits.range_one 4 rfl lam1H_chk1_3)))

theorem lam1H_all1 : ∀ M < 2 ^ (2 * 1), Lam.lchk 1 (fun _ j => decide (j = 0)) 1 true lam1HT1 lam1HT0 M = true :=
  VBits.forall_lt_of_range lam1H_blk1_0

/-- **Laminated configurations with 1 free row between hstripes slabs have density at most `1/2`.** -/
theorem laminated_hstripes_1_density_le_half : Lam.LamBound 1 (fun _ j => decide (j = 0)) (1 / 2) :=
  Lam.laminated_density_le_half (b := 1) lam1HT1 lam1HT0 lam1H_nested1 lam1H_nested0 (by decide) lam1H_all1 lam1H_all0
