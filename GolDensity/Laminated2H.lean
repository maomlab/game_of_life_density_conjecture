import GolDensity.Laminated
import GolDensity.Certs.Lam2HChk0

/-!
# Laminated configurations: 2 free rows between hstripes slabs

`search/laminated_lean.py 2 hstripes`: the threshold planes of the Bellman–Ford potentials
(`GolDensity/Certs/Lam2HData.lean`), one kernel check per parity and middle column
(`GolDensity/Certs/Lam2HChk*.lean`), and `Lam.laminated_density_le_half`.
-/

set_option maxRecDepth 100000

theorem lam2H_nested0 : Bitslice.nestedOK lam2HT0 = true := by decide +kernel
theorem lam2H_nested1 : Bitslice.nestedOK lam2HT1 = true := by decide +kernel

theorem lam2H_blk0_0 : ∀ M, 0 ≤ M → M < 16 → Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 M = true :=
  (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 M = true) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 M = true) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 M = true) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 M = true) (VBits.range_one 1 rfl lam2H_chk0_0) (VBits.range_one 2 rfl lam2H_chk0_1)) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 M = true) (VBits.range_one 3 rfl lam2H_chk0_2) (VBits.range_one 4 rfl lam2H_chk0_3))) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 M = true) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 M = true) (VBits.range_one 5 rfl lam2H_chk0_4) (VBits.range_one 6 rfl lam2H_chk0_5)) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 M = true) (VBits.range_one 7 rfl lam2H_chk0_6) (VBits.range_one 8 rfl lam2H_chk0_7)))) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 M = true) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 M = true) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 M = true) (VBits.range_one 9 rfl lam2H_chk0_8) (VBits.range_one 10 rfl lam2H_chk0_9)) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 M = true) (VBits.range_one 11 rfl lam2H_chk0_10) (VBits.range_one 12 rfl lam2H_chk0_11))) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 M = true) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 M = true) (VBits.range_one 13 rfl lam2H_chk0_12) (VBits.range_one 14 rfl lam2H_chk0_13)) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 M = true) (VBits.range_one 15 rfl lam2H_chk0_14) (VBits.range_one 16 rfl lam2H_chk0_15)))))

theorem lam2H_all0 : ∀ M < 2 ^ (2 * 2), Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 M = true :=
  VBits.forall_lt_of_range lam2H_blk0_0

theorem lam2H_blk1_0 : ∀ M, 0 ≤ M → M < 16 → Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 M = true :=
  (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 M = true) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 M = true) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 M = true) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 M = true) (VBits.range_one 1 rfl lam2H_chk1_0) (VBits.range_one 2 rfl lam2H_chk1_1)) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 M = true) (VBits.range_one 3 rfl lam2H_chk1_2) (VBits.range_one 4 rfl lam2H_chk1_3))) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 M = true) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 M = true) (VBits.range_one 5 rfl lam2H_chk1_4) (VBits.range_one 6 rfl lam2H_chk1_5)) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 M = true) (VBits.range_one 7 rfl lam2H_chk1_6) (VBits.range_one 8 rfl lam2H_chk1_7)))) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 M = true) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 M = true) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 M = true) (VBits.range_one 9 rfl lam2H_chk1_8) (VBits.range_one 10 rfl lam2H_chk1_9)) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 M = true) (VBits.range_one 11 rfl lam2H_chk1_10) (VBits.range_one 12 rfl lam2H_chk1_11))) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 M = true) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 M = true) (VBits.range_one 13 rfl lam2H_chk1_12) (VBits.range_one 14 rfl lam2H_chk1_13)) (VBits.range_join (P := fun M => Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 M = true) (VBits.range_one 15 rfl lam2H_chk1_14) (VBits.range_one 16 rfl lam2H_chk1_15)))))

theorem lam2H_all1 : ∀ M < 2 ^ (2 * 2), Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 M = true :=
  VBits.forall_lt_of_range lam2H_blk1_0

/-- **Laminated configurations with 2 free rows between hstripes slabs have density at most `1/2`.** -/
theorem laminated_hstripes_2_density_le_half : Lam.LamBound 2 (fun _ j => decide (j = 0)) (1 / 2) :=
  Lam.laminated_density_le_half (b := 2) lam2HT1 lam2HT0 lam2H_nested1 lam2H_nested0 (by decide) lam2H_all1 lam2H_all0
