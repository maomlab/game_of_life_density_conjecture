import GolDensity.Laminated
import GolDensity.Certs.Lam2HData

/-! Bitsliced checks for laminated configurations (2 free rows, hstripes slabs), part 0 of 1. -/

set_option maxRecDepth 100000

theorem lam2H_chk0_0 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 0 = true := by decide +kernel
theorem lam2H_chk0_1 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 1 = true := by decide +kernel
theorem lam2H_chk0_2 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 2 = true := by decide +kernel
theorem lam2H_chk0_3 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 3 = true := by decide +kernel
theorem lam2H_chk0_4 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 4 = true := by decide +kernel
theorem lam2H_chk0_5 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 5 = true := by decide +kernel
theorem lam2H_chk0_6 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 6 = true := by decide +kernel
theorem lam2H_chk0_7 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 7 = true := by decide +kernel
theorem lam2H_chk0_8 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 8 = true := by decide +kernel
theorem lam2H_chk0_9 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 9 = true := by decide +kernel
theorem lam2H_chk0_10 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 10 = true := by decide +kernel
theorem lam2H_chk0_11 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 11 = true := by decide +kernel
theorem lam2H_chk0_12 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 12 = true := by decide +kernel
theorem lam2H_chk0_13 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 13 = true := by decide +kernel
theorem lam2H_chk0_14 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 14 = true := by decide +kernel
theorem lam2H_chk0_15 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 false lam2HT0 lam2HT1 15 = true := by decide +kernel
theorem lam2H_chk1_0 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 0 = true := by decide +kernel
theorem lam2H_chk1_1 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 1 = true := by decide +kernel
theorem lam2H_chk1_2 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 2 = true := by decide +kernel
theorem lam2H_chk1_3 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 3 = true := by decide +kernel
theorem lam2H_chk1_4 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 4 = true := by decide +kernel
theorem lam2H_chk1_5 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 5 = true := by decide +kernel
theorem lam2H_chk1_6 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 6 = true := by decide +kernel
theorem lam2H_chk1_7 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 7 = true := by decide +kernel
theorem lam2H_chk1_8 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 8 = true := by decide +kernel
theorem lam2H_chk1_9 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 9 = true := by decide +kernel
theorem lam2H_chk1_10 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 10 = true := by decide +kernel
theorem lam2H_chk1_11 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 11 = true := by decide +kernel
theorem lam2H_chk1_12 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 12 = true := by decide +kernel
theorem lam2H_chk1_13 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 13 = true := by decide +kernel
theorem lam2H_chk1_14 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 14 = true := by decide +kernel
theorem lam2H_chk1_15 : Lam.lchk 2 (fun _ j => decide (j = 0)) 2 true lam2HT1 lam2HT0 15 = true := by decide +kernel
