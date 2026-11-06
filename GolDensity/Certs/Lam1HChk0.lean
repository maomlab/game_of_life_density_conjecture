import GolDensity.Laminated
import GolDensity.Certs.Lam1HData

/-! Bitsliced checks for laminated configurations (1 free row, hstripes slabs), part 0 of 1. -/

set_option maxRecDepth 100000

theorem lam1H_chk0_0 : Lam.lchk 1 (fun _ j => decide (j = 0)) 1 false lam1HT0 lam1HT1 0 = true := by decide +kernel
theorem lam1H_chk0_1 : Lam.lchk 1 (fun _ j => decide (j = 0)) 1 false lam1HT0 lam1HT1 1 = true := by decide +kernel
theorem lam1H_chk0_2 : Lam.lchk 1 (fun _ j => decide (j = 0)) 1 false lam1HT0 lam1HT1 2 = true := by decide +kernel
theorem lam1H_chk0_3 : Lam.lchk 1 (fun _ j => decide (j = 0)) 1 false lam1HT0 lam1HT1 3 = true := by decide +kernel
theorem lam1H_chk1_0 : Lam.lchk 1 (fun _ j => decide (j = 0)) 1 true lam1HT1 lam1HT0 0 = true := by decide +kernel
theorem lam1H_chk1_1 : Lam.lchk 1 (fun _ j => decide (j = 0)) 1 true lam1HT1 lam1HT0 1 = true := by decide +kernel
theorem lam1H_chk1_2 : Lam.lchk 1 (fun _ j => decide (j = 0)) 1 true lam1HT1 lam1HT0 2 = true := by decide +kernel
theorem lam1H_chk1_3 : Lam.lchk 1 (fun _ j => decide (j = 0)) 1 true lam1HT1 lam1HT0 3 = true := by decide +kernel
