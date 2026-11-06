import GolDensity.Laminated
import GolDensity.Certs.Lam1DData

/-! Bitsliced checks for laminated configurations (1 free row, dead slabs), part 0 of 1. -/

set_option maxRecDepth 100000

theorem lam1D_chk0_0 : Lam.lchk 1 (fun _ _ => false) 3 false lam1DT0 lam1DT1 0 = true := by decide +kernel
theorem lam1D_chk0_1 : Lam.lchk 1 (fun _ _ => false) 3 false lam1DT0 lam1DT1 1 = true := by decide +kernel
theorem lam1D_chk0_2 : Lam.lchk 1 (fun _ _ => false) 3 false lam1DT0 lam1DT1 2 = true := by decide +kernel
theorem lam1D_chk0_3 : Lam.lchk 1 (fun _ _ => false) 3 false lam1DT0 lam1DT1 3 = true := by decide +kernel
theorem lam1D_chk1_0 : Lam.lchk 1 (fun _ _ => false) 3 true lam1DT1 lam1DT0 0 = true := by decide +kernel
theorem lam1D_chk1_1 : Lam.lchk 1 (fun _ _ => false) 3 true lam1DT1 lam1DT0 1 = true := by decide +kernel
theorem lam1D_chk1_2 : Lam.lchk 1 (fun _ _ => false) 3 true lam1DT1 lam1DT0 2 = true := by decide +kernel
theorem lam1D_chk1_3 : Lam.lchk 1 (fun _ _ => false) 3 true lam1DT1 lam1DT0 3 = true := by decide +kernel
