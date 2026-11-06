import GolDensity.Laminated
import GolDensity.Certs.Lam1VData

/-! Bitsliced checks for laminated configurations (1 free row, vstripes slabs), part 0 of 1. -/

set_option maxRecDepth 100000

theorem lam1V_chk0_0 : Lam.lchk 1 (fun e _ => e) 1 false lam1VT0 lam1VT1 0 = true := by decide +kernel
theorem lam1V_chk0_1 : Lam.lchk 1 (fun e _ => e) 1 false lam1VT0 lam1VT1 1 = true := by decide +kernel
theorem lam1V_chk0_2 : Lam.lchk 1 (fun e _ => e) 1 false lam1VT0 lam1VT1 2 = true := by decide +kernel
theorem lam1V_chk0_3 : Lam.lchk 1 (fun e _ => e) 1 false lam1VT0 lam1VT1 3 = true := by decide +kernel
theorem lam1V_chk1_0 : Lam.lchk 1 (fun e _ => e) 1 true lam1VT1 lam1VT0 0 = true := by decide +kernel
theorem lam1V_chk1_1 : Lam.lchk 1 (fun e _ => e) 1 true lam1VT1 lam1VT0 1 = true := by decide +kernel
theorem lam1V_chk1_2 : Lam.lchk 1 (fun e _ => e) 1 true lam1VT1 lam1VT0 2 = true := by decide +kernel
theorem lam1V_chk1_3 : Lam.lchk 1 (fun e _ => e) 1 true lam1VT1 lam1VT0 3 = true := by decide +kernel
