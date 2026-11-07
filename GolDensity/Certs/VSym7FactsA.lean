import GolDensity.Certs.VSym7Data

/-! Finite facts of the symmetric certificate for vertical period 7 (A). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7
open VSym Bitslice

theorem f_sym : (List.range 32).all (fun g => symOK d.p (d.el g).1 (d.el g).2.1) = true := by
  decide +kernel
theorem f_inv_lt : (List.range 32).all (fun g => decide (d.invOf g < 32)) = true := by
  decide +kernel
theorem f_inv_l : (List.range 32).all (fun g => (d.perm (d.invOf g)).map (fun s => (d.perm g).getD s 0) == List.range (2 * d.p)) = true := by
  decide +kernel
theorem f_inv_r : (List.range 32).all (fun g => (d.perm g).map (fun s => (d.perm (d.invOf g)).getD s 0) == List.range (2 * d.p)) = true := by
  decide +kernel
theorem f_mul_lt : (List.range 32).all (fun i => (List.range 32).all fun j => decide (d.mulOf i j < 32)) = true := by
  decide +kernel
theorem f_mul_eq : (List.range 32).all (fun i => (List.range 32).all fun j => (d.perm i).map (fun s => (d.perm j).getD s 0) == d.perm (d.mulOf i j)) = true := by
  decide +kernel
theorem f_sorted : (List.range 686).all (fun i => decide (d.rep i < d.rep (i + 1))) = true := by
  decide +kernel
theorem f_omin : (List.range 687).all (fun i => (List.range 32).all fun g => decide (d.rep i ≤ d.sg g (d.rep i))) = true := by
  decide +kernel

end VSym7
