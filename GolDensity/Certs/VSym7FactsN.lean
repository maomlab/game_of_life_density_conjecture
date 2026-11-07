import GolDensity.Certs.VSym7Data

/-! Finite facts of the symmetric certificate for vertical period 7 (N). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7
open VSym Bitslice

theorem f_pos : d.pos.all (fun ls => ls.all fun l => l.all fun P => decide (P < 16384)) = true := by
  decide +kernel
theorem f_nested : (List.range 687).all (fun i => nestedOK (d.rows i)) = true := by
  decide +kernel
theorem f_len : d.pos.all (fun ls => decide (ls.length ≤ 7)) = true := by
  decide +kernel

end VSym7
