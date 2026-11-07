import GolDensity.Certs.VSym7Data

/-! Finite facts of the symmetric certificate for vertical period 7 (S). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7
open VSym Bitslice

theorem f_stab_0 : (List.range' 0 48).all (fun i => (List.range 32).all fun g => !(d.sg g (d.rep i) == d.rep i) || (d.pos.getD i []).all fun l => l.all fun P => (ofPos l).testBit (d.sg g P)) = true := by
  decide +kernel
theorem f_stab_1 : (List.range' 48 48).all (fun i => (List.range 32).all fun g => !(d.sg g (d.rep i) == d.rep i) || (d.pos.getD i []).all fun l => l.all fun P => (ofPos l).testBit (d.sg g P)) = true := by
  decide +kernel
theorem f_stab_2 : (List.range' 96 48).all (fun i => (List.range 32).all fun g => !(d.sg g (d.rep i) == d.rep i) || (d.pos.getD i []).all fun l => l.all fun P => (ofPos l).testBit (d.sg g P)) = true := by
  decide +kernel
theorem f_stab_3 : (List.range' 144 48).all (fun i => (List.range 32).all fun g => !(d.sg g (d.rep i) == d.rep i) || (d.pos.getD i []).all fun l => l.all fun P => (ofPos l).testBit (d.sg g P)) = true := by
  decide +kernel
theorem f_stab_4 : (List.range' 192 48).all (fun i => (List.range 32).all fun g => !(d.sg g (d.rep i) == d.rep i) || (d.pos.getD i []).all fun l => l.all fun P => (ofPos l).testBit (d.sg g P)) = true := by
  decide +kernel
theorem f_stab_5 : (List.range' 240 48).all (fun i => (List.range 32).all fun g => !(d.sg g (d.rep i) == d.rep i) || (d.pos.getD i []).all fun l => l.all fun P => (ofPos l).testBit (d.sg g P)) = true := by
  decide +kernel
theorem f_stab_6 : (List.range' 288 48).all (fun i => (List.range 32).all fun g => !(d.sg g (d.rep i) == d.rep i) || (d.pos.getD i []).all fun l => l.all fun P => (ofPos l).testBit (d.sg g P)) = true := by
  decide +kernel
theorem f_stab_7 : (List.range' 336 48).all (fun i => (List.range 32).all fun g => !(d.sg g (d.rep i) == d.rep i) || (d.pos.getD i []).all fun l => l.all fun P => (ofPos l).testBit (d.sg g P)) = true := by
  decide +kernel
theorem f_stab_8 : (List.range' 384 48).all (fun i => (List.range 32).all fun g => !(d.sg g (d.rep i) == d.rep i) || (d.pos.getD i []).all fun l => l.all fun P => (ofPos l).testBit (d.sg g P)) = true := by
  decide +kernel
theorem f_stab_9 : (List.range' 432 48).all (fun i => (List.range 32).all fun g => !(d.sg g (d.rep i) == d.rep i) || (d.pos.getD i []).all fun l => l.all fun P => (ofPos l).testBit (d.sg g P)) = true := by
  decide +kernel
theorem f_stab_10 : (List.range' 480 48).all (fun i => (List.range 32).all fun g => !(d.sg g (d.rep i) == d.rep i) || (d.pos.getD i []).all fun l => l.all fun P => (ofPos l).testBit (d.sg g P)) = true := by
  decide +kernel
theorem f_stab_11 : (List.range' 528 48).all (fun i => (List.range 32).all fun g => !(d.sg g (d.rep i) == d.rep i) || (d.pos.getD i []).all fun l => l.all fun P => (ofPos l).testBit (d.sg g P)) = true := by
  decide +kernel
theorem f_stab_12 : (List.range' 576 48).all (fun i => (List.range 32).all fun g => !(d.sg g (d.rep i) == d.rep i) || (d.pos.getD i []).all fun l => l.all fun P => (ofPos l).testBit (d.sg g P)) = true := by
  decide +kernel
theorem f_stab_13 : (List.range' 624 48).all (fun i => (List.range 32).all fun g => !(d.sg g (d.rep i) == d.rep i) || (d.pos.getD i []).all fun l => l.all fun P => (ofPos l).testBit (d.sg g P)) = true := by
  decide +kernel
theorem f_stab_14 : (List.range' 672 15).all (fun i => (List.range 32).all fun g => !(d.sg g (d.rep i) == d.rep i) || (d.pos.getD i []).all fun l => l.all fun P => (ofPos l).testBit (d.sg g P)) = true := by
  decide +kernel

end VSym7
