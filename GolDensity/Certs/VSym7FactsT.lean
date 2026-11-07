import GolDensity.Certs.VSym7Data

/-! Finite facts of the symmetric certificate for vertical period 7 (T). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace VSym7
open VSym Bitslice

theorem f_tab_0 : (List.range' 0 1024).all (fun Y => decide (d.cOf Y < 687) && decide (d.gOf Y < 32) && (d.sg (d.gOf Y) (d.rep (d.cOf Y)) == Y)) = true := by
  decide +kernel
theorem f_tab_1 : (List.range' 1024 1024).all (fun Y => decide (d.cOf Y < 687) && decide (d.gOf Y < 32) && (d.sg (d.gOf Y) (d.rep (d.cOf Y)) == Y)) = true := by
  decide +kernel
theorem f_tab_2 : (List.range' 2048 1024).all (fun Y => decide (d.cOf Y < 687) && decide (d.gOf Y < 32) && (d.sg (d.gOf Y) (d.rep (d.cOf Y)) == Y)) = true := by
  decide +kernel
theorem f_tab_3 : (List.range' 3072 1024).all (fun Y => decide (d.cOf Y < 687) && decide (d.gOf Y < 32) && (d.sg (d.gOf Y) (d.rep (d.cOf Y)) == Y)) = true := by
  decide +kernel
theorem f_tab_4 : (List.range' 4096 1024).all (fun Y => decide (d.cOf Y < 687) && decide (d.gOf Y < 32) && (d.sg (d.gOf Y) (d.rep (d.cOf Y)) == Y)) = true := by
  decide +kernel
theorem f_tab_5 : (List.range' 5120 1024).all (fun Y => decide (d.cOf Y < 687) && decide (d.gOf Y < 32) && (d.sg (d.gOf Y) (d.rep (d.cOf Y)) == Y)) = true := by
  decide +kernel
theorem f_tab_6 : (List.range' 6144 1024).all (fun Y => decide (d.cOf Y < 687) && decide (d.gOf Y < 32) && (d.sg (d.gOf Y) (d.rep (d.cOf Y)) == Y)) = true := by
  decide +kernel
theorem f_tab_7 : (List.range' 7168 1024).all (fun Y => decide (d.cOf Y < 687) && decide (d.gOf Y < 32) && (d.sg (d.gOf Y) (d.rep (d.cOf Y)) == Y)) = true := by
  decide +kernel
theorem f_tab_8 : (List.range' 8192 1024).all (fun Y => decide (d.cOf Y < 687) && decide (d.gOf Y < 32) && (d.sg (d.gOf Y) (d.rep (d.cOf Y)) == Y)) = true := by
  decide +kernel
theorem f_tab_9 : (List.range' 9216 1024).all (fun Y => decide (d.cOf Y < 687) && decide (d.gOf Y < 32) && (d.sg (d.gOf Y) (d.rep (d.cOf Y)) == Y)) = true := by
  decide +kernel
theorem f_tab_10 : (List.range' 10240 1024).all (fun Y => decide (d.cOf Y < 687) && decide (d.gOf Y < 32) && (d.sg (d.gOf Y) (d.rep (d.cOf Y)) == Y)) = true := by
  decide +kernel
theorem f_tab_11 : (List.range' 11264 1024).all (fun Y => decide (d.cOf Y < 687) && decide (d.gOf Y < 32) && (d.sg (d.gOf Y) (d.rep (d.cOf Y)) == Y)) = true := by
  decide +kernel
theorem f_tab_12 : (List.range' 12288 1024).all (fun Y => decide (d.cOf Y < 687) && decide (d.gOf Y < 32) && (d.sg (d.gOf Y) (d.rep (d.cOf Y)) == Y)) = true := by
  decide +kernel
theorem f_tab_13 : (List.range' 13312 1024).all (fun Y => decide (d.cOf Y < 687) && decide (d.gOf Y < 32) && (d.sg (d.gOf Y) (d.rep (d.cOf Y)) == Y)) = true := by
  decide +kernel
theorem f_tab_14 : (List.range' 14336 1024).all (fun Y => decide (d.cOf Y < 687) && decide (d.gOf Y < 32) && (d.sg (d.gOf Y) (d.rep (d.cOf Y)) == Y)) = true := by
  decide +kernel
theorem f_tab_15 : (List.range' 15360 1024).all (fun Y => decide (d.cOf Y < 687) && decide (d.gOf Y < 32) && (d.sg (d.gOf Y) (d.rep (d.cOf Y)) == Y)) = true := by
  decide +kernel

end VSym7
