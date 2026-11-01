import GolDensity.General
import GolDensity.Certs.CertP2F43Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–31 for `certP2F43`. -/

set_option maxHeartbeats 0 in
theorem certP2F43_p0 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, false, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p1 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, false, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p2 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, false, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p3 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, false, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p4 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, false, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p5 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, false, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p6 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, false, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p7 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, false, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p8 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, false, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p9 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, false, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p10 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, false, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p11 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, false, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p12 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, false, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p13 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, false, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p14 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, false, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p15 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, false, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p16 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, true, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p17 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, true, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p18 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, true, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p19 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, true, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p20 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, true, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p21 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, true, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p22 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, true, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p23 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, true, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p24 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, true, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p25 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, true, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p26 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, true, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p27 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, true, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p28 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, true, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p29 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, true, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p30 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, true, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p31 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, false, true, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel
