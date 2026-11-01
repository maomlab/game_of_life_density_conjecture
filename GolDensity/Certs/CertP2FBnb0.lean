import GolDensity.General
import GolDensity.Certs.CertP2FData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–31 for `certP2F`. -/

set_option maxHeartbeats 0 in
theorem certP2F_p0 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, false, false, false, false, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p1 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, false, false, false, false, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p2 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, false, false, false, true, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p3 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, false, false, false, true, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p4 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, false, false, true, false, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p5 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, false, false, true, false, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p6 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, false, false, true, true, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p7 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, false, false, true, true, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p8 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, false, true, false, false, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p9 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, false, true, false, false, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p10 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, false, true, false, true, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p11 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, false, true, false, true, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p12 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, false, true, true, false, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p13 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, false, true, true, false, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p14 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, false, true, true, true, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p15 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, false, true, true, true, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p16 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, true, false, false, false, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p17 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, true, false, false, false, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p18 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, true, false, false, true, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p19 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, true, false, false, true, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p20 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, true, false, true, false, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p21 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, true, false, true, false, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p22 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, true, false, true, true, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p23 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, true, false, true, true, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p24 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, true, true, false, false, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p25 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, true, true, false, false, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p26 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, true, true, false, true, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p27 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, true, true, false, true, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p28 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, true, true, true, false, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p29 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, true, true, true, false, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p30 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, true, true, true, true, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p31 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [false, true, true, true, true, true] certP2F.mfactors) = true := by
  decide +kernel
