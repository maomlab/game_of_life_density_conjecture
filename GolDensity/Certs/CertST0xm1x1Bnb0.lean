import GolDensity.SpaceTime
import GolDensity.Certs.CertST0xm1x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–31 for `certST0xm1x1`. -/

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p0 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [false, false, false, false, false] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p1 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [false, false, false, false, true] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p2 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [false, false, false, true, false] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p3 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [false, false, false, true, true] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p4 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [false, false, true, false, false] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p5 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [false, false, true, false, true] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p6 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [false, false, true, true, false] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p7 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [false, false, true, true, true] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p8 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [false, true, false, false, false] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p9 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [false, true, false, false, true] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p10 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [false, true, false, true, false] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p11 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [false, true, false, true, true] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p12 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [false, true, true, false, false] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p13 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [false, true, true, false, true] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p14 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [false, true, true, true, false] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p15 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [false, true, true, true, true] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p16 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [true, false, false, false, false] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p17 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [true, false, false, false, true] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p18 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [true, false, false, true, false] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p19 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [true, false, false, true, true] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p20 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [true, false, true, false, false] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p21 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [true, false, true, false, true] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p22 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [true, false, true, true, false] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p23 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [true, false, true, true, true] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p24 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [true, true, false, false, false] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p25 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [true, true, false, false, true] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p26 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [true, true, false, true, false] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p27 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [true, true, false, true, true] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p28 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [true, true, true, false, false] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p29 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [true, true, true, false, true] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p30 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [true, true, true, true, false] certST0xm1x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST0xm1x1_p31 : bdfs certST0xm1x1.base.c 4 5 (applyMPrefix 0 [true, true, true, true, true] certST0xm1x1.mfactors) = true := by
  decide +kernel
