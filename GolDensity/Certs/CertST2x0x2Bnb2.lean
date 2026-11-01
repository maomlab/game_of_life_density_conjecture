import GolDensity.SpaceTimeR
import GolDensity.Certs.CertST2x0x2Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 32–47 for `certST2x0x2`. -/

set_option maxHeartbeats 0 in
theorem certST2x0x2_p32 : bdfs certST2x0x2.base.c 12 6 (applyMPrefix 0 [true, false, false, false, false, false] certST2x0x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2x0x2_p33 : bdfs certST2x0x2.base.c 12 6 (applyMPrefix 0 [true, false, false, false, false, true] certST2x0x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2x0x2_p34 : bdfs certST2x0x2.base.c 12 6 (applyMPrefix 0 [true, false, false, false, true, false] certST2x0x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2x0x2_p35 : bdfs certST2x0x2.base.c 12 6 (applyMPrefix 0 [true, false, false, false, true, true] certST2x0x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2x0x2_p36 : bdfs certST2x0x2.base.c 12 6 (applyMPrefix 0 [true, false, false, true, false, false] certST2x0x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2x0x2_p37 : bdfs certST2x0x2.base.c 12 6 (applyMPrefix 0 [true, false, false, true, false, true] certST2x0x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2x0x2_p38 : bdfs certST2x0x2.base.c 12 6 (applyMPrefix 0 [true, false, false, true, true, false] certST2x0x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2x0x2_p39 : bdfs certST2x0x2.base.c 12 6 (applyMPrefix 0 [true, false, false, true, true, true] certST2x0x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2x0x2_p40 : bdfs certST2x0x2.base.c 12 6 (applyMPrefix 0 [true, false, true, false, false, false] certST2x0x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2x0x2_p41 : bdfs certST2x0x2.base.c 12 6 (applyMPrefix 0 [true, false, true, false, false, true] certST2x0x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2x0x2_p42 : bdfs certST2x0x2.base.c 12 6 (applyMPrefix 0 [true, false, true, false, true, false] certST2x0x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2x0x2_p43 : bdfs certST2x0x2.base.c 12 6 (applyMPrefix 0 [true, false, true, false, true, true] certST2x0x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2x0x2_p44 : bdfs certST2x0x2.base.c 12 6 (applyMPrefix 0 [true, false, true, true, false, false] certST2x0x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2x0x2_p45 : bdfs certST2x0x2.base.c 12 6 (applyMPrefix 0 [true, false, true, true, false, true] certST2x0x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2x0x2_p46 : bdfs certST2x0x2.base.c 12 6 (applyMPrefix 0 [true, false, true, true, true, false] certST2x0x2.mfactorsR) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certST2x0x2_p47 : bdfs certST2x0x2.base.c 12 6 (applyMPrefix 0 [true, false, true, true, true, true] certST2x0x2.mfactorsR) = true := by
  decide +kernel
