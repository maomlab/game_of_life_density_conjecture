import GolDensity.General
import GolDensity.Certs.CertTw3x2Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 32–47 for `certTw3x2`. -/

set_option maxHeartbeats 0 in
theorem certTw3x2_p32 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, false, false, false, false, false] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p33 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, false, false, false, false, true] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p34 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, false, false, false, true, false] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p35 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, false, false, false, true, true] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p36 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, false, false, true, false, false] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p37 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, false, false, true, false, true] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p38 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, false, false, true, true, false] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p39 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, false, false, true, true, true] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p40 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, false, true, false, false, false] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p41 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, false, true, false, false, true] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p42 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, false, true, false, true, false] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p43 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, false, true, false, true, true] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p44 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, false, true, true, false, false] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p45 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, false, true, true, false, true] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p46 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, false, true, true, true, false] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p47 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, false, true, true, true, true] certTw3x2.mfactors) = true := by
  decide +kernel
