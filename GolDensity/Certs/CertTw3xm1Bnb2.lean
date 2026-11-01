import GolDensity.General
import GolDensity.Certs.CertTw3xm1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 32–47 for `certTw3xm1`. -/

set_option maxHeartbeats 0 in
theorem certTw3xm1_p32 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, false, false, false, false, false] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p33 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, false, false, false, false, true] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p34 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, false, false, false, true, false] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p35 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, false, false, false, true, true] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p36 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, false, false, true, false, false] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p37 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, false, false, true, false, true] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p38 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, false, false, true, true, false] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p39 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, false, false, true, true, true] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p40 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, false, true, false, false, false] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p41 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, false, true, false, false, true] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p42 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, false, true, false, true, false] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p43 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, false, true, false, true, true] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p44 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, false, true, true, false, false] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p45 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, false, true, true, false, true] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p46 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, false, true, true, true, false] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p47 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, false, true, true, true, true] certTw3xm1.mfactors) = true := by
  decide +kernel
