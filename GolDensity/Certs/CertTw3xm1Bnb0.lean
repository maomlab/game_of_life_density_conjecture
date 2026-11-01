import GolDensity.General
import GolDensity.Certs.CertTw3xm1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–15 for `certTw3xm1`. -/

set_option maxHeartbeats 0 in
theorem certTw3xm1_p0 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [false, false, false, false, false, false] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p1 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [false, false, false, false, false, true] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p2 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [false, false, false, false, true, false] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p3 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [false, false, false, false, true, true] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p4 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [false, false, false, true, false, false] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p5 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [false, false, false, true, false, true] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p6 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [false, false, false, true, true, false] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p7 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [false, false, false, true, true, true] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p8 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [false, false, true, false, false, false] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p9 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [false, false, true, false, false, true] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p10 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [false, false, true, false, true, false] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p11 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [false, false, true, false, true, true] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p12 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [false, false, true, true, false, false] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p13 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [false, false, true, true, false, true] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p14 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [false, false, true, true, true, false] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p15 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [false, false, true, true, true, true] certTw3xm1.mfactors) = true := by
  decide +kernel
