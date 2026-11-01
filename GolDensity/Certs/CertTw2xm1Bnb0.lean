import GolDensity.General
import GolDensity.Certs.CertTw2xm1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–15 for `certTw2xm1`. -/

set_option maxHeartbeats 0 in
theorem certTw2xm1_p0 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, false, false, false, false, false] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p1 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, false, false, false, false, true] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p2 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, false, false, false, true, false] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p3 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, false, false, false, true, true] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p4 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, false, false, true, false, false] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p5 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, false, false, true, false, true] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p6 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, false, false, true, true, false] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p7 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, false, false, true, true, true] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p8 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, false, true, false, false, false] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p9 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, false, true, false, false, true] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p10 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, false, true, false, true, false] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p11 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, false, true, false, true, true] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p12 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, false, true, true, false, false] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p13 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, false, true, true, false, true] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p14 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, false, true, true, true, false] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p15 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, false, true, true, true, true] certTw2xm1.mfactors) = true := by
  decide +kernel
