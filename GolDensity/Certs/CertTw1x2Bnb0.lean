import GolDensity.General
import GolDensity.Certs.CertTw1x2Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–15 for `certTw1x2`. -/

set_option maxHeartbeats 0 in
theorem certTw1x2_p0 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [false, false, false, false, false, false] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p1 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [false, false, false, false, false, true] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p2 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [false, false, false, false, true, false] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p3 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [false, false, false, false, true, true] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p4 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [false, false, false, true, false, false] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p5 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [false, false, false, true, false, true] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p6 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [false, false, false, true, true, false] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p7 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [false, false, false, true, true, true] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p8 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [false, false, true, false, false, false] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p9 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [false, false, true, false, false, true] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p10 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [false, false, true, false, true, false] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p11 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [false, false, true, false, true, true] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p12 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [false, false, true, true, false, false] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p13 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [false, false, true, true, false, true] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p14 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [false, false, true, true, true, false] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p15 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [false, false, true, true, true, true] certTw1x2.mfactors) = true := by
  decide +kernel
