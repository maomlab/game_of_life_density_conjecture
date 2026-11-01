import GolDensity.General
import GolDensity.Certs.CertTw1x2Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 32–47 for `certTw1x2`. -/

set_option maxHeartbeats 0 in
theorem certTw1x2_p32 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, false, false, false, false, false] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p33 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, false, false, false, false, true] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p34 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, false, false, false, true, false] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p35 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, false, false, false, true, true] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p36 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, false, false, true, false, false] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p37 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, false, false, true, false, true] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p38 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, false, false, true, true, false] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p39 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, false, false, true, true, true] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p40 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, false, true, false, false, false] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p41 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, false, true, false, false, true] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p42 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, false, true, false, true, false] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p43 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, false, true, false, true, true] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p44 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, false, true, true, false, false] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p45 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, false, true, true, false, true] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p46 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, false, true, true, true, false] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p47 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, false, true, true, true, true] certTw1x2.mfactors) = true := by
  decide +kernel
