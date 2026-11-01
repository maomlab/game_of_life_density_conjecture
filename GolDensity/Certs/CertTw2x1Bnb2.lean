import GolDensity.General
import GolDensity.Certs.CertTw2x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 32–47 for `certTw2x1`. -/

set_option maxHeartbeats 0 in
theorem certTw2x1_p32 : bdfs certTw2x1.base.c 12 6 (applyMPrefix 0 [true, false, false, false, false, false] certTw2x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2x1_p33 : bdfs certTw2x1.base.c 12 6 (applyMPrefix 0 [true, false, false, false, false, true] certTw2x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2x1_p34 : bdfs certTw2x1.base.c 12 6 (applyMPrefix 0 [true, false, false, false, true, false] certTw2x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2x1_p35 : bdfs certTw2x1.base.c 12 6 (applyMPrefix 0 [true, false, false, false, true, true] certTw2x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2x1_p36 : bdfs certTw2x1.base.c 12 6 (applyMPrefix 0 [true, false, false, true, false, false] certTw2x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2x1_p37 : bdfs certTw2x1.base.c 12 6 (applyMPrefix 0 [true, false, false, true, false, true] certTw2x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2x1_p38 : bdfs certTw2x1.base.c 12 6 (applyMPrefix 0 [true, false, false, true, true, false] certTw2x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2x1_p39 : bdfs certTw2x1.base.c 12 6 (applyMPrefix 0 [true, false, false, true, true, true] certTw2x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2x1_p40 : bdfs certTw2x1.base.c 12 6 (applyMPrefix 0 [true, false, true, false, false, false] certTw2x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2x1_p41 : bdfs certTw2x1.base.c 12 6 (applyMPrefix 0 [true, false, true, false, false, true] certTw2x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2x1_p42 : bdfs certTw2x1.base.c 12 6 (applyMPrefix 0 [true, false, true, false, true, false] certTw2x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2x1_p43 : bdfs certTw2x1.base.c 12 6 (applyMPrefix 0 [true, false, true, false, true, true] certTw2x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2x1_p44 : bdfs certTw2x1.base.c 12 6 (applyMPrefix 0 [true, false, true, true, false, false] certTw2x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2x1_p45 : bdfs certTw2x1.base.c 12 6 (applyMPrefix 0 [true, false, true, true, false, true] certTw2x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2x1_p46 : bdfs certTw2x1.base.c 12 6 (applyMPrefix 0 [true, false, true, true, true, false] certTw2x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2x1_p47 : bdfs certTw2x1.base.c 12 6 (applyMPrefix 0 [true, false, true, true, true, true] certTw2x1.mfactors) = true := by
  decide +kernel
