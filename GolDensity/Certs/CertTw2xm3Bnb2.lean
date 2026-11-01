import GolDensity.General
import GolDensity.Certs.CertTw2xm3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 32–47 for `certTw2xm3`. -/

set_option maxHeartbeats 0 in
theorem certTw2xm3_p32 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, false, false, false, false, false] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p33 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, false, false, false, false, true] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p34 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, false, false, false, true, false] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p35 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, false, false, false, true, true] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p36 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, false, false, true, false, false] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p37 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, false, false, true, false, true] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p38 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, false, false, true, true, false] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p39 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, false, false, true, true, true] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p40 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, false, true, false, false, false] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p41 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, false, true, false, false, true] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p42 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, false, true, false, true, false] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p43 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, false, true, false, true, true] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p44 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, false, true, true, false, false] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p45 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, false, true, true, false, true] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p46 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, false, true, true, true, false] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p47 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, false, true, true, true, true] certTw2xm3.mfactors) = true := by
  decide +kernel
