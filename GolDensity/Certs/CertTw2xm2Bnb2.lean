import GolDensity.General
import GolDensity.Certs.CertTw2xm2Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 32–47 for `certTw2xm2`. -/

set_option maxHeartbeats 0 in
theorem certTw2xm2_p32 : bdfs certTw2xm2.base.c 14 6 (applyMPrefix 0 [true, false, false, false, false, false] certTw2xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm2_p33 : bdfs certTw2xm2.base.c 14 6 (applyMPrefix 0 [true, false, false, false, false, true] certTw2xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm2_p34 : bdfs certTw2xm2.base.c 14 6 (applyMPrefix 0 [true, false, false, false, true, false] certTw2xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm2_p35 : bdfs certTw2xm2.base.c 14 6 (applyMPrefix 0 [true, false, false, false, true, true] certTw2xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm2_p36 : bdfs certTw2xm2.base.c 14 6 (applyMPrefix 0 [true, false, false, true, false, false] certTw2xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm2_p37 : bdfs certTw2xm2.base.c 14 6 (applyMPrefix 0 [true, false, false, true, false, true] certTw2xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm2_p38 : bdfs certTw2xm2.base.c 14 6 (applyMPrefix 0 [true, false, false, true, true, false] certTw2xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm2_p39 : bdfs certTw2xm2.base.c 14 6 (applyMPrefix 0 [true, false, false, true, true, true] certTw2xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm2_p40 : bdfs certTw2xm2.base.c 14 6 (applyMPrefix 0 [true, false, true, false, false, false] certTw2xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm2_p41 : bdfs certTw2xm2.base.c 14 6 (applyMPrefix 0 [true, false, true, false, false, true] certTw2xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm2_p42 : bdfs certTw2xm2.base.c 14 6 (applyMPrefix 0 [true, false, true, false, true, false] certTw2xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm2_p43 : bdfs certTw2xm2.base.c 14 6 (applyMPrefix 0 [true, false, true, false, true, true] certTw2xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm2_p44 : bdfs certTw2xm2.base.c 14 6 (applyMPrefix 0 [true, false, true, true, false, false] certTw2xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm2_p45 : bdfs certTw2xm2.base.c 14 6 (applyMPrefix 0 [true, false, true, true, false, true] certTw2xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm2_p46 : bdfs certTw2xm2.base.c 14 6 (applyMPrefix 0 [true, false, true, true, true, false] certTw2xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm2_p47 : bdfs certTw2xm2.base.c 14 6 (applyMPrefix 0 [true, false, true, true, true, true] certTw2xm2.mfactors) = true := by
  decide +kernel
