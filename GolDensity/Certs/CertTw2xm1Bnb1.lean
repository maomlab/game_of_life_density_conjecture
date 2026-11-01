import GolDensity.General
import GolDensity.Certs.CertTw2xm1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 16–31 for `certTw2xm1`. -/

set_option maxHeartbeats 0 in
theorem certTw2xm1_p16 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, true, false, false, false, false] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p17 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, true, false, false, false, true] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p18 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, true, false, false, true, false] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p19 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, true, false, false, true, true] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p20 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, true, false, true, false, false] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p21 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, true, false, true, false, true] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p22 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, true, false, true, true, false] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p23 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, true, false, true, true, true] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p24 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, true, true, false, false, false] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p25 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, true, true, false, false, true] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p26 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, true, true, false, true, false] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p27 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, true, true, false, true, true] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p28 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, true, true, true, false, false] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p29 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, true, true, true, false, true] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p30 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, true, true, true, true, false] certTw2xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm1_p31 : bdfs certTw2xm1.base.c 12 6 (applyMPrefix 0 [false, true, true, true, true, true] certTw2xm1.mfactors) = true := by
  decide +kernel
