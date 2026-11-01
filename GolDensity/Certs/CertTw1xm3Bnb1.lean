import GolDensity.General
import GolDensity.Certs.CertTw1xm3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 16–31 for `certTw1xm3`. -/

set_option maxHeartbeats 0 in
theorem certTw1xm3_p16 : bdfs certTw1xm3.base.c 16 6 (applyMPrefix 0 [false, true, false, false, false, false] certTw1xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm3_p17 : bdfs certTw1xm3.base.c 16 6 (applyMPrefix 0 [false, true, false, false, false, true] certTw1xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm3_p18 : bdfs certTw1xm3.base.c 16 6 (applyMPrefix 0 [false, true, false, false, true, false] certTw1xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm3_p19 : bdfs certTw1xm3.base.c 16 6 (applyMPrefix 0 [false, true, false, false, true, true] certTw1xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm3_p20 : bdfs certTw1xm3.base.c 16 6 (applyMPrefix 0 [false, true, false, true, false, false] certTw1xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm3_p21 : bdfs certTw1xm3.base.c 16 6 (applyMPrefix 0 [false, true, false, true, false, true] certTw1xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm3_p22 : bdfs certTw1xm3.base.c 16 6 (applyMPrefix 0 [false, true, false, true, true, false] certTw1xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm3_p23 : bdfs certTw1xm3.base.c 16 6 (applyMPrefix 0 [false, true, false, true, true, true] certTw1xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm3_p24 : bdfs certTw1xm3.base.c 16 6 (applyMPrefix 0 [false, true, true, false, false, false] certTw1xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm3_p25 : bdfs certTw1xm3.base.c 16 6 (applyMPrefix 0 [false, true, true, false, false, true] certTw1xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm3_p26 : bdfs certTw1xm3.base.c 16 6 (applyMPrefix 0 [false, true, true, false, true, false] certTw1xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm3_p27 : bdfs certTw1xm3.base.c 16 6 (applyMPrefix 0 [false, true, true, false, true, true] certTw1xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm3_p28 : bdfs certTw1xm3.base.c 16 6 (applyMPrefix 0 [false, true, true, true, false, false] certTw1xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm3_p29 : bdfs certTw1xm3.base.c 16 6 (applyMPrefix 0 [false, true, true, true, false, true] certTw1xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm3_p30 : bdfs certTw1xm3.base.c 16 6 (applyMPrefix 0 [false, true, true, true, true, false] certTw1xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1xm3_p31 : bdfs certTw1xm3.base.c 16 6 (applyMPrefix 0 [false, true, true, true, true, true] certTw1xm3.mfactors) = true := by
  decide +kernel
