import GolDensity.General
import GolDensity.Certs.CertTw3xm2Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 48–63 for `certTw3xm2`. -/

set_option maxHeartbeats 0 in
theorem certTw3xm2_p48 : bdfs certTw3xm2.base.c 16 6 (applyMPrefix 0 [true, true, false, false, false, false] certTw3xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm2_p49 : bdfs certTw3xm2.base.c 16 6 (applyMPrefix 0 [true, true, false, false, false, true] certTw3xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm2_p50 : bdfs certTw3xm2.base.c 16 6 (applyMPrefix 0 [true, true, false, false, true, false] certTw3xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm2_p51 : bdfs certTw3xm2.base.c 16 6 (applyMPrefix 0 [true, true, false, false, true, true] certTw3xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm2_p52 : bdfs certTw3xm2.base.c 16 6 (applyMPrefix 0 [true, true, false, true, false, false] certTw3xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm2_p53 : bdfs certTw3xm2.base.c 16 6 (applyMPrefix 0 [true, true, false, true, false, true] certTw3xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm2_p54 : bdfs certTw3xm2.base.c 16 6 (applyMPrefix 0 [true, true, false, true, true, false] certTw3xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm2_p55 : bdfs certTw3xm2.base.c 16 6 (applyMPrefix 0 [true, true, false, true, true, true] certTw3xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm2_p56 : bdfs certTw3xm2.base.c 16 6 (applyMPrefix 0 [true, true, true, false, false, false] certTw3xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm2_p57 : bdfs certTw3xm2.base.c 16 6 (applyMPrefix 0 [true, true, true, false, false, true] certTw3xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm2_p58 : bdfs certTw3xm2.base.c 16 6 (applyMPrefix 0 [true, true, true, false, true, false] certTw3xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm2_p59 : bdfs certTw3xm2.base.c 16 6 (applyMPrefix 0 [true, true, true, false, true, true] certTw3xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm2_p60 : bdfs certTw3xm2.base.c 16 6 (applyMPrefix 0 [true, true, true, true, false, false] certTw3xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm2_p61 : bdfs certTw3xm2.base.c 16 6 (applyMPrefix 0 [true, true, true, true, false, true] certTw3xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm2_p62 : bdfs certTw3xm2.base.c 16 6 (applyMPrefix 0 [true, true, true, true, true, false] certTw3xm2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm2_p63 : bdfs certTw3xm2.base.c 16 6 (applyMPrefix 0 [true, true, true, true, true, true] certTw3xm2.mfactors) = true := by
  decide +kernel
