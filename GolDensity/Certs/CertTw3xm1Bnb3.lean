import GolDensity.General
import GolDensity.Certs.CertTw3xm1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 48–63 for `certTw3xm1`. -/

set_option maxHeartbeats 0 in
theorem certTw3xm1_p48 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, true, false, false, false, false] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p49 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, true, false, false, false, true] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p50 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, true, false, false, true, false] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p51 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, true, false, false, true, true] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p52 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, true, false, true, false, false] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p53 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, true, false, true, false, true] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p54 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, true, false, true, true, false] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p55 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, true, false, true, true, true] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p56 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, true, true, false, false, false] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p57 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, true, true, false, false, true] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p58 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, true, true, false, true, false] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p59 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, true, true, false, true, true] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p60 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, true, true, true, false, false] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p61 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, true, true, true, false, true] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p62 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, true, true, true, true, false] certTw3xm1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3xm1_p63 : bdfs certTw3xm1.base.c 16 6 (applyMPrefix 0 [true, true, true, true, true, true] certTw3xm1.mfactors) = true := by
  decide +kernel
