import GolDensity.General
import GolDensity.Certs.CertTw3x2Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 48–63 for `certTw3x2`. -/

set_option maxHeartbeats 0 in
theorem certTw3x2_p48 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, true, false, false, false, false] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p49 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, true, false, false, false, true] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p50 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, true, false, false, true, false] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p51 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, true, false, false, true, true] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p52 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, true, false, true, false, false] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p53 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, true, false, true, false, true] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p54 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, true, false, true, true, false] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p55 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, true, false, true, true, true] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p56 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, true, true, false, false, false] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p57 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, true, true, false, false, true] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p58 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, true, true, false, true, false] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p59 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, true, true, false, true, true] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p60 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, true, true, true, false, false] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p61 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, true, true, true, false, true] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p62 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, true, true, true, true, false] certTw3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw3x2_p63 : bdfs certTw3x2.base.c 16 6 (applyMPrefix 0 [true, true, true, true, true, true] certTw3x2.mfactors) = true := by
  decide +kernel
