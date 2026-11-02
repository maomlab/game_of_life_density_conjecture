import GolDensity.General
import GolDensity.Certs.CertTw4x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 48–63 for `certTw4x1`. -/

set_option maxHeartbeats 0 in
theorem certTw4x1_p48 : bdfs certTw4x1.base.c 16 6 (applyMPrefix 0 [true, true, false, false, false, false] certTw4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw4x1_p49 : bdfs certTw4x1.base.c 16 6 (applyMPrefix 0 [true, true, false, false, false, true] certTw4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw4x1_p50 : bdfs certTw4x1.base.c 16 6 (applyMPrefix 0 [true, true, false, false, true, false] certTw4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw4x1_p51 : bdfs certTw4x1.base.c 16 6 (applyMPrefix 0 [true, true, false, false, true, true] certTw4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw4x1_p52 : bdfs certTw4x1.base.c 16 6 (applyMPrefix 0 [true, true, false, true, false, false] certTw4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw4x1_p53 : bdfs certTw4x1.base.c 16 6 (applyMPrefix 0 [true, true, false, true, false, true] certTw4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw4x1_p54 : bdfs certTw4x1.base.c 16 6 (applyMPrefix 0 [true, true, false, true, true, false] certTw4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw4x1_p55 : bdfs certTw4x1.base.c 16 6 (applyMPrefix 0 [true, true, false, true, true, true] certTw4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw4x1_p56 : bdfs certTw4x1.base.c 16 6 (applyMPrefix 0 [true, true, true, false, false, false] certTw4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw4x1_p57 : bdfs certTw4x1.base.c 16 6 (applyMPrefix 0 [true, true, true, false, false, true] certTw4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw4x1_p58 : bdfs certTw4x1.base.c 16 6 (applyMPrefix 0 [true, true, true, false, true, false] certTw4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw4x1_p59 : bdfs certTw4x1.base.c 16 6 (applyMPrefix 0 [true, true, true, false, true, true] certTw4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw4x1_p60 : bdfs certTw4x1.base.c 16 6 (applyMPrefix 0 [true, true, true, true, false, false] certTw4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw4x1_p61 : bdfs certTw4x1.base.c 16 6 (applyMPrefix 0 [true, true, true, true, false, true] certTw4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw4x1_p62 : bdfs certTw4x1.base.c 16 6 (applyMPrefix 0 [true, true, true, true, true, false] certTw4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw4x1_p63 : bdfs certTw4x1.base.c 16 6 (applyMPrefix 0 [true, true, true, true, true, true] certTw4x1.mfactors) = true := by
  decide +kernel
