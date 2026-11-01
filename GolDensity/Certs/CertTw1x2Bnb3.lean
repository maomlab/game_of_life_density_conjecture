import GolDensity.General
import GolDensity.Certs.CertTw1x2Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 48–63 for `certTw1x2`. -/

set_option maxHeartbeats 0 in
theorem certTw1x2_p48 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, true, false, false, false, false] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p49 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, true, false, false, false, true] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p50 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, true, false, false, true, false] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p51 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, true, false, false, true, true] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p52 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, true, false, true, false, false] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p53 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, true, false, true, false, true] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p54 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, true, false, true, true, false] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p55 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, true, false, true, true, true] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p56 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, true, true, false, false, false] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p57 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, true, true, false, false, true] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p58 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, true, true, false, true, false] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p59 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, true, true, false, true, true] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p60 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, true, true, true, false, false] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p61 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, true, true, true, false, true] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p62 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, true, true, true, true, false] certTw1x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw1x2_p63 : bdfs certTw1x2.base.c 12 6 (applyMPrefix 0 [true, true, true, true, true, true] certTw1x2.mfactors) = true := by
  decide +kernel
