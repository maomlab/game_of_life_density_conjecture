import GolDensity.General
import GolDensity.Certs.CertTw2xm3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 48–63 for `certTw2xm3`. -/

set_option maxHeartbeats 0 in
theorem certTw2xm3_p48 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, true, false, false, false, false] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p49 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, true, false, false, false, true] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p50 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, true, false, false, true, false] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p51 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, true, false, false, true, true] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p52 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, true, false, true, false, false] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p53 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, true, false, true, false, true] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p54 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, true, false, true, true, false] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p55 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, true, false, true, true, true] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p56 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, true, true, false, false, false] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p57 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, true, true, false, false, true] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p58 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, true, true, false, true, false] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p59 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, true, true, false, true, true] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p60 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, true, true, true, false, false] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p61 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, true, true, true, false, true] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p62 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, true, true, true, true, false] certTw2xm3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certTw2xm3_p63 : bdfs certTw2xm3.base.c 16 6 (applyMPrefix 0 [true, true, true, true, true, true] certTw2xm3.mfactors) = true := by
  decide +kernel
