import GolDensity.General
import GolDensity.Certs.CertP2F43Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 288–319 for `certP2F43`. -/

set_option maxHeartbeats 0 in
theorem certP2F43_p288 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, false, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p289 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, false, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p290 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, false, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p291 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, false, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p292 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, false, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p293 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, false, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p294 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, false, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p295 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, false, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p296 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, false, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p297 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, false, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p298 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, false, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p299 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, false, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p300 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, false, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p301 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, false, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p302 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, false, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p303 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, false, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p304 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, true, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p305 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, true, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p306 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, true, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p307 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, true, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p308 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, true, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p309 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, true, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p310 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, true, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p311 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, true, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p312 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, true, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p313 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, true, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p314 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, true, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p315 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, true, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p316 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, true, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p317 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, true, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p318 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, true, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p319 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, true, true, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel
