import GolDensity.General
import GolDensity.Certs.CertP2F43Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 256–287 for `certP2F43`. -/

set_option maxHeartbeats 0 in
theorem certP2F43_p256 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, false, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p257 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, false, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p258 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, false, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p259 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, false, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p260 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, false, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p261 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, false, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p262 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, false, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p263 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, false, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p264 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, false, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p265 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, false, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p266 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, false, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p267 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, false, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p268 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, false, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p269 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, false, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p270 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, false, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p271 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, false, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p272 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, true, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p273 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, true, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p274 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, true, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p275 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, true, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p276 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, true, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p277 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, true, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p278 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, true, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p279 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, true, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p280 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, true, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p281 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, true, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p282 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, true, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p283 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, true, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p284 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, true, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p285 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, true, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p286 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, true, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p287 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [true, false, false, false, true, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel
