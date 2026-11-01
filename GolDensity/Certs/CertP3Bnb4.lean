import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 256–319 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p256 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p257 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p258 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p259 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p260 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p261 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p262 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p263 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p264 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p265 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p266 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p267 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p268 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p269 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p270 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p271 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p272 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p273 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p274 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p275 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p276 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p277 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p278 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p279 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p280 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p281 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p282 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p283 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p284 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p285 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p286 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p287 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p288 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p289 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p290 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p291 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p292 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p293 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p294 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p295 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p296 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p297 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p298 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p299 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p300 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p301 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p302 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p303 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p304 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p305 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p306 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p307 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p308 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p309 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p310 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p311 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p312 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p313 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p314 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p315 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p316 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p317 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p318 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p319 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
