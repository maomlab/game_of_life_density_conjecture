import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 256–319 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p256 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p257 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p258 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p259 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p260 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p261 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p262 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p263 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p264 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p265 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p266 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p267 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p268 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p269 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p270 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p271 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p272 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p273 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p274 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p275 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p276 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p277 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p278 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p279 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p280 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p281 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p282 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p283 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p284 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p285 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p286 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p287 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p288 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p289 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p290 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p291 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p292 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p293 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p294 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p295 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p296 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p297 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p298 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p299 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p300 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p301 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p302 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p303 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p304 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p305 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p306 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p307 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p308 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p309 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p310 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p311 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p312 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p313 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p314 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p315 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p316 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p317 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p318 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p319 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, true, false, false, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
