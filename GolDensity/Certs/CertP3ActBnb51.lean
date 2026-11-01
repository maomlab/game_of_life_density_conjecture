import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 3264–3327 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p3264 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3265 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3266 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3267 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3268 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3269 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3270 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3271 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3272 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3273 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3274 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3275 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3276 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3277 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3278 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3279 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3280 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3281 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3282 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3283 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3284 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3285 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3286 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3287 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3288 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3289 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3290 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3291 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3292 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3293 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3294 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3295 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3296 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3297 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3298 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3299 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3300 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3301 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3302 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3303 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3304 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3305 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3306 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3307 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3308 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3309 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3310 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3311 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3312 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3313 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3314 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3315 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3316 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3317 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3318 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3319 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3320 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3321 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3322 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3323 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3324 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3325 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3326 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3327 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, true, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
