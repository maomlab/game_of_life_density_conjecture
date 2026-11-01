import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 3200–3263 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p3200 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3201 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3202 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3203 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3204 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3205 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3206 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3207 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3208 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3209 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3210 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3211 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3212 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3213 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3214 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3215 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3216 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3217 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3218 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3219 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3220 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3221 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3222 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3223 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3224 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3225 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3226 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3227 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3228 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3229 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3230 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3231 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3232 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3233 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3234 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3235 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3236 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3237 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3238 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3239 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3240 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3241 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3242 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3243 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3244 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3245 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3246 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3247 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3248 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3249 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3250 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3251 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3252 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3253 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3254 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3255 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3256 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3257 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3258 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3259 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3260 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3261 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3262 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3263 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, false, false, true, false, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
