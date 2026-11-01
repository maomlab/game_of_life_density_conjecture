import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 3008–3071 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p3008 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3009 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3010 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3011 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3012 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3013 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3014 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3015 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3016 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3017 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3018 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3019 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3020 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3021 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3022 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3023 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3024 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3025 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3026 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3027 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3028 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3029 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3030 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3031 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3032 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3033 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3034 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3035 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3036 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3037 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3038 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3039 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3040 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3041 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3042 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3043 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3044 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3045 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3046 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3047 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3048 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3049 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3050 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3051 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3052 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3053 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3054 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3055 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3056 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3057 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3058 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3059 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3060 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3061 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3062 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3063 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3064 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3065 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3066 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3067 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3068 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3069 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3070 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3071 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, true, true, true, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
