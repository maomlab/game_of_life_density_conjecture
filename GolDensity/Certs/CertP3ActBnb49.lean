import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 3136–3199 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p3136 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3137 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3138 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3139 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3140 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3141 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3142 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3143 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3144 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3145 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3146 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3147 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3148 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3149 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3150 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3151 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3152 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3153 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3154 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3155 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3156 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3157 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3158 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3159 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3160 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3161 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3162 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3163 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3164 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3165 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3166 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3167 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3168 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3169 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3170 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3171 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3172 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3173 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3174 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3175 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3176 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3177 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3178 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3179 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3180 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3181 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3182 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3183 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3184 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3185 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3186 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3187 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3188 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3189 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3190 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3191 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3192 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3193 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3194 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3195 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3196 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3197 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3198 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3199 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, false, false, false, true, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
