import GolDensity.General
import GolDensity.Certs.CertGlue3x2Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 192–255 for `certGlue3x2`. -/

set_option maxHeartbeats 0 in
theorem certGlue3x2_p192 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, false, false, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p193 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, false, false, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p194 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, false, false, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p195 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, false, false, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p196 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, false, false, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p197 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, false, false, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p198 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, false, false, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p199 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, false, false, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p200 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, false, true, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p201 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, false, true, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p202 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, false, true, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p203 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, false, true, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p204 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, false, true, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p205 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, false, true, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p206 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, false, true, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p207 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, false, true, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p208 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, true, false, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p209 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, true, false, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p210 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, true, false, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p211 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, true, false, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p212 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, true, false, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p213 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, true, false, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p214 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, true, false, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p215 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, true, false, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p216 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, true, true, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p217 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, true, true, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p218 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, true, true, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p219 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, true, true, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p220 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, true, true, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p221 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, true, true, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p222 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, true, true, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p223 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, false, true, true, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p224 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, false, false, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p225 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, false, false, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p226 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, false, false, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p227 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, false, false, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p228 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, false, false, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p229 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, false, false, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p230 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, false, false, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p231 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, false, false, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p232 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, false, true, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p233 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, false, true, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p234 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, false, true, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p235 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, false, true, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p236 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, false, true, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p237 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, false, true, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p238 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, false, true, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p239 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, false, true, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p240 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, true, false, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p241 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, true, false, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p242 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, true, false, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p243 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, true, false, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p244 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, true, false, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p245 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, true, false, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p246 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, true, false, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p247 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, true, false, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p248 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, true, true, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p249 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, true, true, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p250 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, true, true, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p251 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, true, true, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p252 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, true, true, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p253 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, true, true, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p254 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, true, true, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p255 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, true, true, true, true, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel
