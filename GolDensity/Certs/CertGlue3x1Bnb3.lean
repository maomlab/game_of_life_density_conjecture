import GolDensity.General
import GolDensity.Certs.CertGlue3x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 192–255 for `certGlue3x1`. -/

set_option maxHeartbeats 0 in
theorem certGlue3x1_p192 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, false, false, false, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p193 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, false, false, false, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p194 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, false, false, false, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p195 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, false, false, false, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p196 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, false, false, true, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p197 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, false, false, true, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p198 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, false, false, true, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p199 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, false, false, true, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p200 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, false, true, false, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p201 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, false, true, false, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p202 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, false, true, false, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p203 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, false, true, false, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p204 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, false, true, true, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p205 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, false, true, true, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p206 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, false, true, true, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p207 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, false, true, true, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p208 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, true, false, false, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p209 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, true, false, false, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p210 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, true, false, false, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p211 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, true, false, false, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p212 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, true, false, true, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p213 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, true, false, true, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p214 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, true, false, true, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p215 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, true, false, true, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p216 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, true, true, false, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p217 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, true, true, false, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p218 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, true, true, false, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p219 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, true, true, false, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p220 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, true, true, true, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p221 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, true, true, true, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p222 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, true, true, true, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p223 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, false, true, true, true, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p224 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, false, false, false, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p225 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, false, false, false, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p226 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, false, false, false, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p227 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, false, false, false, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p228 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, false, false, true, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p229 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, false, false, true, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p230 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, false, false, true, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p231 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, false, false, true, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p232 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, false, true, false, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p233 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, false, true, false, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p234 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, false, true, false, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p235 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, false, true, false, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p236 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, false, true, true, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p237 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, false, true, true, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p238 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, false, true, true, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p239 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, false, true, true, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p240 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, true, false, false, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p241 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, true, false, false, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p242 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, true, false, false, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p243 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, true, false, false, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p244 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, true, false, true, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p245 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, true, false, true, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p246 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, true, false, true, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p247 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, true, false, true, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p248 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, true, true, false, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p249 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, true, true, false, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p250 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, true, true, false, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p251 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, true, true, false, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p252 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, true, true, true, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p253 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, true, true, true, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p254 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, true, true, true, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p255 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [true, true, true, true, true, true, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel
