import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 192–255 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p192 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p193 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p194 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p195 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p196 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p197 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p198 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p199 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p200 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p201 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p202 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p203 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p204 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p205 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p206 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p207 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p208 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p209 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p210 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p211 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p212 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p213 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p214 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p215 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p216 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p217 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p218 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p219 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p220 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p221 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p222 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p223 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p224 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p225 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p226 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p227 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p228 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p229 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p230 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p231 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p232 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p233 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p234 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p235 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p236 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p237 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p238 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p239 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p240 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p241 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p242 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p243 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p244 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p245 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p246 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p247 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p248 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p249 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p250 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p251 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p252 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p253 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p254 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p255 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
