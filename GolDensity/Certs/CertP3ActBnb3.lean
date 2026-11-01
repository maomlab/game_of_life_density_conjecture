import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 192–255 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p192 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p193 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p194 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p195 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p196 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p197 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p198 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p199 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p200 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p201 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p202 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p203 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p204 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p205 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p206 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p207 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p208 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p209 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p210 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p211 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p212 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p213 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p214 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p215 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p216 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p217 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p218 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p219 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p220 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p221 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p222 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p223 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p224 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p225 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p226 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p227 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p228 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p229 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p230 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p231 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p232 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p233 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p234 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p235 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p236 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p237 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p238 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p239 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p240 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p241 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p242 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p243 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p244 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p245 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p246 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p247 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p248 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p249 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p250 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p251 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p252 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p253 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p254 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p255 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, true, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
