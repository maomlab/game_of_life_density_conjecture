import GolDensity.General
import GolDensity.Certs.CertP2F43Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 224–255 for `certP2F43`. -/

set_option maxHeartbeats 0 in
theorem certP2F43_p224 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, false, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p225 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, false, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p226 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, false, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p227 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, false, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p228 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, false, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p229 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, false, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p230 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, false, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p231 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, false, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p232 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, false, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p233 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, false, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p234 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, false, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p235 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, false, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p236 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, false, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p237 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, false, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p238 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, false, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p239 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, false, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p240 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, true, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p241 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, true, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p242 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, true, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p243 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, true, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p244 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, true, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p245 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, true, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p246 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, true, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p247 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, true, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p248 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, true, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p249 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, true, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p250 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, true, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p251 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, true, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p252 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, true, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p253 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, true, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p254 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, true, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p255 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, true, true, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel
