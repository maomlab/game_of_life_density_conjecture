import GolDensity.General
import GolDensity.Certs.CertP2F43Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 192–223 for `certP2F43`. -/

set_option maxHeartbeats 0 in
theorem certP2F43_p192 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, false, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p193 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, false, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p194 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, false, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p195 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, false, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p196 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, false, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p197 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, false, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p198 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, false, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p199 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, false, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p200 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, false, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p201 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, false, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p202 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, false, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p203 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, false, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p204 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, false, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p205 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, false, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p206 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, false, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p207 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, false, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p208 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, true, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p209 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, true, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p210 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, true, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p211 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, true, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p212 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, true, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p213 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, true, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p214 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, true, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p215 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, true, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p216 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, true, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p217 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, true, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p218 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, true, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p219 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, true, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p220 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, true, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p221 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, true, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p222 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, true, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p223 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, true, false, true, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel
