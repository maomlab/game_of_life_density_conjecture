import GolDensity.General
import GolDensity.Certs.CertP2F43Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 160–191 for `certP2F43`. -/

set_option maxHeartbeats 0 in
theorem certP2F43_p160 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, false, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p161 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, false, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p162 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, false, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p163 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, false, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p164 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, false, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p165 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, false, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p166 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, false, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p167 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, false, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p168 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, false, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p169 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, false, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p170 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, false, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p171 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, false, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p172 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, false, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p173 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, false, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p174 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, false, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p175 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, false, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p176 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, true, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p177 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, true, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p178 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, true, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p179 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, true, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p180 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, true, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p181 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, true, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p182 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, true, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p183 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, true, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p184 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, true, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p185 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, true, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p186 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, true, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p187 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, true, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p188 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, true, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p189 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, true, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p190 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, true, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p191 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, true, true, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel
