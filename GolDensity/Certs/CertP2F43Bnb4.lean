import GolDensity.General
import GolDensity.Certs.CertP2F43Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 128–159 for `certP2F43`. -/

set_option maxHeartbeats 0 in
theorem certP2F43_p128 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, false, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p129 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, false, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p130 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, false, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p131 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, false, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p132 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, false, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p133 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, false, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p134 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, false, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p135 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, false, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p136 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, false, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p137 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, false, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p138 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, false, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p139 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, false, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p140 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, false, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p141 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, false, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p142 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, false, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p143 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, false, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p144 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, true, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p145 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, true, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p146 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, true, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p147 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, true, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p148 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, true, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p149 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, true, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p150 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, true, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p151 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, true, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p152 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, true, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p153 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, true, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p154 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, true, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p155 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, true, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p156 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, true, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p157 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, true, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p158 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, true, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p159 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, true, false, false, true, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel
