import GolDensity.General
import GolDensity.Certs.CertCylV4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 128–191 for `certCylV4`. -/

set_option maxHeartbeats 0 in
theorem certCylV4_p128 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, false, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p129 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, false, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p130 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, false, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p131 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, false, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p132 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, false, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p133 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, false, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p134 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, false, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p135 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, false, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p136 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, false, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p137 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, false, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p138 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, false, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p139 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, false, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p140 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, false, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p141 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, false, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p142 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, false, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p143 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, false, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p144 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, true, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p145 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, true, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p146 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, true, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p147 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, true, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p148 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, true, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p149 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, true, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p150 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, true, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p151 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, true, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p152 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, true, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p153 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, true, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p154 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, true, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p155 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, true, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p156 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, true, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p157 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, true, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p158 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, true, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p159 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, false, true, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p160 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, false, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p161 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, false, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p162 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, false, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p163 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, false, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p164 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, false, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p165 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, false, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p166 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, false, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p167 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, false, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p168 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, false, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p169 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, false, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p170 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, false, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p171 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, false, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p172 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, false, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p173 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, false, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p174 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, false, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p175 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, false, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p176 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, true, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p177 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, true, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p178 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, true, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p179 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, true, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p180 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, true, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p181 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, true, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p182 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, true, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p183 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, true, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p184 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, true, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p185 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, true, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p186 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, true, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p187 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, true, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p188 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, true, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p189 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, true, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p190 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, true, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p191 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, true, false, true, true, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel
