import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 128–191 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p128 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p129 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p130 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p131 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p132 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p133 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p134 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p135 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p136 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p137 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p138 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p139 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p140 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p141 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p142 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p143 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p144 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p145 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p146 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p147 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p148 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p149 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p150 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p151 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p152 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p153 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p154 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p155 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p156 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p157 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p158 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p159 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p160 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p161 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p162 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p163 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p164 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p165 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p166 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p167 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p168 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p169 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p170 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p171 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p172 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p173 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p174 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p175 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p176 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p177 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p178 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p179 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p180 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p181 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p182 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p183 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p184 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p185 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p186 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p187 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p188 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p189 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p190 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p191 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
