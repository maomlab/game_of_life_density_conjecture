import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 128–191 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p128 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p129 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p130 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p131 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p132 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p133 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p134 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p135 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p136 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p137 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p138 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p139 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p140 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p141 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p142 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p143 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p144 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p145 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p146 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p147 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p148 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p149 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p150 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p151 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p152 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p153 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p154 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p155 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p156 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p157 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p158 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p159 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p160 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p161 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p162 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p163 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p164 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p165 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p166 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p167 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p168 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p169 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p170 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p171 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p172 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p173 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p174 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p175 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p176 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p177 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p178 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p179 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p180 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p181 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p182 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p183 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p184 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p185 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p186 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p187 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p188 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p189 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p190 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p191 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, true, false, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
