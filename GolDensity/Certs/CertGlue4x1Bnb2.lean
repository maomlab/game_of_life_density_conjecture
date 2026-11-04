import GolDensity.General
import GolDensity.Certs.CertGlue4x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 128–191 for `certGlue4x1`. -/

set_option maxHeartbeats 0 in
theorem certGlue4x1_p128 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, false, false, false, false, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p129 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, false, false, false, false, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p130 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, false, false, false, true, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p131 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, false, false, false, true, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p132 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, false, false, true, false, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p133 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, false, false, true, false, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p134 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, false, false, true, true, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p135 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, false, false, true, true, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p136 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, false, true, false, false, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p137 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, false, true, false, false, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p138 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, false, true, false, true, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p139 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, false, true, false, true, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p140 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, false, true, true, false, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p141 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, false, true, true, false, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p142 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, false, true, true, true, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p143 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, false, true, true, true, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p144 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, true, false, false, false, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p145 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, true, false, false, false, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p146 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, true, false, false, true, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p147 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, true, false, false, true, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p148 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, true, false, true, false, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p149 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, true, false, true, false, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p150 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, true, false, true, true, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p151 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, true, false, true, true, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p152 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, true, true, false, false, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p153 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, true, true, false, false, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p154 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, true, true, false, true, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p155 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, true, true, false, true, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p156 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, true, true, true, false, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p157 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, true, true, true, false, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p158 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, true, true, true, true, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p159 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, false, true, true, true, true, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p160 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, false, false, false, false, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p161 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, false, false, false, false, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p162 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, false, false, false, true, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p163 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, false, false, false, true, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p164 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, false, false, true, false, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p165 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, false, false, true, false, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p166 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, false, false, true, true, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p167 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, false, false, true, true, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p168 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, false, true, false, false, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p169 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, false, true, false, false, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p170 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, false, true, false, true, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p171 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, false, true, false, true, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p172 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, false, true, true, false, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p173 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, false, true, true, false, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p174 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, false, true, true, true, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p175 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, false, true, true, true, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p176 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, true, false, false, false, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p177 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, true, false, false, false, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p178 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, true, false, false, true, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p179 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, true, false, false, true, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p180 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, true, false, true, false, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p181 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, true, false, true, false, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p182 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, true, false, true, true, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p183 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, true, false, true, true, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p184 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, true, true, false, false, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p185 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, true, true, false, false, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p186 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, true, true, false, true, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p187 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, true, true, false, true, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p188 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, true, true, true, false, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p189 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, true, true, true, false, true] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p190 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, true, true, true, true, false] certGlue4x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue4x1_p191 : bdfs certGlue4x1.base.c 14 8 (applyMPrefix 0 [true, false, true, true, true, true, true, true] certGlue4x1.mfactors) = true := by
  decide +kernel
