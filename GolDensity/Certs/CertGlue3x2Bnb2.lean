import GolDensity.General
import GolDensity.Certs.CertGlue3x2Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 128–191 for `certGlue3x2`. -/

set_option maxHeartbeats 0 in
theorem certGlue3x2_p128 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, false, false, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p129 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, false, false, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p130 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, false, false, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p131 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, false, false, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p132 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, false, false, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p133 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, false, false, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p134 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, false, false, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p135 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, false, false, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p136 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, false, true, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p137 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, false, true, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p138 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, false, true, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p139 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, false, true, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p140 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, false, true, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p141 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, false, true, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p142 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, false, true, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p143 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, false, true, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p144 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, true, false, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p145 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, true, false, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p146 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, true, false, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p147 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, true, false, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p148 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, true, false, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p149 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, true, false, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p150 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, true, false, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p151 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, true, false, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p152 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, true, true, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p153 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, true, true, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p154 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, true, true, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p155 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, true, true, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p156 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, true, true, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p157 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, true, true, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p158 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, true, true, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p159 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, false, true, true, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p160 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, false, false, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p161 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, false, false, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p162 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, false, false, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p163 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, false, false, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p164 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, false, false, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p165 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, false, false, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p166 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, false, false, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p167 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, false, false, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p168 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, false, true, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p169 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, false, true, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p170 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, false, true, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p171 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, false, true, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p172 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, false, true, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p173 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, false, true, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p174 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, false, true, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p175 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, false, true, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p176 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, true, false, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p177 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, true, false, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p178 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, true, false, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p179 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, true, false, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p180 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, true, false, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p181 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, true, false, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p182 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, true, false, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p183 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, true, false, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p184 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, true, true, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p185 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, true, true, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p186 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, true, true, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p187 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, true, true, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p188 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, true, true, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p189 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, true, true, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p190 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, true, true, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p191 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [true, false, true, true, true, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel
