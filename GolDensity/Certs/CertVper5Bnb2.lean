import GolDensity.General
import GolDensity.Certs.CertVper5Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 128–191 for `certVper5`. -/

set_option maxHeartbeats 0 in
theorem certVper5_p128 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p129 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p130 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p131 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p132 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p133 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p134 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p135 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p136 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p137 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p138 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p139 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p140 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p141 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p142 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p143 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p144 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p145 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p146 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p147 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p148 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p149 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p150 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p151 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p152 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p153 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p154 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p155 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p156 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p157 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p158 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p159 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, false, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p160 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p161 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p162 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p163 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p164 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p165 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p166 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p167 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p168 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p169 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p170 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p171 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p172 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p173 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p174 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p175 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p176 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p177 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p178 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p179 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p180 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p181 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p182 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p183 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p184 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p185 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p186 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p187 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p188 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p189 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p190 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p191 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, true, false, true, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel
