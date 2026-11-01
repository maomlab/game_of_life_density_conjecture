import GolDensity.General
import GolDensity.Certs.CertP2F43Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 96–127 for `certP2F43`. -/

set_option maxHeartbeats 0 in
theorem certP2F43_p96 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, false, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p97 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, false, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p98 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, false, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p99 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, false, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p100 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, false, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p101 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, false, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p102 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, false, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p103 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, false, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p104 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, false, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p105 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, false, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p106 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, false, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p107 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, false, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p108 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, false, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p109 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, false, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p110 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, false, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p111 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, false, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p112 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, true, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p113 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, true, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p114 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, true, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p115 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, true, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p116 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, true, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p117 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, true, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p118 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, true, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p119 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, true, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p120 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, true, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p121 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, true, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p122 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, true, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p123 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, true, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p124 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, true, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p125 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, true, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p126 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, true, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p127 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, true, true, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel
