import GolDensity.General
import GolDensity.Certs.CertGlue3x2Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 64–127 for `certGlue3x2`. -/

set_option maxHeartbeats 0 in
theorem certGlue3x2_p64 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, false, false, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p65 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, false, false, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p66 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, false, false, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p67 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, false, false, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p68 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, false, false, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p69 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, false, false, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p70 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, false, false, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p71 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, false, false, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p72 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, false, true, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p73 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, false, true, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p74 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, false, true, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p75 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, false, true, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p76 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, false, true, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p77 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, false, true, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p78 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, false, true, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p79 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, false, true, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p80 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, true, false, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p81 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, true, false, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p82 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, true, false, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p83 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, true, false, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p84 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, true, false, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p85 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, true, false, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p86 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, true, false, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p87 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, true, false, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p88 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, true, true, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p89 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, true, true, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p90 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, true, true, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p91 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, true, true, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p92 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, true, true, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p93 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, true, true, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p94 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, true, true, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p95 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, false, true, true, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p96 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, false, false, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p97 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, false, false, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p98 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, false, false, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p99 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, false, false, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p100 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, false, false, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p101 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, false, false, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p102 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, false, false, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p103 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, false, false, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p104 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, false, true, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p105 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, false, true, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p106 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, false, true, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p107 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, false, true, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p108 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, false, true, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p109 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, false, true, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p110 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, false, true, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p111 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, false, true, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p112 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, true, false, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p113 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, true, false, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p114 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, true, false, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p115 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, true, false, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p116 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, true, false, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p117 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, true, false, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p118 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, true, false, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p119 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, true, false, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p120 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, true, true, false, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p121 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, true, true, false, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p122 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, true, true, false, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p123 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, true, true, false, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p124 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, true, true, true, false, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p125 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, true, true, true, false, true] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p126 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, true, true, true, true, false] certGlue3x2.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x2_p127 : bdfs certGlue3x2.base.c 14 8 (applyMPrefix 0 [false, true, true, true, true, true, true, true] certGlue3x2.mfactors) = true := by
  decide +kernel
