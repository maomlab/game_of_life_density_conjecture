import GolDensity.General
import GolDensity.Certs.CertGlue3x1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 64–127 for `certGlue3x1`. -/

set_option maxHeartbeats 0 in
theorem certGlue3x1_p64 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, false, false, false, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p65 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, false, false, false, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p66 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, false, false, false, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p67 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, false, false, false, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p68 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, false, false, true, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p69 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, false, false, true, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p70 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, false, false, true, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p71 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, false, false, true, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p72 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, false, true, false, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p73 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, false, true, false, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p74 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, false, true, false, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p75 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, false, true, false, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p76 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, false, true, true, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p77 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, false, true, true, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p78 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, false, true, true, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p79 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, false, true, true, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p80 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, true, false, false, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p81 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, true, false, false, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p82 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, true, false, false, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p83 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, true, false, false, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p84 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, true, false, true, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p85 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, true, false, true, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p86 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, true, false, true, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p87 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, true, false, true, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p88 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, true, true, false, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p89 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, true, true, false, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p90 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, true, true, false, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p91 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, true, true, false, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p92 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, true, true, true, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p93 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, true, true, true, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p94 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, true, true, true, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p95 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, false, true, true, true, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p96 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, false, false, false, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p97 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, false, false, false, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p98 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, false, false, false, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p99 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, false, false, false, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p100 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, false, false, true, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p101 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, false, false, true, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p102 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, false, false, true, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p103 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, false, false, true, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p104 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, false, true, false, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p105 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, false, true, false, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p106 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, false, true, false, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p107 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, false, true, false, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p108 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, false, true, true, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p109 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, false, true, true, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p110 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, false, true, true, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p111 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, false, true, true, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p112 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, true, false, false, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p113 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, true, false, false, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p114 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, true, false, false, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p115 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, true, false, false, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p116 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, true, false, true, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p117 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, true, false, true, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p118 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, true, false, true, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p119 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, true, false, true, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p120 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, true, true, false, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p121 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, true, true, false, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p122 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, true, true, false, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p123 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, true, true, false, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p124 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, true, true, true, false, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p125 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, true, true, true, false, true] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p126 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, true, true, true, true, false] certGlue3x1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certGlue3x1_p127 : bdfs certGlue3x1.base.c 10 8 (applyMPrefix 0 [false, true, true, true, true, true, true, true] certGlue3x1.mfactors) = true := by
  decide +kernel
