import GolDensity.General
import GolDensity.Certs.CertCylV4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 64–127 for `certCylV4`. -/

set_option maxHeartbeats 0 in
theorem certCylV4_p64 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, false, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p65 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, false, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p66 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, false, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p67 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, false, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p68 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, false, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p69 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, false, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p70 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, false, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p71 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, false, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p72 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, false, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p73 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, false, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p74 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, false, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p75 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, false, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p76 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, false, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p77 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, false, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p78 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, false, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p79 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, false, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p80 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, true, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p81 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, true, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p82 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, true, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p83 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, true, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p84 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, true, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p85 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, true, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p86 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, true, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p87 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, true, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p88 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, true, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p89 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, true, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p90 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, true, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p91 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, true, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p92 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, true, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p93 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, true, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p94 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, true, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p95 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, false, true, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p96 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, false, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p97 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, false, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p98 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, false, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p99 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, false, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p100 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, false, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p101 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, false, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p102 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, false, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p103 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, false, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p104 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, false, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p105 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, false, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p106 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, false, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p107 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, false, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p108 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, false, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p109 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, false, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p110 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, false, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p111 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, false, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p112 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, true, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p113 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, true, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p114 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, true, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p115 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, true, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p116 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, true, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p117 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, true, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p118 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, true, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p119 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, true, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p120 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, true, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p121 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, true, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p122 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, true, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p123 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, true, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p124 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, true, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p125 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, true, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p126 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, true, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p127 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [false, false, false, true, true, true, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel
