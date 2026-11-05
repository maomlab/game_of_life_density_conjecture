import GolDensity.General
import GolDensity.Certs.CertVper5Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 64–127 for `certVper5`. -/

set_option maxHeartbeats 0 in
theorem certVper5_p64 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p65 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p66 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p67 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p68 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p69 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p70 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p71 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p72 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p73 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p74 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p75 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p76 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p77 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p78 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p79 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p80 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p81 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p82 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p83 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p84 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p85 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p86 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p87 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p88 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p89 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p90 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p91 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p92 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p93 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p94 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p95 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, false, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p96 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p97 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p98 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p99 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p100 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p101 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p102 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p103 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p104 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p105 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p106 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p107 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p108 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p109 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p110 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p111 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p112 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p113 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p114 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p115 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p116 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p117 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p118 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p119 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p120 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p121 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p122 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p123 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p124 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p125 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p126 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p127 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, false, false, false, true, true, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel
