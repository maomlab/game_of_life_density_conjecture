import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 64–127 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p64 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p65 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p66 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p67 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p68 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p69 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p70 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p71 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p72 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p73 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p74 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p75 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p76 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p77 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p78 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p79 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p80 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p81 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p82 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p83 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p84 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p85 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p86 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p87 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p88 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p89 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p90 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p91 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p92 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p93 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p94 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p95 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p96 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p97 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p98 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p99 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p100 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p101 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p102 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p103 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p104 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p105 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p106 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p107 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p108 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p109 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p110 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p111 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p112 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p113 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p114 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p115 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p116 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p117 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p118 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p119 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p120 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p121 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p122 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p123 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p124 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p125 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p126 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p127 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
