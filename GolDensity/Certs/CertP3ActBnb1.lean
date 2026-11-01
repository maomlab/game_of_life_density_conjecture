import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 64–127 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p64 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p65 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p66 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p67 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p68 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p69 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p70 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p71 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p72 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p73 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p74 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p75 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p76 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p77 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p78 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p79 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p80 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p81 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p82 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p83 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p84 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p85 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p86 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p87 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p88 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p89 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p90 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p91 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p92 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p93 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p94 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p95 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p96 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p97 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p98 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p99 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p100 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p101 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p102 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p103 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p104 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p105 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p106 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p107 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p108 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p109 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p110 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p111 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p112 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p113 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p114 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p115 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p116 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p117 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p118 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p119 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p120 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p121 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p122 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p123 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p124 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p125 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p126 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p127 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, false, false, false, true, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
