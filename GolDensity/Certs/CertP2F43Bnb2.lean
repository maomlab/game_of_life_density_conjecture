import GolDensity.General
import GolDensity.Certs.CertP2F43Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 64–95 for `certP2F43`. -/

set_option maxHeartbeats 0 in
theorem certP2F43_p64 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, false, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p65 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, false, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p66 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, false, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p67 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, false, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p68 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, false, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p69 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, false, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p70 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, false, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p71 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, false, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p72 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, false, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p73 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, false, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p74 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, false, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p75 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, false, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p76 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, false, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p77 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, false, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p78 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, false, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p79 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, false, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p80 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, true, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p81 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, true, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p82 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, true, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p83 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, true, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p84 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, true, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p85 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, true, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p86 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, true, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p87 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, true, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p88 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, true, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p89 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, true, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p90 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, true, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p91 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, true, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p92 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, true, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p93 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, true, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p94 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, true, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p95 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, true, false, true, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel
