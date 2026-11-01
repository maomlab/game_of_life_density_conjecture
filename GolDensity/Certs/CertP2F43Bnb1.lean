import GolDensity.General
import GolDensity.Certs.CertP2F43Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 32–63 for `certP2F43`. -/

set_option maxHeartbeats 0 in
theorem certP2F43_p32 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, false, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p33 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, false, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p34 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, false, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p35 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, false, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p36 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, false, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p37 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, false, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p38 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, false, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p39 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, false, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p40 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, false, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p41 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, false, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p42 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, false, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p43 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, false, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p44 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, false, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p45 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, false, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p46 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, false, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p47 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, false, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p48 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, true, false, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p49 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, true, false, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p50 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, true, false, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p51 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, true, false, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p52 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, true, false, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p53 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, true, false, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p54 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, true, false, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p55 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, true, false, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p56 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, true, true, false, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p57 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, true, true, false, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p58 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, true, true, false, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p59 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, true, true, false, true, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p60 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, true, true, true, false, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p61 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, true, true, true, false, true] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p62 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, true, true, true, true, false] certP2F43.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F43_p63 : bdfs certP2F43.base.c 15 9 (applyMPrefix 0 [false, false, false, true, true, true, true, true, true] certP2F43.mfactors) = true := by
  decide +kernel
