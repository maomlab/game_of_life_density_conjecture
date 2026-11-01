import GolDensity.General
import GolDensity.Certs.CertP2FData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 32–63 for `certP2F`. -/

set_option maxHeartbeats 0 in
theorem certP2F_p32 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, false, false, false, false, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p33 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, false, false, false, false, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p34 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, false, false, false, true, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p35 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, false, false, false, true, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p36 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, false, false, true, false, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p37 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, false, false, true, false, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p38 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, false, false, true, true, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p39 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, false, false, true, true, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p40 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, false, true, false, false, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p41 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, false, true, false, false, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p42 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, false, true, false, true, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p43 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, false, true, false, true, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p44 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, false, true, true, false, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p45 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, false, true, true, false, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p46 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, false, true, true, true, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p47 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, false, true, true, true, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p48 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, true, false, false, false, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p49 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, true, false, false, false, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p50 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, true, false, false, true, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p51 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, true, false, false, true, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p52 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, true, false, true, false, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p53 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, true, false, true, false, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p54 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, true, false, true, true, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p55 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, true, false, true, true, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p56 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, true, true, false, false, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p57 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, true, true, false, false, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p58 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, true, true, false, true, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p59 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, true, true, false, true, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p60 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, true, true, true, false, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p61 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, true, true, true, false, true] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p62 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, true, true, true, true, false] certP2F.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP2F_p63 : bdfs certP2F.base.c 12 6 (applyMPrefix 0 [true, true, true, true, true, true] certP2F.mfactors) = true := by
  decide +kernel
