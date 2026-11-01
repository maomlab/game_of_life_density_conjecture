import GolDensity.General
import GolDensity.Certs.CertCylH1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–3 for `certCylH1`. -/

set_option maxHeartbeats 0 in
theorem certCylH1_p0 : bdfs certCylH1.base.c 4 2 (applyMPrefix 0 [false, false] certCylH1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH1_p1 : bdfs certCylH1.base.c 4 2 (applyMPrefix 0 [false, true] certCylH1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH1_p2 : bdfs certCylH1.base.c 4 2 (applyMPrefix 0 [true, false] certCylH1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylH1_p3 : bdfs certCylH1.base.c 4 2 (applyMPrefix 0 [true, true] certCylH1.mfactors) = true := by
  decide +kernel
