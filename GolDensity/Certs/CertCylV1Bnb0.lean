import GolDensity.General
import GolDensity.Certs.CertCylV1Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 0–3 for `certCylV1`. -/

set_option maxHeartbeats 0 in
theorem certCylV1_p0 : bdfs certCylV1.base.c 4 2 (applyMPrefix 0 [false, false] certCylV1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV1_p1 : bdfs certCylV1.base.c 4 2 (applyMPrefix 0 [false, true] certCylV1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV1_p2 : bdfs certCylV1.base.c 4 2 (applyMPrefix 0 [true, false] certCylV1.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV1_p3 : bdfs certCylV1.base.c 4 2 (applyMPrefix 0 [true, true] certCylV1.mfactors) = true := by
  decide +kernel
