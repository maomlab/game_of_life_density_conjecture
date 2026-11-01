import GolDensity.General
import GolDensity.Certs.CertCylV4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 896–959 for `certCylV4`. -/

set_option maxHeartbeats 0 in
theorem certCylV4_p896 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, false, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p897 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, false, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p898 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, false, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p899 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, false, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p900 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, false, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p901 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, false, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p902 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, false, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p903 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, false, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p904 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, false, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p905 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, false, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p906 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, false, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p907 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, false, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p908 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, false, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p909 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, false, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p910 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, false, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p911 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, false, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p912 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, true, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p913 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, true, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p914 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, true, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p915 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, true, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p916 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, true, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p917 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, true, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p918 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, true, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p919 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, true, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p920 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, true, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p921 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, true, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p922 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, true, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p923 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, true, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p924 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, true, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p925 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, true, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p926 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, true, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p927 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, false, true, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p928 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, false, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p929 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, false, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p930 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, false, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p931 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, false, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p932 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, false, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p933 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, false, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p934 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, false, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p935 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, false, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p936 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, false, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p937 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, false, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p938 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, false, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p939 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, false, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p940 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, false, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p941 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, false, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p942 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, false, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p943 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, false, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p944 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, true, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p945 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, true, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p946 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, true, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p947 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, true, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p948 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, true, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p949 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, true, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p950 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, true, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p951 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, true, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p952 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, true, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p953 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, true, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p954 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, true, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p955 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, true, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p956 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, true, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p957 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, true, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p958 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, true, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p959 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, false, true, true, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel
