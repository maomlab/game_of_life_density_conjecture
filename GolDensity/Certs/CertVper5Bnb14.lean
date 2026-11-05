import GolDensity.General
import GolDensity.Certs.CertVper5Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 896–959 for `certVper5`. -/

set_option maxHeartbeats 0 in
theorem certVper5_p896 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p897 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p898 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p899 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p900 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p901 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p902 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p903 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p904 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p905 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p906 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p907 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p908 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p909 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p910 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p911 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p912 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p913 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p914 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p915 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p916 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p917 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p918 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p919 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p920 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p921 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p922 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p923 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p924 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p925 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p926 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p927 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, false, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p928 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p929 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p930 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p931 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p932 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p933 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p934 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p935 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p936 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p937 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p938 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p939 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p940 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p941 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p942 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p943 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p944 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p945 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p946 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p947 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p948 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p949 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p950 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p951 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p952 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p953 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p954 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p955 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p956 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p957 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p958 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p959 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, false, true, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel
