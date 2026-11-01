import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 896–959 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p896 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p897 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p898 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p899 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p900 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p901 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p902 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p903 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p904 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p905 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p906 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p907 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p908 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p909 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p910 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p911 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p912 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p913 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p914 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p915 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p916 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p917 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p918 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p919 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p920 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p921 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p922 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p923 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p924 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p925 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p926 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p927 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p928 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p929 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p930 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p931 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p932 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p933 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p934 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p935 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p936 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p937 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p938 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p939 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p940 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p941 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p942 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p943 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p944 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p945 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p946 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p947 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p948 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p949 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p950 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p951 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p952 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p953 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p954 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p955 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p956 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p957 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p958 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p959 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
