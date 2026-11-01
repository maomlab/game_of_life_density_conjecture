import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 896–959 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p896 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p897 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p898 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p899 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p900 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p901 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p902 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p903 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p904 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p905 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p906 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p907 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p908 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p909 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p910 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p911 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p912 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p913 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p914 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p915 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p916 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p917 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p918 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p919 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p920 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p921 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p922 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p923 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p924 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p925 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p926 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p927 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p928 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p929 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p930 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p931 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p932 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p933 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p934 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p935 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p936 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p937 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p938 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p939 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p940 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p941 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p942 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p943 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p944 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p945 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p946 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p947 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p948 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p949 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p950 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p951 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p952 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p953 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p954 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p955 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p956 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p957 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p958 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p959 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, false, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
