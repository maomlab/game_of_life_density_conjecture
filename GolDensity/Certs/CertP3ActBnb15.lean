import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 960–1023 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p960 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p961 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p962 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p963 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p964 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p965 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p966 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p967 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p968 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p969 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p970 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p971 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p972 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p973 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p974 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p975 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p976 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p977 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p978 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p979 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p980 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p981 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p982 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p983 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p984 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p985 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p986 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p987 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p988 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p989 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p990 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p991 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p992 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p993 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p994 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p995 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p996 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p997 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p998 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p999 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1000 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1001 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1002 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1003 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1004 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1005 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1006 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1007 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1008 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1009 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1010 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1011 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1012 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1013 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1014 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1015 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1016 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1017 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1018 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1019 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1020 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1021 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1022 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1023 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
