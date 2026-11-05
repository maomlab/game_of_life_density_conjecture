import GolDensity.General
import GolDensity.Certs.CertVper5Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 960–1023 for `certVper5`. -/

set_option maxHeartbeats 0 in
theorem certVper5_p960 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p961 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p962 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p963 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p964 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p965 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p966 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p967 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p968 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p969 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p970 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p971 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p972 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p973 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p974 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p975 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p976 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p977 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p978 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p979 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p980 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p981 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p982 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p983 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p984 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p985 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p986 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p987 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p988 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p989 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p990 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p991 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, false, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p992 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p993 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p994 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p995 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p996 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p997 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p998 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p999 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1000 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1001 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1002 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1003 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1004 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1005 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1006 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1007 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1008 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1009 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1010 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1011 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1012 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1013 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1014 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1015 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1016 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1017 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1018 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1019 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1020 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1021 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1022 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1023 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, true, true, true, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel
