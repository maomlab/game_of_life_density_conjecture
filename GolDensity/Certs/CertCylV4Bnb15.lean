import GolDensity.General
import GolDensity.Certs.CertCylV4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 960–1023 for `certCylV4`. -/

set_option maxHeartbeats 0 in
theorem certCylV4_p960 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, false, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p961 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, false, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p962 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, false, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p963 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, false, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p964 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, false, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p965 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, false, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p966 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, false, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p967 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, false, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p968 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, false, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p969 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, false, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p970 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, false, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p971 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, false, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p972 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, false, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p973 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, false, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p974 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, false, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p975 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, false, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p976 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, true, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p977 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, true, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p978 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, true, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p979 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, true, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p980 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, true, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p981 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, true, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p982 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, true, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p983 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, true, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p984 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, true, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p985 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, true, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p986 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, true, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p987 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, true, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p988 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, true, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p989 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, true, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p990 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, true, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p991 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, false, true, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p992 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, false, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p993 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, false, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p994 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, false, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p995 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, false, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p996 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, false, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p997 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, false, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p998 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, false, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p999 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, false, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p1000 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, false, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p1001 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, false, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p1002 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, false, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p1003 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, false, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p1004 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, false, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p1005 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, false, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p1006 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, false, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p1007 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, false, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p1008 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, true, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p1009 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, true, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p1010 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, true, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p1011 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, true, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p1012 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, true, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p1013 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, true, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p1014 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, true, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p1015 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, true, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p1016 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, true, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p1017 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, true, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p1018 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, true, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p1019 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, true, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p1020 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, true, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p1021 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, true, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p1022 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, true, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p1023 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, true, true, true, true, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel
