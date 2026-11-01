import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 960–1023 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p960 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p961 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p962 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p963 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p964 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p965 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p966 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p967 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p968 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p969 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p970 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p971 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p972 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p973 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p974 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p975 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p976 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p977 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p978 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p979 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p980 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p981 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p982 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p983 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p984 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p985 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p986 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p987 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p988 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p989 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p990 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p991 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p992 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p993 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p994 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p995 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p996 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p997 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p998 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p999 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1000 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1001 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1002 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1003 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1004 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1005 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1006 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1007 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1008 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1009 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1010 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1011 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1012 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1013 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1014 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1015 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1016 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1017 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1018 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1019 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1020 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1021 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1022 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1023 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, true, true, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
