import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 1984–2047 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p1984 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1985 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1986 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1987 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1988 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1989 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1990 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1991 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1992 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1993 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1994 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1995 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1996 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1997 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1998 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1999 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2000 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2001 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2002 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2003 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2004 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2005 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2006 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2007 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2008 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2009 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2010 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2011 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2012 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2013 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2014 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2015 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2016 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2017 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2018 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2019 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2020 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2021 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2022 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2023 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2024 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2025 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2026 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2027 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2028 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2029 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2030 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2031 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2032 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2033 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2034 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2035 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2036 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2037 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2038 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2039 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2040 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2041 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2042 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2043 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2044 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2045 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2046 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2047 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, true, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
