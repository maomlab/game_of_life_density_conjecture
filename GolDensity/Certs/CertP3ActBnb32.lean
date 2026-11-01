import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 2048–2111 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p2048 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2049 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2050 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2051 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2052 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2053 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2054 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2055 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2056 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2057 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2058 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2059 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2060 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2061 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2062 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2063 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2064 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2065 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2066 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2067 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2068 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2069 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2070 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2071 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2072 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2073 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2074 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2075 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2076 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2077 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2078 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2079 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2080 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2081 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2082 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2083 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2084 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2085 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2086 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2087 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2088 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2089 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2090 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2091 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2092 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2093 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2094 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2095 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2096 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2097 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2098 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2099 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2100 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2101 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2102 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2103 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2104 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2105 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2106 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2107 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2108 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2109 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2110 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2111 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, false, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
