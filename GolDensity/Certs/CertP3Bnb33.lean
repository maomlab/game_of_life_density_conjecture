import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 2112–2175 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p2112 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2113 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2114 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2115 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2116 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2117 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2118 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2119 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2120 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2121 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2122 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2123 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2124 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2125 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2126 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2127 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2128 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2129 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2130 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2131 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2132 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2133 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2134 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2135 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2136 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2137 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2138 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2139 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2140 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2141 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2142 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2143 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2144 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2145 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2146 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2147 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2148 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2149 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2150 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2151 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2152 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2153 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2154 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2155 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2156 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2157 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2158 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2159 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2160 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2161 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2162 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2163 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2164 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2165 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2166 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2167 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2168 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2169 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2170 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2171 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2172 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2173 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2174 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2175 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, false, true, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
