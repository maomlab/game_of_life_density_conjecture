import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 2176–2239 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p2176 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2177 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2178 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2179 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2180 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2181 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2182 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2183 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2184 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2185 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2186 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2187 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2188 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2189 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2190 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2191 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2192 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2193 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2194 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2195 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2196 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2197 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2198 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2199 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2200 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2201 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2202 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2203 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2204 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2205 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2206 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2207 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2208 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2209 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2210 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2211 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2212 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2213 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2214 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2215 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2216 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2217 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2218 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2219 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2220 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2221 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2222 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2223 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2224 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2225 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2226 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2227 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2228 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2229 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2230 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2231 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2232 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2233 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2234 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2235 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2236 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2237 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2238 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2239 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, false, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
