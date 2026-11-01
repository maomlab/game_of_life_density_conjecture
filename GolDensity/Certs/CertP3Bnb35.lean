import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 2240–2303 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p2240 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2241 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2242 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2243 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2244 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2245 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2246 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2247 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2248 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2249 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2250 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2251 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2252 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2253 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2254 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2255 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2256 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2257 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2258 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2259 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2260 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2261 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2262 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2263 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2264 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2265 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2266 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2267 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2268 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2269 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2270 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2271 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2272 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2273 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2274 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2275 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2276 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2277 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2278 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2279 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2280 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2281 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2282 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2283 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2284 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2285 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2286 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2287 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2288 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2289 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2290 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2291 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2292 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2293 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2294 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2295 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2296 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2297 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2298 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2299 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2300 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2301 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2302 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2303 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
