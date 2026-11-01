import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 2240–2303 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p2240 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2241 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2242 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2243 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2244 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2245 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2246 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2247 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2248 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2249 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2250 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2251 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2252 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2253 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2254 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2255 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2256 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2257 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2258 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2259 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2260 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2261 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2262 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2263 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2264 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2265 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2266 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2267 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2268 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2269 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2270 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2271 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2272 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2273 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2274 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2275 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2276 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2277 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2278 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2279 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2280 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2281 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2282 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2283 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2284 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2285 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2286 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2287 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2288 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2289 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2290 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2291 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2292 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2293 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2294 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2295 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2296 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2297 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2298 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2299 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2300 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2301 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2302 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2303 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, false, true, true, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
