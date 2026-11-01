import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 2304–2367 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p2304 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2305 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2306 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2307 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2308 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2309 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2310 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2311 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2312 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2313 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2314 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2315 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2316 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2317 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2318 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2319 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2320 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2321 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2322 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2323 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2324 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2325 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2326 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2327 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2328 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2329 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2330 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2331 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2332 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2333 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2334 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2335 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2336 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2337 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2338 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2339 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2340 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2341 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2342 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2343 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2344 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2345 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2346 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2347 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2348 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2349 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2350 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2351 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2352 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2353 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2354 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2355 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2356 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2357 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2358 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2359 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2360 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2361 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2362 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2363 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2364 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2365 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2366 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2367 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, false, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
