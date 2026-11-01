import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 2368–2431 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p2368 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2369 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2370 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2371 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2372 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2373 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2374 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2375 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2376 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2377 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2378 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2379 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2380 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2381 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2382 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2383 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2384 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2385 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2386 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2387 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2388 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2389 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2390 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2391 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2392 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2393 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2394 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2395 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2396 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2397 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2398 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2399 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2400 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2401 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2402 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2403 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2404 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2405 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2406 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2407 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2408 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2409 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2410 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2411 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2412 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2413 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2414 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2415 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2416 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2417 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2418 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2419 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2420 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2421 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2422 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2423 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2424 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2425 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2426 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2427 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2428 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2429 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2430 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2431 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
