import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 2368–2431 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p2368 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2369 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2370 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2371 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2372 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2373 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2374 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2375 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2376 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2377 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2378 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2379 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2380 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2381 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2382 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2383 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2384 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2385 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2386 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2387 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2388 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2389 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2390 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2391 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2392 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2393 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2394 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2395 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2396 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2397 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2398 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2399 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2400 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2401 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2402 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2403 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2404 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2405 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2406 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2407 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2408 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2409 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2410 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2411 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2412 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2413 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2414 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2415 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2416 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2417 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2418 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2419 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2420 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2421 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2422 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2423 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2424 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2425 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2426 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2427 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2428 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2429 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2430 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2431 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, false, true, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
