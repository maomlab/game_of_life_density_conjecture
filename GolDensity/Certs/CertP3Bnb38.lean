import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 2432–2495 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p2432 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2433 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2434 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2435 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2436 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2437 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2438 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2439 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2440 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2441 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2442 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2443 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2444 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2445 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2446 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2447 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2448 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2449 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2450 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2451 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2452 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2453 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2454 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2455 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2456 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2457 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2458 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2459 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2460 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2461 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2462 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2463 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2464 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2465 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2466 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2467 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2468 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2469 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2470 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2471 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2472 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2473 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2474 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2475 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2476 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2477 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2478 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2479 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2480 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2481 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2482 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2483 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2484 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2485 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2486 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2487 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2488 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2489 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2490 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2491 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2492 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2493 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2494 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2495 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, false, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
