import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 2496–2559 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p2496 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2497 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2498 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2499 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2500 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2501 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2502 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2503 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2504 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2505 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2506 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2507 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2508 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2509 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2510 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2511 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2512 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2513 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2514 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2515 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2516 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2517 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2518 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2519 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2520 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2521 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2522 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2523 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2524 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2525 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2526 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2527 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2528 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2529 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2530 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2531 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2532 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2533 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2534 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2535 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2536 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2537 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2538 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2539 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2540 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2541 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2542 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2543 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2544 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2545 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2546 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2547 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2548 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2549 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2550 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2551 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2552 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2553 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2554 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2555 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2556 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2557 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2558 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2559 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
