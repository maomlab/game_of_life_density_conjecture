import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 2496–2559 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p2496 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2497 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2498 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2499 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2500 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2501 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2502 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2503 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2504 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2505 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2506 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2507 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2508 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2509 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2510 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2511 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2512 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2513 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2514 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2515 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2516 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2517 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2518 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2519 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2520 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2521 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2522 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2523 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2524 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2525 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2526 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2527 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2528 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2529 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2530 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2531 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2532 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2533 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2534 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2535 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2536 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2537 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2538 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2539 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2540 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2541 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2542 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2543 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2544 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2545 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2546 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2547 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2548 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2549 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2550 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2551 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2552 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2553 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2554 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2555 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2556 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2557 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2558 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2559 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, false, true, true, true, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
