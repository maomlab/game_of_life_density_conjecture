import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 2560–2623 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p2560 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2561 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2562 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2563 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2564 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2565 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2566 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2567 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2568 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2569 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2570 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2571 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2572 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2573 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2574 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2575 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2576 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2577 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2578 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2579 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2580 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2581 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2582 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2583 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2584 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2585 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2586 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2587 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2588 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2589 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2590 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2591 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2592 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2593 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2594 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2595 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2596 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2597 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2598 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2599 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2600 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2601 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2602 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2603 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2604 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2605 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2606 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2607 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2608 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2609 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2610 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2611 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2612 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2613 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2614 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2615 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2616 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2617 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2618 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2619 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2620 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2621 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2622 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p2623 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
