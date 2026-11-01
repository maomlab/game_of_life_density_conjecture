import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 2560–2623 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p2560 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2561 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2562 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2563 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2564 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2565 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2566 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2567 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2568 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2569 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2570 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2571 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2572 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2573 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2574 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2575 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2576 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2577 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2578 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2579 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2580 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2581 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2582 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2583 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2584 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2585 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2586 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2587 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2588 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2589 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2590 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2591 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2592 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2593 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2594 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2595 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2596 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2597 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2598 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2599 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2600 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2601 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2602 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2603 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2604 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2605 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2606 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2607 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2608 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2609 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2610 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2611 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2612 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2613 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2614 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2615 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2616 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2617 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2618 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2619 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2620 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2621 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2622 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p2623 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, false, true, false, false, false, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
