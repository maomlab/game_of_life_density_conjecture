import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 3584–3647 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p3584 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3585 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3586 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3587 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3588 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3589 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3590 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3591 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3592 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3593 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3594 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3595 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3596 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3597 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3598 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3599 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3600 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3601 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3602 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3603 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3604 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3605 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3606 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3607 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3608 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3609 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3610 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3611 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3612 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3613 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3614 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3615 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3616 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3617 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3618 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3619 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3620 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3621 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3622 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3623 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3624 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3625 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3626 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3627 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3628 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3629 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3630 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3631 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3632 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3633 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3634 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3635 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3636 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3637 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3638 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3639 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3640 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3641 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3642 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3643 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3644 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3645 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3646 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p3647 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, false, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
