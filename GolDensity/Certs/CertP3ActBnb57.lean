import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 3648–3711 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p3648 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3649 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3650 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3651 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3652 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3653 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3654 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3655 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3656 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3657 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3658 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3659 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3660 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3661 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3662 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3663 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3664 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3665 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3666 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3667 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3668 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3669 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3670 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3671 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3672 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3673 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3674 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3675 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3676 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3677 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3678 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3679 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3680 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3681 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3682 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3683 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3684 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3685 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3686 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3687 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3688 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3689 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3690 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3691 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3692 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3693 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3694 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3695 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3696 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3697 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3698 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3699 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3700 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3701 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3702 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3703 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3704 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3705 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3706 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3707 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3708 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3709 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3710 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p3711 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [true, true, true, false, false, true, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
