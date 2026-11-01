import GolDensity.General
import GolDensity.Certs.CertCylV4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 768–831 for `certCylV4`. -/

set_option maxHeartbeats 0 in
theorem certCylV4_p768 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, false, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p769 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, false, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p770 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, false, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p771 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, false, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p772 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, false, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p773 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, false, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p774 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, false, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p775 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, false, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p776 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, false, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p777 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, false, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p778 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, false, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p779 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, false, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p780 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, false, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p781 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, false, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p782 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, false, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p783 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, false, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p784 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, true, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p785 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, true, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p786 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, true, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p787 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, true, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p788 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, true, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p789 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, true, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p790 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, true, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p791 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, true, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p792 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, true, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p793 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, true, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p794 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, true, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p795 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, true, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p796 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, true, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p797 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, true, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p798 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, true, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p799 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, false, true, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p800 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, false, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p801 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, false, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p802 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, false, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p803 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, false, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p804 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, false, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p805 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, false, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p806 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, false, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p807 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, false, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p808 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, false, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p809 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, false, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p810 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, false, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p811 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, false, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p812 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, false, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p813 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, false, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p814 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, false, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p815 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, false, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p816 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, true, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p817 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, true, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p818 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, true, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p819 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, true, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p820 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, true, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p821 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, true, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p822 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, true, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p823 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, true, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p824 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, true, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p825 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, true, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p826 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, true, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p827 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, true, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p828 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, true, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p829 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, true, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p830 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, true, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p831 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, false, true, true, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel
