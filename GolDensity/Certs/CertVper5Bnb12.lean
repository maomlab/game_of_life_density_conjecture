import GolDensity.General
import GolDensity.Certs.CertVper5Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 768–831 for `certVper5`. -/

set_option maxHeartbeats 0 in
theorem certVper5_p768 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p769 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p770 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p771 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p772 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p773 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p774 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p775 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p776 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p777 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p778 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p779 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p780 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p781 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p782 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p783 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p784 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p785 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p786 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p787 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p788 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p789 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p790 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p791 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p792 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p793 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p794 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p795 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p796 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p797 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p798 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p799 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, false, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p800 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p801 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p802 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p803 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p804 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p805 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p806 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p807 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p808 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p809 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p810 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p811 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p812 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p813 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p814 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p815 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p816 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p817 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p818 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p819 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p820 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p821 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p822 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p823 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p824 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p825 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p826 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p827 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p828 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p829 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p830 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p831 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, false, true, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel
