import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 768–831 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p768 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p769 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p770 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p771 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p772 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p773 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p774 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p775 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p776 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p777 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p778 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p779 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p780 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p781 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p782 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p783 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p784 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p785 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p786 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p787 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p788 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p789 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p790 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p791 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p792 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p793 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p794 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p795 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p796 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p797 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p798 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p799 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p800 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p801 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p802 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p803 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p804 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p805 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p806 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p807 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p808 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p809 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p810 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p811 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p812 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p813 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p814 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p815 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p816 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p817 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p818 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p819 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p820 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p821 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p822 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p823 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p824 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p825 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p826 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p827 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p828 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p829 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p830 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p831 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
