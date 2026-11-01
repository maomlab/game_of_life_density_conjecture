import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 768–831 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p768 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p769 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p770 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p771 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p772 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p773 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p774 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p775 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p776 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p777 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p778 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p779 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p780 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p781 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p782 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p783 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p784 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p785 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p786 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p787 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p788 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p789 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p790 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p791 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p792 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p793 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p794 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p795 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p796 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p797 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p798 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p799 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p800 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p801 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p802 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p803 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p804 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p805 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p806 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p807 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p808 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p809 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p810 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p811 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p812 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p813 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p814 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p815 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p816 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p817 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p818 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p819 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p820 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p821 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p822 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p823 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p824 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p825 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p826 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p827 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p828 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p829 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p830 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p831 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, false, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
