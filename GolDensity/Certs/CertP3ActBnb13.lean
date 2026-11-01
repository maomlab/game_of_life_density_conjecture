import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 832–895 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p832 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p833 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p834 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p835 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p836 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p837 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p838 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p839 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p840 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p841 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p842 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p843 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p844 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p845 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p846 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p847 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p848 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p849 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p850 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p851 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p852 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p853 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p854 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p855 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p856 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p857 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p858 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p859 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p860 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p861 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p862 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p863 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p864 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p865 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p866 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p867 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p868 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p869 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p870 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p871 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p872 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p873 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p874 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p875 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p876 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p877 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p878 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p879 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p880 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p881 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p882 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p883 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p884 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p885 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p886 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p887 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p888 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p889 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p890 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p891 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p892 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p893 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p894 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p895 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
