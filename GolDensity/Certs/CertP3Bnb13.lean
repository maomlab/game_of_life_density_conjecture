import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 832–895 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p832 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p833 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p834 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p835 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p836 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p837 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p838 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p839 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p840 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p841 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p842 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p843 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p844 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p845 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p846 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p847 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p848 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p849 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p850 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p851 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p852 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p853 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p854 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p855 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p856 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p857 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p858 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p859 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p860 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p861 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p862 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p863 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p864 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p865 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p866 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p867 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p868 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p869 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p870 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p871 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p872 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p873 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p874 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p875 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p876 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p877 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p878 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p879 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p880 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p881 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p882 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p883 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p884 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p885 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p886 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p887 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p888 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p889 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p890 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p891 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p892 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p893 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p894 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p895 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, false, true, true, false, true, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
