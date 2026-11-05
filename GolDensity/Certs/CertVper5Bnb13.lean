import GolDensity.General
import GolDensity.Certs.CertVper5Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 832–895 for `certVper5`. -/

set_option maxHeartbeats 0 in
theorem certVper5_p832 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p833 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p834 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p835 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p836 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p837 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p838 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p839 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p840 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p841 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p842 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p843 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p844 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p845 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p846 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p847 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p848 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p849 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p850 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p851 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p852 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p853 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p854 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p855 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p856 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p857 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p858 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p859 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p860 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p861 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p862 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p863 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, false, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p864 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p865 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p866 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p867 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p868 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p869 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p870 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p871 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p872 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p873 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p874 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p875 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p876 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p877 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p878 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p879 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p880 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p881 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p882 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p883 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p884 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p885 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p886 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p887 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p888 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p889 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p890 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p891 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p892 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p893 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p894 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p895 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [false, true, true, false, true, true, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel
