import GolDensity.General
import GolDensity.Certs.CertCylV4Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 832–895 for `certCylV4`. -/

set_option maxHeartbeats 0 in
theorem certCylV4_p832 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, false, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p833 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, false, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p834 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, false, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p835 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, false, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p836 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, false, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p837 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, false, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p838 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, false, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p839 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, false, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p840 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, false, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p841 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, false, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p842 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, false, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p843 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, false, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p844 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, false, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p845 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, false, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p846 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, false, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p847 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, false, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p848 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, true, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p849 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, true, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p850 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, true, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p851 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, true, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p852 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, true, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p853 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, true, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p854 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, true, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p855 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, true, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p856 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, true, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p857 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, true, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p858 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, true, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p859 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, true, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p860 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, true, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p861 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, true, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p862 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, true, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p863 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, false, true, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p864 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, false, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p865 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, false, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p866 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, false, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p867 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, false, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p868 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, false, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p869 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, false, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p870 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, false, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p871 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, false, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p872 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, false, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p873 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, false, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p874 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, false, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p875 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, false, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p876 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, false, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p877 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, false, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p878 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, false, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p879 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, false, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p880 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, true, false, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p881 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, true, false, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p882 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, true, false, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p883 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, true, false, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p884 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, true, false, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p885 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, true, false, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p886 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, true, false, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p887 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, true, false, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p888 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, true, true, false, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p889 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, true, true, false, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p890 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, true, true, false, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p891 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, true, true, false, true, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p892 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, true, true, true, false, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p893 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, true, true, true, false, true] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p894 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, true, true, true, true, false] certCylV4.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certCylV4_p895 : bdfs certCylV4.base.c 14 10 (applyMPrefix 0 [true, true, false, true, true, true, true, true, true, true] certCylV4.mfactors) = true := by
  decide +kernel
