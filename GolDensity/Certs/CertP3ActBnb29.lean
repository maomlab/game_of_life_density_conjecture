import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 1856–1919 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p1856 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1857 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1858 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1859 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1860 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1861 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1862 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1863 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1864 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1865 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1866 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1867 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1868 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1869 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1870 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1871 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1872 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1873 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1874 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1875 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1876 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1877 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1878 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1879 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1880 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1881 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1882 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1883 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1884 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1885 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1886 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1887 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1888 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1889 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1890 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1891 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1892 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1893 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1894 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1895 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1896 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1897 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1898 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1899 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1900 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1901 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1902 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1903 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1904 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1905 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1906 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1907 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1908 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1909 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1910 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1911 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1912 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1913 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1914 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1915 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1916 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1917 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1918 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1919 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, true, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
