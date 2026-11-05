import GolDensity.General
import GolDensity.Certs.CertVper5Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 1856–1919 for `certVper5`. -/

set_option maxHeartbeats 0 in
theorem certVper5_p1856 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1857 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1858 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1859 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1860 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1861 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1862 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1863 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1864 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1865 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1866 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1867 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1868 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1869 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1870 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1871 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1872 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1873 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1874 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1875 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1876 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1877 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1878 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1879 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1880 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1881 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1882 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1883 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1884 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1885 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1886 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1887 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, false, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1888 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1889 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1890 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1891 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1892 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1893 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1894 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1895 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1896 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1897 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1898 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1899 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1900 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1901 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1902 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1903 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1904 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1905 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1906 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1907 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1908 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1909 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1910 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1911 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1912 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1913 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1914 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1915 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1916 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1917 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1918 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1919 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, true, true, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel
