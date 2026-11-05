import GolDensity.General
import GolDensity.Certs.CertVper5Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 1920–1983 for `certVper5`. -/

set_option maxHeartbeats 0 in
theorem certVper5_p1920 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1921 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1922 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1923 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1924 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1925 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1926 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1927 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1928 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1929 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1930 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1931 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1932 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1933 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1934 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1935 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1936 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1937 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1938 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1939 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1940 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1941 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1942 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1943 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1944 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1945 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1946 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1947 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1948 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1949 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1950 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1951 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, false, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1952 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1953 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1954 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1955 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1956 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1957 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1958 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1959 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1960 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1961 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1962 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1963 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1964 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1965 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1966 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1967 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1968 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1969 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1970 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1971 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1972 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1973 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1974 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1975 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1976 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1977 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1978 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1979 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1980 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1981 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1982 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1983 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, true, false, true, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel
