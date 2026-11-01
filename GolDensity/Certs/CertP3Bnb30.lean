import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 1920–1983 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p1920 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1921 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1922 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1923 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1924 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1925 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1926 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1927 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1928 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1929 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1930 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1931 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1932 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1933 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1934 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1935 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1936 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1937 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1938 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1939 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1940 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1941 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1942 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1943 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1944 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1945 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1946 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1947 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1948 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1949 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1950 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1951 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1952 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1953 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1954 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1955 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1956 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1957 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1958 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1959 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1960 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1961 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1962 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1963 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1964 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1965 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1966 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1967 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1968 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1969 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1970 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1971 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1972 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1973 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1974 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1975 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1976 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1977 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1978 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1979 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1980 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1981 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1982 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1983 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, true, true, false, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
