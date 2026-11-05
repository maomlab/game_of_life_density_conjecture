import GolDensity.General
import GolDensity.Certs.CertVper5Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 1792–1855 for `certVper5`. -/

set_option maxHeartbeats 0 in
theorem certVper5_p1792 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1793 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1794 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1795 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1796 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1797 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1798 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1799 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1800 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1801 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1802 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1803 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1804 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1805 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1806 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1807 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1808 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1809 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1810 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1811 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1812 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1813 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1814 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1815 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1816 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1817 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1818 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1819 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1820 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1821 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1822 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1823 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, false, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1824 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1825 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1826 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1827 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1828 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1829 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1830 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1831 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1832 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1833 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1834 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1835 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1836 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1837 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1838 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1839 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1840 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1841 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1842 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1843 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1844 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1845 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1846 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1847 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1848 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1849 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1850 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1851 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1852 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1853 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1854 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1855 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, true, false, false, true, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel
