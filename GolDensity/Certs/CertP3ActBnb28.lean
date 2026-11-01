import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 1792–1855 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p1792 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1793 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1794 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1795 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1796 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1797 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1798 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1799 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1800 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1801 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1802 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1803 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1804 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1805 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1806 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1807 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1808 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1809 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1810 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1811 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1812 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1813 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1814 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1815 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1816 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1817 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1818 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1819 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1820 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1821 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1822 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1823 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1824 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1825 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1826 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1827 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1828 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1829 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1830 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1831 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1832 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1833 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1834 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1835 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1836 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1837 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1838 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1839 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1840 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1841 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1842 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1843 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1844 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1845 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1846 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1847 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1848 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1849 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1850 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1851 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1852 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1853 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1854 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1855 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, true, false, false, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
