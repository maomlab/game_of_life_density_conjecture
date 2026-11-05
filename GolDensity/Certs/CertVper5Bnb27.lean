import GolDensity.General
import GolDensity.Certs.CertVper5Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 1728–1791 for `certVper5`. -/

set_option maxHeartbeats 0 in
theorem certVper5_p1728 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1729 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1730 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1731 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1732 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1733 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1734 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1735 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1736 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1737 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1738 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1739 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1740 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1741 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1742 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1743 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1744 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1745 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1746 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1747 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1748 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1749 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1750 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1751 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1752 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1753 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1754 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1755 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1756 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1757 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1758 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1759 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, false, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1760 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1761 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1762 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1763 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1764 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1765 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1766 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1767 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1768 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1769 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1770 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1771 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1772 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1773 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1774 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1775 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1776 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1777 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1778 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1779 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1780 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1781 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1782 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1783 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1784 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1785 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1786 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1787 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1788 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1789 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1790 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1791 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, true, true, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel
