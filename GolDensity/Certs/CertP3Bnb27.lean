import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 1728–1791 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p1728 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1729 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1730 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1731 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1732 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1733 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1734 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1735 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1736 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1737 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1738 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1739 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1740 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1741 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1742 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1743 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1744 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1745 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1746 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1747 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1748 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1749 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1750 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1751 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1752 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1753 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1754 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1755 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1756 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1757 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1758 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1759 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1760 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1761 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1762 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1763 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1764 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1765 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1766 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1767 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1768 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1769 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1770 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1771 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1772 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1773 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1774 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1775 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1776 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1777 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1778 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1779 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1780 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1781 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1782 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1783 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1784 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1785 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1786 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1787 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1788 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1789 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1790 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1791 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, true, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
