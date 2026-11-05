import GolDensity.General
import GolDensity.Certs.CertVper5Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 1664–1727 for `certVper5`. -/

set_option maxHeartbeats 0 in
theorem certVper5_p1664 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1665 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1666 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1667 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1668 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1669 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1670 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1671 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1672 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1673 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1674 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1675 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1676 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1677 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1678 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1679 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1680 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1681 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1682 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1683 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1684 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1685 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1686 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1687 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1688 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1689 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1690 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1691 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1692 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1693 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1694 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1695 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, false, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1696 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1697 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1698 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1699 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1700 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1701 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1702 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1703 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1704 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1705 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1706 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1707 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1708 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1709 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1710 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1711 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1712 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1713 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1714 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1715 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1716 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1717 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1718 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1719 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1720 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1721 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1722 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1723 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1724 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1725 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1726 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1727 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, true, false, true, false, true, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel
