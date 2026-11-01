import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 1664–1727 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p1664 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1665 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1666 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1667 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1668 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1669 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1670 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1671 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1672 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1673 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1674 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1675 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1676 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1677 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1678 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1679 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1680 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1681 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1682 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1683 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1684 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1685 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1686 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1687 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1688 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1689 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1690 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1691 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1692 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1693 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1694 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1695 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1696 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1697 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1698 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1699 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1700 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1701 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1702 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1703 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1704 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1705 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1706 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1707 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1708 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1709 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1710 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1711 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1712 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1713 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1714 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1715 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1716 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1717 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1718 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1719 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1720 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1721 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1722 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1723 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1724 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1725 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1726 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1727 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
