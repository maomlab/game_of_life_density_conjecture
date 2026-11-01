import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 1664–1727 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p1664 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1665 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1666 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1667 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1668 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1669 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1670 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1671 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1672 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1673 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1674 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1675 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1676 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1677 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1678 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1679 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1680 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1681 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1682 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1683 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1684 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1685 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1686 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1687 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1688 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1689 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1690 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1691 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1692 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1693 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1694 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1695 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1696 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1697 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1698 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1699 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1700 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1701 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1702 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1703 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1704 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1705 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1706 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1707 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1708 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1709 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1710 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1711 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1712 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1713 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1714 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1715 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1716 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1717 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1718 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1719 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1720 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1721 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1722 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1723 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1724 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1725 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1726 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1727 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, true, false, true, false, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
