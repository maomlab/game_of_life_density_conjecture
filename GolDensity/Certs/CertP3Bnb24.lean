import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 1536–1599 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p1536 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1537 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1538 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1539 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1540 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1541 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1542 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1543 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1544 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1545 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1546 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1547 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1548 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1549 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1550 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1551 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1552 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1553 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1554 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1555 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1556 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1557 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1558 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1559 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1560 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1561 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1562 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1563 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1564 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1565 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1566 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1567 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1568 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1569 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1570 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1571 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1572 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1573 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1574 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1575 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1576 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1577 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1578 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1579 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1580 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1581 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1582 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1583 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1584 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1585 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1586 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1587 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1588 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1589 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1590 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1591 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1592 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1593 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1594 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1595 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1596 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1597 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1598 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1599 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, true, false, false, false, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
