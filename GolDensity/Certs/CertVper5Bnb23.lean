import GolDensity.General
import GolDensity.Certs.CertVper5Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 1472–1535 for `certVper5`. -/

set_option maxHeartbeats 0 in
theorem certVper5_p1472 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1473 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1474 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1475 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1476 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1477 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1478 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1479 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1480 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1481 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1482 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1483 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1484 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1485 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1486 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1487 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1488 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1489 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1490 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1491 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1492 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1493 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1494 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1495 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1496 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1497 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1498 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1499 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1500 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1501 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1502 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1503 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, false, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1504 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1505 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1506 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1507 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1508 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1509 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1510 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1511 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1512 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1513 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1514 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1515 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1516 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1517 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1518 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1519 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1520 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1521 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1522 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1523 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1524 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1525 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1526 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1527 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1528 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1529 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1530 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1531 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1532 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1533 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1534 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1535 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, true, true, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel
