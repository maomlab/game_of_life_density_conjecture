import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 1472–1535 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p1472 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1473 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1474 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1475 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1476 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1477 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1478 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1479 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1480 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1481 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1482 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1483 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1484 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1485 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1486 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1487 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1488 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1489 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1490 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1491 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1492 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1493 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1494 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1495 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1496 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1497 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1498 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1499 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1500 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1501 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1502 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1503 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1504 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1505 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1506 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1507 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1508 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1509 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1510 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1511 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1512 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1513 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1514 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1515 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1516 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1517 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1518 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1519 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1520 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1521 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1522 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1523 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1524 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1525 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1526 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1527 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1528 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1529 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1530 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1531 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1532 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1533 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1534 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1535 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, true, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
