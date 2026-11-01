import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 1408–1471 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p1408 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1409 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1410 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1411 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1412 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1413 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1414 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1415 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1416 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1417 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1418 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1419 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1420 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1421 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1422 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1423 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1424 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1425 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1426 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1427 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1428 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1429 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1430 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1431 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1432 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1433 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1434 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1435 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1436 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1437 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1438 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1439 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1440 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1441 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1442 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1443 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1444 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1445 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1446 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1447 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1448 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1449 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1450 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1451 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1452 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1453 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1454 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1455 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1456 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1457 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1458 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1459 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1460 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1461 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1462 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1463 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1464 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1465 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1466 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1467 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1468 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1469 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1470 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1471 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, true, false, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
