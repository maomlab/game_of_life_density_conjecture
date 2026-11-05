import GolDensity.General
import GolDensity.Certs.CertVper5Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 1408–1471 for `certVper5`. -/

set_option maxHeartbeats 0 in
theorem certVper5_p1408 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1409 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1410 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1411 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1412 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1413 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1414 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1415 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1416 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1417 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1418 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1419 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1420 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1421 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1422 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1423 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1424 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1425 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1426 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1427 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1428 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1429 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1430 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1431 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1432 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1433 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1434 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1435 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1436 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1437 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1438 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1439 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, false, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1440 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1441 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1442 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1443 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1444 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1445 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1446 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1447 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1448 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1449 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1450 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1451 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1452 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1453 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1454 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1455 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1456 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1457 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1458 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1459 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1460 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1461 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1462 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1463 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1464 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1465 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1466 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1467 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1468 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1469 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1470 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1471 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, true, false, true, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel
