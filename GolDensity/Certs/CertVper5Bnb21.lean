import GolDensity.General
import GolDensity.Certs.CertVper5Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 1344–1407 for `certVper5`. -/

set_option maxHeartbeats 0 in
theorem certVper5_p1344 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1345 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1346 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1347 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1348 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1349 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1350 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1351 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1352 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1353 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1354 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1355 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1356 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1357 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1358 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1359 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1360 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1361 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1362 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1363 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1364 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1365 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1366 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1367 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1368 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1369 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1370 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1371 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1372 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1373 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1374 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1375 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, false, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1376 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1377 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1378 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1379 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1380 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1381 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1382 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1383 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1384 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1385 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1386 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1387 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1388 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1389 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1390 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1391 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1392 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1393 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1394 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1395 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1396 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1397 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1398 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1399 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1400 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1401 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1402 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1403 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1404 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1405 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1406 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1407 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, true, true, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel
