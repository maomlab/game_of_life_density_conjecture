import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 1344–1407 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p1344 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1345 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1346 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1347 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1348 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1349 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1350 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1351 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1352 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1353 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1354 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1355 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1356 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1357 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1358 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1359 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1360 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1361 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1362 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1363 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1364 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1365 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1366 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1367 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1368 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1369 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1370 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1371 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1372 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1373 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1374 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1375 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1376 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1377 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1378 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1379 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1380 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1381 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1382 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1383 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1384 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1385 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1386 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1387 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1388 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1389 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1390 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1391 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1392 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1393 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1394 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1395 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1396 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1397 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1398 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1399 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1400 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1401 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1402 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1403 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1404 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1405 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1406 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1407 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, true, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
