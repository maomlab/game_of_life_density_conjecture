import GolDensity.General
import GolDensity.Certs.CertVper5Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 1280–1343 for `certVper5`. -/

set_option maxHeartbeats 0 in
theorem certVper5_p1280 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1281 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1282 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1283 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1284 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1285 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1286 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1287 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1288 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1289 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1290 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1291 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1292 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1293 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1294 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1295 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1296 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1297 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1298 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1299 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1300 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1301 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1302 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1303 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1304 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1305 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1306 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1307 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1308 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1309 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1310 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1311 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, false, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1312 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1313 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1314 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1315 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1316 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1317 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1318 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1319 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1320 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1321 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1322 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1323 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1324 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1325 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1326 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1327 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1328 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1329 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1330 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1331 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1332 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1333 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1334 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1335 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1336 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1337 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1338 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1339 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1340 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1341 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1342 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1343 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, true, false, false, true, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel
