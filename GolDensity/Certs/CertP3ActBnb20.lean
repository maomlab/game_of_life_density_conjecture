import GolDensity.SpaceTimeAct
import GolDensity.Certs.CertP3ActData

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 1280–1343 for `certP3Act`. -/

set_option maxHeartbeats 0 in
theorem certP3Act_p1280 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1281 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1282 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1283 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1284 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1285 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1286 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1287 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1288 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1289 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1290 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1291 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1292 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1293 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1294 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1295 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1296 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1297 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1298 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1299 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1300 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1301 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1302 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1303 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1304 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1305 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1306 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1307 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1308 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1309 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1310 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1311 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, false, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1312 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, false, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1313 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, false, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1314 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, false, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1315 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, false, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1316 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, false, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1317 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, false, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1318 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, false, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1319 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, false, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1320 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, false, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1321 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, false, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1322 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, false, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1323 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, false, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1324 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, false, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1325 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, false, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1326 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, false, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1327 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, false, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1328 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, true, false, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1329 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, true, false, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1330 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, true, false, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1331 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, true, false, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1332 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, true, false, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1333 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, true, false, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1334 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, true, false, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1335 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, true, false, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1336 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, true, true, false, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1337 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, true, true, false, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1338 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, true, true, false, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1339 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, true, true, false, true, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1340 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, true, true, true, false, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1341 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, true, true, true, false, true] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1342 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, true, true, true, true, false] certP3Act.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3Act_p1343 : bdfs certP3Act.base.c 15 12 (applyMPrefix 0 [false, true, false, true, false, false, true, true, true, true, true, true] certP3Act.mfactors) = true := by
  decide +kernel
