import GolDensity.General
import GolDensity.Certs.CertVper5Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 1216–1279 for `certVper5`. -/

set_option maxHeartbeats 0 in
theorem certVper5_p1216 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1217 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1218 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1219 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1220 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1221 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1222 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1223 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1224 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1225 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1226 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1227 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1228 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1229 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1230 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1231 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1232 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1233 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1234 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1235 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1236 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1237 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1238 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1239 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1240 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1241 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1242 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1243 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1244 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1245 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1246 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1247 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, false, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1248 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, false, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1249 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, false, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1250 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, false, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1251 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, false, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1252 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, false, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1253 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, false, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1254 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, false, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1255 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, false, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1256 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, false, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1257 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, false, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1258 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, false, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1259 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, false, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1260 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, false, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1261 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, false, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1262 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, false, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1263 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, false, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1264 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, true, false, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1265 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, true, false, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1266 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, true, false, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1267 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, true, false, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1268 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, true, false, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1269 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, true, false, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1270 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, true, false, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1271 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, true, false, true, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1272 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, true, true, false, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1273 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, true, true, false, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1274 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, true, true, false, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1275 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, true, true, false, true, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1276 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, true, true, true, false, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1277 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, true, true, true, false, true] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1278 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, true, true, true, true, false] certVper5.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certVper5_p1279 : bdfs certVper5.base.c 19 11 (applyMPrefix 0 [true, false, false, true, true, true, true, true, true, true, true] certVper5.mfactors) = true := by
  decide +kernel
