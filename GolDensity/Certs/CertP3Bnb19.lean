import GolDensity.SpaceTime
import GolDensity.Certs.CertP3Data

set_option maxRecDepth 100000

/-! Branch-and-bound prefix lemmas 1216–1279 for `certP3`. -/

set_option maxHeartbeats 0 in
theorem certP3_p1216 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1217 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1218 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1219 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1220 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1221 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1222 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1223 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1224 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1225 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1226 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1227 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1228 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1229 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1230 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1231 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1232 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1233 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1234 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1235 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1236 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1237 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1238 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1239 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1240 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1241 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1242 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1243 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1244 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1245 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1246 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1247 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, false, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1248 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, false, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1249 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, false, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1250 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, false, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1251 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, false, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1252 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, false, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1253 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, false, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1254 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, false, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1255 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, false, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1256 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, false, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1257 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, false, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1258 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, false, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1259 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, false, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1260 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, false, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1261 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, false, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1262 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, false, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1263 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, false, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1264 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, true, false, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1265 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, true, false, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1266 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, true, false, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1267 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, true, false, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1268 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, true, false, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1269 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, true, false, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1270 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, true, false, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1271 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, true, false, true, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1272 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, true, true, false, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1273 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, true, true, false, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1274 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, true, true, false, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1275 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, true, true, false, true, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1276 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, true, true, true, false, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1277 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, true, true, true, false, true] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1278 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, true, true, true, true, false] certP3.mfactors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certP3_p1279 : bdfs certP3.base.c 15 12 (applyMPrefix 0 [false, true, false, false, true, true, true, true, true, true, true, true] certP3.mfactors) = true := by
  decide +kernel
