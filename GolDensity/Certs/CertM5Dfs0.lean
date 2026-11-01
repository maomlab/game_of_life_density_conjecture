import GolDensity.Certs.CertM5Data

set_option maxRecDepth 100000

/-! Kernel-checked DFS prefix lemmas 0–15 for `certM5` (generated). -/

set_option maxHeartbeats 0 in
theorem certM5_p0 : dfs certM5.base.c 12 6 (applyPrefix 0 [false, false, false, false, false, false] certM5.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certM5_p1 : dfs certM5.base.c 12 6 (applyPrefix 0 [false, false, false, false, false, true] certM5.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certM5_p2 : dfs certM5.base.c 12 6 (applyPrefix 0 [false, false, false, false, true, false] certM5.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certM5_p3 : dfs certM5.base.c 12 6 (applyPrefix 0 [false, false, false, false, true, true] certM5.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certM5_p4 : dfs certM5.base.c 12 6 (applyPrefix 0 [false, false, false, true, false, false] certM5.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certM5_p5 : dfs certM5.base.c 12 6 (applyPrefix 0 [false, false, false, true, false, true] certM5.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certM5_p6 : dfs certM5.base.c 12 6 (applyPrefix 0 [false, false, false, true, true, false] certM5.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certM5_p7 : dfs certM5.base.c 12 6 (applyPrefix 0 [false, false, false, true, true, true] certM5.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certM5_p8 : dfs certM5.base.c 12 6 (applyPrefix 0 [false, false, true, false, false, false] certM5.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certM5_p9 : dfs certM5.base.c 12 6 (applyPrefix 0 [false, false, true, false, false, true] certM5.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certM5_p10 : dfs certM5.base.c 12 6 (applyPrefix 0 [false, false, true, false, true, false] certM5.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certM5_p11 : dfs certM5.base.c 12 6 (applyPrefix 0 [false, false, true, false, true, true] certM5.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certM5_p12 : dfs certM5.base.c 12 6 (applyPrefix 0 [false, false, true, true, false, false] certM5.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certM5_p13 : dfs certM5.base.c 12 6 (applyPrefix 0 [false, false, true, true, false, true] certM5.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certM5_p14 : dfs certM5.base.c 12 6 (applyPrefix 0 [false, false, true, true, true, false] certM5.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem certM5_p15 : dfs certM5.base.c 12 6 (applyPrefix 0 [false, false, true, true, true, true] certM5.factors) = true := by
  decide +kernel

