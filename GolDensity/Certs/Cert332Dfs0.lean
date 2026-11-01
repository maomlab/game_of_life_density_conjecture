import GolDensity.Certs.Cert332Data

set_option maxRecDepth 100000

/-! Kernel-checked DFS prefix lemmas 0–15 for `cert332` (generated). -/

set_option maxHeartbeats 0 in
theorem cert332_p0 : dfs cert332.base.c 12 6 (applyPrefix 0 [false, false, false, false, false, false] cert332.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cert332_p1 : dfs cert332.base.c 12 6 (applyPrefix 0 [false, false, false, false, false, true] cert332.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cert332_p2 : dfs cert332.base.c 12 6 (applyPrefix 0 [false, false, false, false, true, false] cert332.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cert332_p3 : dfs cert332.base.c 12 6 (applyPrefix 0 [false, false, false, false, true, true] cert332.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cert332_p4 : dfs cert332.base.c 12 6 (applyPrefix 0 [false, false, false, true, false, false] cert332.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cert332_p5 : dfs cert332.base.c 12 6 (applyPrefix 0 [false, false, false, true, false, true] cert332.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cert332_p6 : dfs cert332.base.c 12 6 (applyPrefix 0 [false, false, false, true, true, false] cert332.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cert332_p7 : dfs cert332.base.c 12 6 (applyPrefix 0 [false, false, false, true, true, true] cert332.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cert332_p8 : dfs cert332.base.c 12 6 (applyPrefix 0 [false, false, true, false, false, false] cert332.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cert332_p9 : dfs cert332.base.c 12 6 (applyPrefix 0 [false, false, true, false, false, true] cert332.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cert332_p10 : dfs cert332.base.c 12 6 (applyPrefix 0 [false, false, true, false, true, false] cert332.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cert332_p11 : dfs cert332.base.c 12 6 (applyPrefix 0 [false, false, true, false, true, true] cert332.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cert332_p12 : dfs cert332.base.c 12 6 (applyPrefix 0 [false, false, true, true, false, false] cert332.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cert332_p13 : dfs cert332.base.c 12 6 (applyPrefix 0 [false, false, true, true, false, true] cert332.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cert332_p14 : dfs cert332.base.c 12 6 (applyPrefix 0 [false, false, true, true, true, false] cert332.factors) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem cert332_p15 : dfs cert332.base.c 12 6 (applyPrefix 0 [false, false, true, true, true, true] cert332.factors) = true := by
  decide +kernel

