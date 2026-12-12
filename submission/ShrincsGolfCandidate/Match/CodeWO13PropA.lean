import ShrincsGolfCandidate.Match.CodeWO13V
/-!
# `O13_min3` Kernel Checks: Loads 13..22 (`CodeWO13PropA.lean`)
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
set_option Elab.async false

namespace PWO13

theorem chk_0_13 : o13RunQ 0 13 = 1 := by decide +kernel
theorem chk_1_13 : o13RunQ 1 13 = 1 := by decide +kernel
theorem chk_0_14 : o13RunQ 0 14 = 1 := by decide +kernel
theorem chk_1_14 : o13RunQ 1 14 = 1 := by decide +kernel
theorem chk_0_15 : o13RunQ 0 15 = 1 := by decide +kernel
theorem chk_1_15 : o13RunQ 1 15 = 1 := by decide +kernel
theorem chk_0_16 : o13RunQ 0 16 = 1 := by decide +kernel
theorem chk_1_16 : o13RunQ 1 16 = 1 := by decide +kernel
theorem chk_0_17 : o13RunQ 0 17 = 1 := by decide +kernel
theorem chk_1_17 : o13RunQ 1 17 = 1 := by decide +kernel
theorem chk_0_18 : o13RunQ 0 18 = 1 := by decide +kernel
theorem chk_1_18 : o13RunQ 1 18 = 1 := by decide +kernel
theorem chk_0_19 : o13RunQ 0 19 = 1 := by decide +kernel
theorem chk_1_19 : o13RunQ 1 19 = 1 := by decide +kernel
theorem chk_0_20 : o13RunQ 0 20 = 1 := by decide +kernel
theorem chk_1_20 : o13RunQ 1 20 = 1 := by decide +kernel
theorem chk_0_21 : o13RunQ 0 21 = 1 := by decide +kernel
theorem chk_1_21 : o13RunQ 1 21 = 1 := by decide +kernel
theorem chk_0_22 : o13RunQ 0 22 = 1 := by decide +kernel
theorem chk_1_22 : o13RunQ 1 22 = 1 := by decide +kernel

end PWO13
