import ShrincsGolfCandidate.Match.CodeWO13V
/-!
# `O13_min3` Kernel Checks: Loads 23..25 (`CodeWO13PropB.lean`)
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
set_option Elab.async false

namespace PWO13

noncomputable def M13_0_23 : List (List (List ℕ)) := o13Mid6% 0 23
theorem chk1_0_23 : o13Half1 0 23 M13_0_23 = 1 := by decide +kernel
theorem chk2_0_23 : o13Half2 0 23 M13_0_23 = 1 := by decide +kernel

noncomputable def M13_1_23 : List (List (List ℕ)) := o13Mid6% 1 23
theorem chk1_1_23 : o13Half1 1 23 M13_1_23 = 1 := by decide +kernel
theorem chk2_1_23 : o13Half2 1 23 M13_1_23 = 1 := by decide +kernel

noncomputable def M13_0_24 : List (List (List ℕ)) := o13Mid6% 0 24
theorem chk1_0_24 : o13Half1 0 24 M13_0_24 = 1 := by decide +kernel
theorem chk2_0_24 : o13Half2 0 24 M13_0_24 = 1 := by decide +kernel

noncomputable def M13_1_24 : List (List (List ℕ)) := o13Mid6% 1 24
theorem chk1_1_24 : o13Half1 1 24 M13_1_24 = 1 := by decide +kernel
theorem chk2_1_24 : o13Half2 1 24 M13_1_24 = 1 := by decide +kernel

noncomputable def M13_0_25 : List (List (List ℕ)) := o13Mid6% 0 25
theorem chk1_0_25 : o13Half1 0 25 M13_0_25 = 1 := by decide +kernel
theorem chk2_0_25 : o13Half2 0 25 M13_0_25 = 1 := by decide +kernel

noncomputable def M13_1_25 : List (List (List ℕ)) := o13Mid6% 1 25
theorem chk1_1_25 : o13Half1 1 25 M13_1_25 = 1 := by decide +kernel
theorem chk2_1_25 : o13Half2 1 25 M13_1_25 = 1 := by decide +kernel

end PWO13
