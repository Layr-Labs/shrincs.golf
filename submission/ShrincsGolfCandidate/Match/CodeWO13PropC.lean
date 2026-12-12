import ShrincsGolfCandidate.Match.CodeWO13V
/-!
# `O13_min3` Kernel Checks: Loads 26..28 (`CodeWO13PropC.lean`)
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
set_option Elab.async false

namespace PWO13

noncomputable def M13_0_26 : List (List (List ℕ)) := o13Mid6% 0 26
theorem chk1_0_26 : o13Half1 0 26 M13_0_26 = 1 := by decide +kernel
theorem chk2_0_26 : o13Half2 0 26 M13_0_26 = 1 := by decide +kernel

noncomputable def M13_1_26 : List (List (List ℕ)) := o13Mid6% 1 26
theorem chk1_1_26 : o13Half1 1 26 M13_1_26 = 1 := by decide +kernel
theorem chk2_1_26 : o13Half2 1 26 M13_1_26 = 1 := by decide +kernel

noncomputable def M13_0_27 : List (List (List ℕ)) := o13Mid6% 0 27
theorem chk1_0_27 : o13Half1 0 27 M13_0_27 = 1 := by decide +kernel
theorem chk2_0_27 : o13Half2 0 27 M13_0_27 = 1 := by decide +kernel

noncomputable def M13_1_27 : List (List (List ℕ)) := o13Mid6% 1 27
theorem chk1_1_27 : o13Half1 1 27 M13_1_27 = 1 := by decide +kernel
theorem chk2_1_27 : o13Half2 1 27 M13_1_27 = 1 := by decide +kernel

noncomputable def M13_0_28 : List (List (List ℕ)) := o13Mid6% 0 28
theorem chk1_0_28 : o13Half1 0 28 M13_0_28 = 1 := by decide +kernel
theorem chk2_0_28 : o13Half2 0 28 M13_0_28 = 1 := by decide +kernel

noncomputable def M13_1_28 : List (List (List ℕ)) := o13Mid6% 1 28
theorem chk1_1_28 : o13Half1 1 28 M13_1_28 = 1 := by decide +kernel
theorem chk2_1_28 : o13Half2 1 28 M13_1_28 = 1 := by decide +kernel

end PWO13
