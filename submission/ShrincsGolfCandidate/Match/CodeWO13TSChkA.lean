import ShrincsGolfCandidate.Match.CodeWO13TSDef
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PWO13
theorem bb0 : tsA_bb 160 28 0 TS_bb = true := by decide +kernel
theorem bb1 : tsA_bb 160 28 1 TS_bb = true := by decide +kernel
theorem bb2 : tsA_bb 160 28 2 TS_bb = true := by decide +kernel
theorem ab0 : tsA_1b 148 28 0 TS_1b TS_b1 = true := by decide +kernel
theorem ab1 : tsA_1b 148 28 1 TS_1b TS_b1 = true := by decide +kernel
theorem ab2 : tsA_1b 148 28 2 TS_1b TS_b1 = true := by decide +kernel
theorem ab3 : tsA_1b 148 28 3 TS_1b TS_b1 = true := by decide +kernel
theorem ab4 : tsA_1b 148 28 4 TS_1b TS_b1 = true := by decide +kernel
end PWO13
