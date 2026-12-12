import ShrincsGolfCandidate.Match.CodeWO13TSDef
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PWO13
theorem bb3 : tsA_bb 160 28 3 TS_bb = true := by decide +kernel
end PWO13
