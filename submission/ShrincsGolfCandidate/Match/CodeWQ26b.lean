import ShrincsGolfCandidate.Match.CodeWQ26
/-! Pair tables, weighted middle code: round 1, load 26, direct term. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PWK
open P512K P512P P512V
open PWS (S2)
namespace R26
theorem hd0 : stD 26 (S2 26) c 0 11 = true := by decide +kernel
theorem hd11 : stD 26 (S2 26) c 11 5 = true := by decide +kernel
theorem hd16 : stD 26 (S2 26) c 16 5 = true := by decide +kernel
theorem hd21 : stD 26 (S2 26) c 21 6 = true := by decide +kernel
end R26
end PWK
