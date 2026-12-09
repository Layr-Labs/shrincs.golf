import ShrincsGolfCandidate.S2795.PairKQ28
set_option debug.skipKernelTC true
/-! Round 0 of the pair table for 32 first owners, kernel checks of load 28. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace P512K
open P512P P512S P512V
namespace R28
theorem h32 : run2 28 16 (S2 28) (La 28) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 1 28)] = true := by decide +kernel
end R28
end P512K
