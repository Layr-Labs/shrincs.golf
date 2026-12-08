import ShrincsGolfCandidate.S2795.PairKQ27
set_option debug.skipKernelTC true
/-! Round 0 of the pair table for 32 and 64 first owners, kernel checks of load 27. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace P512K
open P512P P512S P512V
namespace R27
theorem h32 : run2 27 16 (S2 27) (La 27) c.o [(1, Lgr1, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 1 27)] = true := by decide +kernel
end R27
namespace R27
theorem h64 : run2 27 16 (S2 27) (La 27) c.o [(2, Lgr2, ShrincsGolfCandidate.S2795.Sheet.at2 ShrincsGolfCandidate.S2795.Sheet.Pu 2 27)] = true := by decide +kernel
end R27
end P512K
