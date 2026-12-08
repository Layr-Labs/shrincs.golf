import ShrincsGolfCandidate.S2795.PairTSProg
import ShrincsGolfCandidate.S2795.PairTS
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace P512S
theorem ts0 : P512T.tsA 140 28 0 PD0.MM.TS = true := by decide +kernel
theorem ts1 : P512T.tsA 140 28 1 PD0.MM.TS = true := by decide +kernel
theorem ts2 : P512T.tsA 140 28 2 PD0.MM.TS = true := by decide +kernel
end P512S
