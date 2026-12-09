import ShrincsGolfCandidate.S2795.PairTSProg
import ShrincsGolfCandidate.S2795.PairTS
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace P512S
theorem ts3 : P512T.tsA 140 28 3 PD0.MM.TS = true := by decide +kernel
theorem ts4 : P512T.tsA 140 28 4 PD0.MM.TS = true := by decide +kernel
theorem ts5 : P512T.tsA 140 28 5 PD0.MM.TS = true := by decide +kernel
end P512S
