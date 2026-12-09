import ShrincsGolfCandidate.S2795.PairKSRoot
import ShrincsGolfCandidate.S2795.PairKS
import ShrincsGolfCandidate.S2795.PairSQ
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace P512S
theorem ksc0 : P512D.ksC 176 28 0 PD0.KS = true := by decide +kernel
theorem ksc1 : P512D.ksC 176 28 1 PD0.KS = true := by decide +kernel
theorem ksc2 : P512D.ksC 176 28 2 PD0.KS = true := by decide +kernel
theorem sqc28 : P512D.sqC 28 PD0.KS PD0.M2.SQ = true := by decide +kernel
end P512S
