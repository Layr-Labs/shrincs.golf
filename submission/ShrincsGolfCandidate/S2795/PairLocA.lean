import ShrincsGolfCandidate.S2795.PairKDSound
import ShrincsGolfCandidate.S2795.PairKT
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace P512S
theorem kdc0 : P512D.kdC 130 28 0 PD0.KT = true := by decide +kernel
theorem kdc1 : P512D.kdC 130 28 1 PD0.KT = true := by decide +kernel
theorem kdc2 : P512D.kdC 130 28 2 PD0.KT = true := by decide +kernel
theorem ktc : PD0.KTchk 28 PD0.KT = true := by decide +kernel
end P512S
