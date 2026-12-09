import ShrincsGolfCandidate.S2795.PathMidK
import ShrincsGolfCandidate.S2795.PairSound
import ShrincsGolfCandidate.S2795.PairLaw4
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
namespace P512E
theorem lcA : P512L.lawC 1 140 250 28 KA = true := by decide +kernel
theorem lcB : P512L.lawC 2 140 275 28 KB = true := by decide +kernel
theorem kcA : P512S.Kchk 28 250 11 KA = true := by decide +kernel
theorem kcB : P512S.Kchk 28 275 11 KB = true := by decide +kernel
end P512E
