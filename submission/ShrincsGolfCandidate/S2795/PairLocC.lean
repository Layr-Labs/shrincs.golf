import ShrincsGolfCandidate.S2795.PairTJSound
import ShrincsGolfCandidate.S2795.PairLoc
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace P512S
theorem tjc28 : P512D.tjC 176 28 PD0.M2.TJ = true := by decide +kernel
theorem k2c : k2C 140 28 PD0.MM.K2g = true := by decide +kernel
theorem sqck : SQchk 28 PD0.M2.TJ PD0.M2.SQ = true := by decide +kernel
theorem mtck : mtC 28 PD0.MM.K2g PD0.MM.TS = true := by decide +kernel
end P512S
