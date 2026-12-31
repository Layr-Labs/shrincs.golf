import ShrincsGolfCandidate.Bgs4.Ext2899.DetFMLazyEager
import ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTailBridge2899
import ShrincsGolf.Parameters
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.AdaptivePoissonDom
  (GTree Kc qb hitL accA fA Smp Ans earlyHitsL P0 νA adaptiveEarlyHitBound_game Qq_le_design mu)
open ShrincsGolfCandidate.Bgs4.Security.WaveD.ShortRAdaptive (bw)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97.DetFM
open scoped ENNReal
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {G Msg D : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype Msg] [DecidableEq Msg]
end ShrincsGolfCandidate.Bgs4.Ext2899.R97
