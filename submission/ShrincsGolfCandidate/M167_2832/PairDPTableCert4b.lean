import ShrincsGolfCandidate.M167_2832.PairDPKernel
import ShrincsGolfCandidate.M167_2832.PairDPTableDataB

/-!
# PairDP Table Certificate 4b (`wVsDiffM` for `z = 14..17` via `buildKSplit_z`)
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPTableCert4b

open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR)
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPTableDataB

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkCert4b : Bool :=
  (List.range' 14 4).all fun z => listGet [] wVsDiffMLit z == buildKSplit_z false z

theorem checkCert4b_ok : checkCert4b = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.PairDPTableCert4b
