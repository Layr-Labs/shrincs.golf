import ShrincsGolfCandidate.M167_2832.PairDPKernel
import ShrincsGolfCandidate.M167_2832.PairDPTableDataB

/-!
# PairDP Table Certificate 4d (`wVsDiffM` for `z = 20..21` via `buildKSplit_z`)
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPTableCert4d

open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR)
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPTableDataB

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkCert4d : Bool :=
  (List.range' 20 2).all fun z => listGet [] wVsDiffMLit z == buildKSplit_z false z

theorem checkCert4d_ok : checkCert4d = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.PairDPTableCert4d
