import ShrincsGolfCandidate.M167_2832.PairDPTableCert3a

/-!
# PairDP Table Certificate 3b (`sqSM` for `z = 14..17`)
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPTableCert3b

open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR)
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPTableDataA
open ShrincsGolfCandidate.M167_2832.PairDPTableDataB
open ShrincsGolfCandidate.M167_2832.PairDPTableCert3a

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkCert3b : Bool :=
  (List.range' 14 4).all fun z => listGet [] sqSMLit z == buildSqSM_z k2MLit z

theorem checkCert3b_ok : checkCert3b = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.PairDPTableCert3b
