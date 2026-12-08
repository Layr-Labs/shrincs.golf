import ShrincsGolfCandidate.M167_2832.PairDPTableCert3b

/-!
# PairDP Table Certificate 3c (`sqSM` for `z = 18..19`)
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPTableCert3c

open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR)
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPTableDataA
open ShrincsGolfCandidate.M167_2832.PairDPTableDataB
open ShrincsGolfCandidate.M167_2832.PairDPTableCert3a

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkCert3c : Bool :=
  (List.range' 18 2).all fun z => listGet [] sqSMLit z == buildSqSM_z k2MLit z

theorem checkCert3c_ok : checkCert3c = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.PairDPTableCert3c
