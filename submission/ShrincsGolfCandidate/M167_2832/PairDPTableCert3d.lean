import ShrincsGolfCandidate.M167_2832.PairDPTableCert3c

/-!
# PairDP Table Certificate 3d (`sqSM` for `z = 20..21`)
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPTableCert3d

open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR)
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPTableDataA
open ShrincsGolfCandidate.M167_2832.PairDPTableDataB
open ShrincsGolfCandidate.M167_2832.PairDPTableCert3a

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def checkCert3d : Bool :=
  (List.range' 20 2).all fun z => listGet [] sqSMLit z == buildSqSM_z k2MLit z

theorem checkCert3d_ok : checkCert3d = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.PairDPTableCert3d
