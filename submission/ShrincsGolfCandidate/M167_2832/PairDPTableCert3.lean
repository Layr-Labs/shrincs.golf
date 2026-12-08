import ShrincsGolfCandidate.M167_2832.PairDPTableCert2

/-!
# PairDP Table Certificate 3 (`sqSM` for `z = 0..15`)
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPTableCert3

open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR)
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPTableDataA

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def buildSqSM_z (z : Nat) : List (List (List Nat)) :=
  buildSqSTbl_z (buildK2AB_z false z)

def checkCert3 : Bool :=
  (List.range 16).all fun z => listGet [] sqSMLit z == buildSqSM_z z

theorem checkCert3_ok : checkCert3 = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.PairDPTableCert3
