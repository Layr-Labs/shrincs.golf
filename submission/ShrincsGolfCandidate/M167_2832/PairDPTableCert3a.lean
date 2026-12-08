import ShrincsGolfCandidate.M167_2832.PairDPKernel
import ShrincsGolfCandidate.M167_2832.PairDPTableDataA
import ShrincsGolfCandidate.M167_2832.PairDPTableDataB

/-!
# PairDP Table Certificate 3a (`sqSM` for `z = 0..13`)
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPTableCert3a

open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR)
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPTableDataA
open ShrincsGolfCandidate.M167_2832.PairDPTableDataB

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def buildSqSM_z (k2Tbl : List (List (List Nat))) (z : Nat) : List (List (List Nat)) :=
  let m16z := listGet [] m16ExactTbl z
  let k2z := listGet [] k2Tbl z
  (List.range (min z MCAP + 1)).map fun m =>
    let k2zm := listGet [] k2z m
    (List.range (z + 1)).map fun a =>
      let ka := listGetN k2zm a
      (List.range (z - a + 1)).map fun b =>
        min PUNIT (ceilSqrt512 (capPigeonFast m16z z a b ka * PUNIT))

def checkCert3a : Bool :=
  (List.range 14).all fun z => listGet [] sqSMLit z == buildSqSM_z k2MLit z

theorem checkCert3a_ok : checkCert3a = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.PairDPTableCert3a
