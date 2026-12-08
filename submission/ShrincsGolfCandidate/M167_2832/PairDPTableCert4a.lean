import ShrincsGolfCandidate.M167_2832.PairDPKernel
import ShrincsGolfCandidate.M167_2832.PairDPTableDataA
import ShrincsGolfCandidate.M167_2832.PairDPTableDataB

/-!
# PairDP Table Certificate 4a (`wVsDiff0Diag` + `wVsDiffM` for `z = 0..13` via `buildKSplit_z`)
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPTableCert4a

open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR)
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPTableDataA
open ShrincsGolfCandidate.M167_2832.PairDPTableDataB

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def buildKSplit0Diag : List (List (List Nat)) :=
  (List.range (Q_PAIR + 1)).map fun z => listGet [] (buildKSplit_z true z) (min z MCAP)

def checkCert4a : Bool :=
  (wVsDiff0DiagLit == buildKSplit0Diag) &&
  ((List.range 14).all fun z => listGet [] wVsDiffMLit z == buildKSplit_z false z)

theorem checkCert4a_ok : checkCert4a = true := by decide +kernel

theorem wVsDiff0DiagLit_eq : wVsDiff0DiagLit = buildKSplit0Diag := by
  have h := checkCert4a_ok; unfold checkCert4a at h; simp only [Bool.and_eq_true] at h
  exact beq_iff_eq.mp h.1

theorem cert4a_m_ok :
    ((List.range 14).all fun z => listGet [] wVsDiffMLit z == buildKSplit_z false z) = true := by
  have h := checkCert4a_ok; unfold checkCert4a at h; simp only [Bool.and_eq_true] at h
  exact h.2

end ShrincsGolfCandidate.M167_2832.PairDPTableCert4a
