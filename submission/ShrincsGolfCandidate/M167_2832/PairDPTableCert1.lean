import ShrincsGolfCandidate.M167_2832.PairDPTableCert0

/-!
# PairDP Table Certificate 1 (`capK1M`, `minK1M`, `capK10Diag`, `minK10Diag`)
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPTableCert1

open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR)
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPTableDataA
open ShrincsGolfCandidate.M167_2832.PairDPTableDataB

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def buildMinK1 (k1Tbl : List (List (List Nat))) : List (List (List (List Nat))) :=
  (List.range (Q_PAIR + 1)).map fun z =>
    let m16z := listGet [] m16ExactTbl z
    let k1z := listGet [] k1Tbl z
    (List.range (min z MCAP + 1)).map fun m =>
      let k1zm := listGet [] k1z m
      (List.range (z + 1)).map fun j =>
        let kv := listGetN k1zm j
        let m16j := listGet [] m16z j
        (List.range (z - j + 1)).map fun k => min (listGetN m16j k) kv

def buildMinK1Diag (k1Diag : List (List Nat)) : List (List (List Nat)) :=
  (List.range (Q_PAIR + 1)).map fun z =>
    let m16z := listGet [] m16ExactTbl z
    let k1z := listGet [] k1Diag z
    (List.range (z + 1)).map fun j =>
      let kv := listGetN k1z j
      let m16j := listGet [] m16z j
      (List.range (z - j + 1)).map fun k => min (listGetN m16j k) kv

def checkCert1 : Bool :=
  (capK1MLit == buildK1ABTbl false) &&
  (minK1MLit == buildMinK1 k1MLit) &&
  (capK10DiagLit == buildK1ABDiag true) &&
  (minK10DiagLit == buildMinK1Diag k10DiagLit)

theorem checkCert1_ok : checkCert1 = true := by decide +kernel

private theorem cert1_conj :
    capK1MLit = buildK1ABTbl false ∧
    minK1MLit = buildMinK1 k1MLit ∧
    capK10DiagLit = buildK1ABDiag true ∧
    minK10DiagLit = buildMinK1Diag k10DiagLit := by
  have h := checkCert1_ok
  unfold checkCert1 at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem capK1MLit_eq : capK1MLit = buildK1ABTbl false := cert1_conj.1
theorem minK1MLit_eq : minK1MLit = buildMinK1 k1MLit := cert1_conj.2.1
theorem capK10DiagLit_eq : capK10DiagLit = buildK1ABDiag true := cert1_conj.2.2.1
theorem minK10DiagLit_eq : minK10DiagLit = buildMinK1Diag k10DiagLit := cert1_conj.2.2.2

end ShrincsGolfCandidate.M167_2832.PairDPTableCert1
