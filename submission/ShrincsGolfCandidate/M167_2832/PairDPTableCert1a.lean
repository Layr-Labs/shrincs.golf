import ShrincsGolfCandidate.M167_2832.PairDPTableCert0

/-!
# PairDP Table Certificate 1a (`capK1M`/`minK1M`/`deltaCapK1M` `z = 0..16`, `capK10Diag`, `minK10Diag`)
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPTableCert1a

open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR)
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPTableDataA
open ShrincsGolfCandidate.M167_2832.PairDPTableDataC

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def buildCapK1_z (k1Tbl : List (List (List Nat))) (z : Nat) : List (List (List Nat)) :=
  let m16z := listGet [] m16ExactTbl z
  let k1z := listGet [] k1Tbl z
  (List.range (min z MCAP + 1)).map fun m =>
    let k1zm := listGet [] k1z m
    (List.range (z + 1)).map fun j =>
      let kv := listGetN k1zm j
      (List.range (z - j + 1)).map fun k => capPigeonFast m16z z j k kv

def buildMinK1_z (k1Tbl : List (List (List Nat))) (z : Nat) : List (List (List Nat)) :=
  let m16z := listGet [] m16ExactTbl z
  let k1z := listGet [] k1Tbl z
  (List.range (min z MCAP + 1)).map fun m =>
    let k1zm := listGet [] k1z m
    (List.range (z + 1)).map fun j =>
      let kv := listGetN k1zm j
      let m16j := listGet [] m16z j
      (List.range (z - j + 1)).map fun k => min (listGetN m16j k) kv

def buildCapK1 (k1Tbl : List (List (List Nat))) : List (List (List (List Nat))) :=
  (List.range (Q_PAIR + 1)).map (buildCapK1_z k1Tbl)

def buildMinK1 (k1Tbl : List (List (List Nat))) : List (List (List (List Nat))) :=
  (List.range (Q_PAIR + 1)).map (buildMinK1_z k1Tbl)

def buildCapK1Diag (k1Diag : List (List Nat)) : List (List (List Nat)) :=
  (List.range (Q_PAIR + 1)).map fun z =>
    let m16z := listGet [] m16ExactTbl z
    let k1z := listGet [] k1Diag z
    (List.range (z + 1)).map fun j =>
      let kv := listGetN k1z j
      (List.range (z - j + 1)).map fun k => capPigeonFast m16z z j k kv

def buildMinK1Diag (k1Diag : List (List Nat)) : List (List (List Nat)) :=
  (List.range (Q_PAIR + 1)).map fun z =>
    let m16z := listGet [] m16ExactTbl z
    let k1z := listGet [] k1Diag z
    (List.range (z + 1)).map fun j =>
      let kv := listGetN k1z j
      let m16j := listGet [] m16z j
      (List.range (z - j + 1)).map fun k => min (listGetN m16j k) kv

def addAt : Nat → Nat → List Nat → List Nat
  | _, _, [] => []
  | 0, d, x :: xs => (x + d) :: xs
  | i + 1, d, x :: xs => x :: addAt i d xs

def addSparseDelta (xs : List Nat) : List (Nat × Nat) → List Nat
  | [] => xs
  | (k1, d) :: rest => addSparseDelta (addAt (k1 - 1) d xs) rest

def checkDeltaRow (len : Nat) (capTail m16Tail : List Nat) (sp : List (Nat × Nat)) : Bool :=
  sp.all (fun p => decide (1 ≤ p.1 ∧ p.1 ≤ len)) &&
  (addSparseDelta capTail sp == m16Tail)

def checkDeltaCapK1M_z (z : Nat) : Bool :=
  let m16z := listGet [] m16ExactTbl z
  let capz := listGet [] capK1MLit z
  let delz := listGet [] deltaCapK1MLit z
  (List.range (min z MCAP + 1)).all fun m =>
    let capzm := listGet [] capz m
    let delzm := listGet [] delz m
    (List.range (z + 1)).all fun j =>
      checkDeltaRow (z - j) ((listGet [] capzm j).drop 1)
        ((listGet [] m16z j).drop 1) (listGet [] delzm j)

def checkDeltaCapK1M : Bool :=
  (List.range (Q_PAIR + 1)).all checkDeltaCapK1M_z

def checkCert1_z (z : Nat) : Bool :=
  (listGet [] capK1MLit z == buildCapK1_z k1MLit z) &&
  (listGet [] minK1MLit z == buildMinK1_z k1MLit z) &&
  checkDeltaCapK1M_z z

def checkCert1a : Bool :=
  ((List.range 17).all checkCert1_z) &&
  (capK10DiagLit == buildCapK1Diag k10DiagLit) &&
  (minK10DiagLit == buildMinK1Diag k10DiagLit)

theorem checkCert1a_ok : checkCert1a = true := by decide +kernel

theorem cert1a_z_ok : ((List.range 17).all checkCert1_z) = true := by
  have h := checkCert1a_ok; unfold checkCert1a at h; simp only [Bool.and_eq_true] at h
  exact h.1.1

theorem capK10DiagLit_eq : capK10DiagLit = buildCapK1Diag k10DiagLit := by
  have h := checkCert1a_ok; unfold checkCert1a at h; simp only [Bool.and_eq_true] at h
  exact beq_iff_eq.mp h.1.2

theorem minK10DiagLit_eq : minK10DiagLit = buildMinK1Diag k10DiagLit := by
  have h := checkCert1a_ok; unfold checkCert1a at h; simp only [Bool.and_eq_true] at h
  exact beq_iff_eq.mp h.2

end ShrincsGolfCandidate.M167_2832.PairDPTableCert1a
