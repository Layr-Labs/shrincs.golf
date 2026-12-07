import ShrincsGolfCandidate.M167_2832.PairDPTableCert1

/-!
# PairDP Table Certificate 2 (`sqLoc`, `w1Same`, `sqS0Diag`, `wVsDiff0Diag`)
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPTableCert2

open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR)
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPTableDataA

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def w1SameEntry (sqLoc : List (List (List Nat))) (z m1 m2 j : Nat) : Nat :=
  let c := z - m1 - m2
  let ch1 := listGet [] choose17Tbl m1
  let ch2 := listGet [] choose17Tbl m2
  let chc := listGet [] choose17Tbl c
  let p15 := listGetN pow15Tbl (z - j)
  (List.range (m1 + 1)).foldl (fun acc1 v1 =>
    let c1 := listGetN ch1 v1
    let sq1Row := if m1 = MCAP then [] else listGet [] (listGet [] sqLoc v1) (m1 - v1)
    (List.range (m2 + 1)).foldl (fun acc2 v2 =>
      if v1 + v2 ≤ j ∧ j ≤ v1 + v2 + c then
        let jc := j - v1 - v2
        let sq1 := if m1 = MCAP then PUNIT else listGetN sq1Row ((m2 - v2) + (c - jc))
        let sq2 := if m2 = MCAP then PUNIT else listGetN (listGet [] (listGet [] sqLoc v2) (m2 - v2)) ((m1 - v1) + (c - jc))
        let coef := c1 * listGetN ch2 v2 * listGetN chc jc * p15
        acc2 + coef * pRnd1 (sq1 * sq2)
      else acc2) acc1) 0

def buildW1Same (sqLoc : List (List (List Nat))) : List (List (List (List Nat))) :=
  (List.range (Q_PAIR + 1)).map fun z =>
    (List.range (min z MCAP + 1)).map fun m1 =>
      (List.range (min z MCAP + 1 - m1)).map fun dm =>
        let m2 := m1 + dm
        if m1 + m2 ≤ z then
          (List.range (z + 1)).map fun j => w1SameEntry sqLoc z m1 m2 j
        else []

def buildSqS0Diag (k20Diag : List (List Nat)) : List (List (List Nat)) :=
  (List.range (Q_PAIR + 1)).map fun z =>
    let m16z := listGet [] m16ExactTbl z
    let k2zm := listGet [] k20Diag z
    (List.range (z + 1)).map fun a =>
      let ka := listGetN k2zm a
      (List.range (z - a + 1)).map fun b =>
        min PUNIT (ceilSqrt512 (capPigeonFast m16z z a b ka * PUNIT))

def buildWVsDiffRow (z : Nat) (sqSzm : List (List Nat)) : List (List Nat) :=
  (List.range (z + 1)).map fun a =>
    let sqA := listGet [] sqSzm a
    (List.range (z - a + 1)).map fun b =>
      pRnd1 (listGetN sqA b * listGetN (listGet [] sqSzm b) a)

def buildWVsDiff0Diag (sqS0D : List (List (List Nat))) : List (List (List Nat)) :=
  (List.range (Q_PAIR + 1)).map fun z => buildWVsDiffRow z (listGet [] sqS0D z)

def checkCert2 : Bool :=
  (sqLocLit == buildSqLocM2Tbl) &&
  (w1SameLit == buildW1Same sqLocLit) &&
  (sqS0DiagLit == buildSqS0Diag k20DiagLit) &&
  (wVsDiff0DiagLit == buildWVsDiff0Diag sqS0DiagLit)

theorem checkCert2_ok : checkCert2 = true := by decide +kernel

private theorem cert2_conj :
    sqLocLit = buildSqLocM2Tbl ∧
    w1SameLit = buildW1Same sqLocLit ∧
    sqS0DiagLit = buildSqS0Diag k20DiagLit ∧
    wVsDiff0DiagLit = buildWVsDiff0Diag sqS0DiagLit := by
  have h := checkCert2_ok
  unfold checkCert2 at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem sqLocLit_eq : sqLocLit = buildSqLocM2Tbl := cert2_conj.1
theorem w1SameLit_eq : w1SameLit = buildW1Same sqLocLit := cert2_conj.2.1
theorem sqS0DiagLit_eq : sqS0DiagLit = buildSqS0Diag k20DiagLit := cert2_conj.2.2.1
theorem wVsDiff0DiagLit_eq : wVsDiff0DiagLit = buildWVsDiff0Diag sqS0DiagLit := cert2_conj.2.2.2

end ShrincsGolfCandidate.M167_2832.PairDPTableCert2
