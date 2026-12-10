import ShrincsGolfCandidate.M167_2832.PairDPTableCert1b

/-!
# PairDP Table Certificate 2a (`sqLoc`, `w1Same` for `z = 0..16`)
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPTableCert2a

open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR loc2ArrM glCellIdx)
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPTableDataA
open ShrincsGolfCandidate.M167_2832.PairDPTableCert0

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def buildSqLocOpt : List (List (List Nat)) :=
  let locRows := splitRowsQOpt 28 loc2ArrM.toList
  (List.range 7).map fun v =>
    (List.range (7 - v)).map fun o =>
      let lrow := listGet [] locRows (glCellIdx v o)
      lrow.map fun x => min PUNIT (ceilSqrt512 (x * PUNIT))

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

def buildW1Same_z (sqLoc : List (List (List Nat))) (z : Nat) : List (List (List Nat)) :=
  (List.range (min z MCAP + 1)).map fun m1 =>
    (List.range (min z MCAP + 1 - m1)).map fun dm =>
      let m2 := m1 + dm
      if m1 + m2 ≤ z then
        (List.range (z + 1)).map fun j => w1SameEntry sqLoc z m1 m2 j
      else []

def buildW1Same (sqLoc : List (List (List Nat))) : List (List (List (List Nat))) :=
  (List.range (Q_PAIR + 1)).map (buildW1Same_z sqLoc)

def checkCert2a : Bool :=
  (sqLocLit == buildSqLocOpt) &&
  ((List.range 17).all fun z => listGet [] w1SameLit z == buildW1Same_z sqLocLit z)

theorem checkCert2a_ok : checkCert2a = true := by decide +kernel

theorem sqLocLit_eq : sqLocLit = buildSqLocOpt := by
  have h := checkCert2a_ok; unfold checkCert2a at h; simp only [Bool.and_eq_true] at h
  exact beq_iff_eq.mp h.1

theorem cert2a_w1_ok :
    ((List.range 17).all fun z => listGet [] w1SameLit z == buildW1Same_z sqLocLit z) = true := by
  have h := checkCert2a_ok; unfold checkCert2a at h; simp only [Bool.and_eq_true] at h
  exact h.2

end ShrincsGolfCandidate.M167_2832.PairDPTableCert2a
