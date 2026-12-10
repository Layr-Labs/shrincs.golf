import ShrincsGolfCandidate.M167_2832.PairDPTableDataC

/-!
# PairDP Table Certificate 0 (`choose17Tbl`, `pow*Tbl`, `k1M`, `k2M`, `k10Diag`, `k20Diag`)
-/

namespace ShrincsGolfCandidate.M167_2832.PairDPTableCert0

open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR loc1Arr0 loc1ArrM loc2Arr0 loc2ArrM glCellIdx)
open ShrincsGolfCandidate.M167_2832.OccDP (cdiv)
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPTableDataA

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def splitRowsQOpt : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | r + 1, xs => xs.take (Q_PAIR + 1) :: splitRowsQOpt r (xs.drop (Q_PAIR + 1))

def buildK1Opt (is0 : Bool) : List (List (List Nat)) :=
  let locRows := splitRowsQOpt 28 (if is0 then loc1Arr0.toList else loc1ArrM.toList)
  (List.range (Q_PAIR + 1)).map fun z =>
    let b16z := listGet [] b16ExactTbl z
    let p16z := listGetN pow16Tbl z
    (List.range (min z MCAP + 1)).map fun m =>
      if MCAP ≤ m then b16z
      else
        let zm := z - m
        let chm := listGet [] choose17Tbl m
        let chzm := listGet [] choose17Tbl zm
        (List.range (z + 1)).map fun j =>
          let lo := j - zm
          let hi := min m j
          let p15 := listGetN pow15Tbl (z - j)
          let s := (List.range' lo (hi + 1 - lo)).foldl (fun acc v =>
            let o := m - v
            let u := zm - (j - v)
            let lrow := listGet [] locRows (glCellIdx v o)
            acc + listGetN chm v * listGetN chzm (j - v) * p15 * listGetN lrow u) 0
          min (listGetN b16z j) (cdiv s p16z)

def buildK2Opt (is0 : Bool) : List (List (List Nat)) :=
  let locRows := splitRowsQOpt 28 (if is0 then loc2Arr0.toList else loc2ArrM.toList)
  (List.range (Q_PAIR + 1)).map fun z =>
    let b16z := listGet [] b16ExactTbl z
    let p16z := listGetN pow16Tbl z
    (List.range (min z MCAP + 1)).map fun m =>
      if MCAP ≤ m then b16z
      else
        let zm := z - m
        let chm := listGet [] choose17Tbl m
        let chzm := listGet [] choose17Tbl zm
        (List.range (z + 1)).map fun j =>
          let lo := j - zm
          let hi := min m j
          let p15 := listGetN pow15Tbl (z - j)
          let s := (List.range' lo (hi + 1 - lo)).foldl (fun acc v =>
            let o := m - v
            let u := zm - (j - v)
            let lrow := listGet [] locRows (glCellIdx v o)
            acc + listGetN chm v * listGetN chzm (j - v) * p15 * listGetN lrow u) 0
          min (listGetN b16z j) (cdiv s p16z)

def diagOfK (tbl : List (List (List Nat))) : List (List Nat) :=
  (List.range (Q_PAIR + 1)).map fun z => listGet [] (listGet [] tbl z) (min z MCAP)

def checkCert0 : Bool :=
  ((List.range (Q_PAIR + 1)).all fun n =>
    (List.range (n + 1)).all fun k => decide (listGetN (listGet [] choose17Tbl n) k = n.choose k)) &&
  ((List.range (Q_PAIR + 1)).all fun k => decide (listGetN pow15Tbl k = 15 ^ k)) &&
  ((List.range (Q_PAIR + 1)).all fun k => decide (listGetN pow14Tbl k = 14 ^ k)) &&
  ((List.range (Q_PAIR + 1)).all fun k => decide (listGetN pow16Tbl k = 16 ^ k)) &&
  (k1MLit == buildK1Opt false) &&
  (k2MLit == buildK2Opt false) &&
  (k10DiagLit == diagOfK (buildK1Opt true)) &&
  (k20DiagLit == diagOfK (buildK2Opt true))

theorem checkCert0_ok : checkCert0 = true := by decide +kernel

theorem choose17Tbl_get {n k : Nat} (hn : n ≤ Q_PAIR) (hk : k ≤ n) :
    listGetN (listGet [] choose17Tbl n) k = n.choose k := by
  have h := checkCert0_ok; unfold checkCert0 at h; simp only [Bool.and_eq_true] at h
  have h1 := List.all_eq_true.mp h.1.1.1.1.1.1.1 n (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp h1 k (List.mem_range.mpr (by omega)))

theorem pow15Tbl_get {k : Nat} (hk : k ≤ Q_PAIR) : listGetN pow15Tbl k = 15 ^ k := by
  have h := checkCert0_ok; unfold checkCert0 at h; simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true (List.all_eq_true.mp h.1.1.1.1.1.1.2 k (List.mem_range.mpr (by omega)))

theorem pow14Tbl_get {k : Nat} (hk : k ≤ Q_PAIR) : listGetN pow14Tbl k = 14 ^ k := by
  have h := checkCert0_ok; unfold checkCert0 at h; simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true (List.all_eq_true.mp h.1.1.1.1.1.2 k (List.mem_range.mpr (by omega)))

theorem pow16Tbl_get {k : Nat} (hk : k ≤ Q_PAIR) : listGetN pow16Tbl k = 16 ^ k := by
  have h := checkCert0_ok; unfold checkCert0 at h; simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true (List.all_eq_true.mp h.1.1.1.1.2 k (List.mem_range.mpr (by omega)))

theorem k1MLit_eq : k1MLit = buildK1Opt false := by
  have h := checkCert0_ok; unfold checkCert0 at h; simp only [Bool.and_eq_true] at h
  exact beq_iff_eq.mp h.1.1.1.2

theorem k2MLit_eq : k2MLit = buildK2Opt false := by
  have h := checkCert0_ok; unfold checkCert0 at h; simp only [Bool.and_eq_true] at h
  exact beq_iff_eq.mp h.1.1.2

theorem k10DiagLit_eq : k10DiagLit = diagOfK (buildK1Opt true) := by
  have h := checkCert0_ok; unfold checkCert0 at h; simp only [Bool.and_eq_true] at h
  exact beq_iff_eq.mp h.1.2

theorem k20DiagLit_eq : k20DiagLit = diagOfK (buildK2Opt true) := by
  have h := checkCert0_ok; unfold checkCert0 at h; simp only [Bool.and_eq_true] at h
  exact beq_iff_eq.mp h.2

end ShrincsGolfCandidate.M167_2832.PairDPTableCert0
