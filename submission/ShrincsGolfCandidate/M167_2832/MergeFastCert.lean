import ShrincsGolfCandidate.M167_2832.PairDPTableDataA
import ShrincsGolfCandidate.M167_2832.MergeFastData22
import ShrincsGolfCandidate.M167_2832.MergeData22

/-!
# Kernel check of the same-leaf weights (`MergeFastCert.lean`)

Owner loads below 7: the weights come from the exact merge table `JQ0..JQ27`. Owner load 7: they are those of `w1SameLit`.
-/

namespace ShrincsGolfCandidate.M167_2832.MergeFastCert

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.PairDPLocalData (MCAP PUNIT Q_PAIR)
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.PairDPTableDataA
open ShrincsGolfCandidate.M167_2832.MergeFastData
open ShrincsGolfCandidate.M167_2832.MergeRun

-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

noncomputable def JRL : List (List (List Nat)) := [JQ0, JQ1, JQ2, JQ3, JQ4, JQ5, JQ6, JQ7, JQ8, JQ9, JQ10, JQ11, JQ12, JQ13,
  JQ14, JQ15, JQ16, JQ17, JQ18, JQ19, JQ20, JQ21, JQ22, JQ23, JQ24, JQ25, JQ26, JQ27]

/-- Same as `MergeRun.ix`. -/
def ixF (v o : Nat) : Nat := (v + o) * (v + o + 1) / 2 + v

/-- Same as `MergeRun.JM`. -/
noncomputable def jF (v1 o1 v2 o2 u : Nat) : Nat :=
  (if ixF v1 o1 ≤ ixF v2 o2 then listGetN (listGet [] (listGet [] JRL (ixF v1 o1)) (ixF v2 o2 - ixF v1 o1)) u
    else listGetN (listGet [] (listGet [] JRL (ixF v2 o2)) (ixF v1 o1 - ixF v2 o2)) u) * 2 ^ 160

noncomputable def w1JEntry (z m1 m2 j : Nat) : Nat :=
  let c := z - m1 - m2
  let ch1 := listGet [] choose17Tbl m1
  let ch2 := listGet [] choose17Tbl m2
  let chc := listGet [] choose17Tbl c
  let p15 := listGetN pow15Tbl (z - j)
  (List.range (m1 + 1)).foldl (fun acc1 v1 =>
    (List.range (m2 + 1)).foldl (fun acc2 v2 =>
      if v1 + v2 ≤ j ∧ j ≤ v1 + v2 + c then
        acc2 + listGetN ch1 v1 * listGetN ch2 v2 * listGetN chc (j - v1 - v2) * p15 *
          jF v1 (m1 - v1) v2 (m2 - v2) (c - (j - v1 - v2))
      else acc2) acc1) 0

noncomputable def w1JRow (z m1 m2 : Nat) : List Nat := (List.range (z + 1)).map (w1JEntry z m1 m2)

noncomputable def chkZ (z : Nat) : Bool :=
  (List.range (min z MCAP + 1)).all fun m1 => (List.range (min z MCAP + 1 - m1)).all fun dm =>
    if m1 + dm < MCAP then
      (if m1 + (m1 + dm) ≤ z then listGet [] (listGet [] (listGet [] w1JLit z) m1) dm == w1JRow z m1 (m1 + dm) else true)
    else listGet [] (listGet [] (listGet [] w1JLit z) m1) dm == listGet [] (listGet [] (listGet [] w1SameLit z) m1) dm

theorem chk0 : (List.range' 0 13).all chkZ = true := by decide +kernel
theorem chk1 : (List.range' 13 4).all chkZ = true := by decide +kernel
theorem chk2 : (List.range' 17 2).all chkZ = true := by decide +kernel
theorem chk3 : (List.range' 19 2).all chkZ = true := by decide +kernel
theorem chk4 : chkZ 21 = true := by decide +kernel
theorem chk5 : chkZ 22 = true := by decide +kernel

theorem chkZ_ok {z : Nat} (hz : z ≤ 22) : chkZ z = true := by
  by_cases h0 : z < 13
  · exact List.all_eq_true.mp chk0 z (List.mem_range'_1.mpr (by omega))
  by_cases h1 : z < 17
  · exact List.all_eq_true.mp chk1 z (List.mem_range'_1.mpr (by omega))
  by_cases h2 : z < 19
  · exact List.all_eq_true.mp chk2 z (List.mem_range'_1.mpr (by omega))
  by_cases h3 : z < 21
  · exact List.all_eq_true.mp chk3 z (List.mem_range'_1.mpr (by omega))
  by_cases h4 : z = 21
  · exact h4 ▸ chk4
  · exact (show z = 22 by omega) ▸ chk5

theorem cell_ok {z m1 dm : Nat} (hz : z ≤ 22) (hm1 : m1 ≤ min z MCAP) (hdm : dm ≤ min z MCAP - m1) :
    (if m1 + dm < MCAP then
      (if m1 + (m1 + dm) ≤ z then listGet [] (listGet [] (listGet [] w1JLit z) m1) dm == w1JRow z m1 (m1 + dm) else true)
    else listGet [] (listGet [] (listGet [] w1JLit z) m1) dm == listGet [] (listGet [] (listGet [] w1SameLit z) m1) dm) = true :=
  List.all_eq_true.mp (List.all_eq_true.mp (chkZ_ok hz) m1 (List.mem_range.mpr (by omega))) dm (List.mem_range.mpr (by omega))

theorem rowJ_eq {z m1 dm : Nat} (hz : z ≤ 22) (hm1 : m1 ≤ min z MCAP) (hdm : dm ≤ min z MCAP - m1)
    (h7 : m1 + dm < MCAP) (hs : m1 + (m1 + dm) ≤ z) :
    listGet [] (listGet [] (listGet [] w1JLit z) m1) dm = w1JRow z m1 (m1 + dm) := by
  have h := cell_ok hz hm1 hdm
  rw [if_pos h7, if_pos hs] at h
  exact beq_iff_eq.mp h

theorem row7_eq {z m1 dm : Nat} (hz : z ≤ 22) (hm1 : m1 ≤ min z MCAP) (hdm : dm ≤ min z MCAP - m1) (h7 : ¬ m1 + dm < MCAP) :
    listGet [] (listGet [] (listGet [] w1JLit z) m1) dm = listGet [] (listGet [] (listGet [] w1SameLit z) m1) dm := by
  have h := cell_ok hz hm1 hdm
  rw [if_neg h7] at h
  exact beq_iff_eq.mp h

end ShrincsGolfCandidate.M167_2832.MergeFastCert
