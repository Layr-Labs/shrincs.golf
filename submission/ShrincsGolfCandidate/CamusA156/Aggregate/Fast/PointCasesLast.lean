import ShrincsGolfCandidate.CamusA156.Aggregate.Fast.PointBase
set_option maxHeartbeats 0
set_option maxRecDepth 29900
set_option Elab.async false
noncomputable section
namespace FastPoint.Factors


open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open A156.RowsClosed.WindowSound4 (Hit)
open ShrincsGolfCandidate.M_06c729b1d916a1af.AggregateRing
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5.AggregateBasis
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5.AggregateMoment
open ShrincsGolfCandidate.M_35c8e49272fde6d5
open ShrincsGolfCandidate.M_fbc3a77d81a3cdbe.AggregateOffers
open ShrincsGolfCandidate.M_ac7a6ce3c51b6faf.AggregateRatesBook
open ShrincsGolfCandidate.M_69c5c9e117fe512c.AggregateFlow (force force_eq invoiceQ lineAt k0 k1 peak exactAt)
open ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard
open ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateGuard
open ShrincsGolfCandidate.M_c41ab0cf0b334f31
open ShrincsGolfCandidate.M_9f3983791676cb13

/-- Enumerate the terminal rows in the order of the low bits used by
fastTabGet. The fourteen equalities below check every occupied slot. -/
private def lastPages : Nat → Nat → Nat → Tab Page
  | 0, u, _ =>
    let j := u % 32
    let s := if j < 1 then 0 else if j < 3 then 1 else if j < 6 then 2 else
      if j < 10 then 3 else if j < 15 then 4 else if j < 21 then 5 else 6
    let i := j - s * (s + 1) / 2
    .leaf (original .last (u.testBit 8) i s (u.testBit 7) (u.testBit 6) (u.testBit 5)
      (fun _ => false))
  | k+1, u, stride =>
    .node (lastPages k u (stride*2)) (lastPages k (u+stride) (stride*2))

def tablelast : Tab Page := lastPages 9 0 1

theorem oklastfalse0 :
    inspectAll (original .last) false 0 =
    inspectAll (selected tablelast) false 0 := by rfl
theorem oklastfalse1 :
    inspectAll (original .last) false 1 =
    inspectAll (selected tablelast) false 1 := by rfl
theorem oklastfalse2 :
    inspectAll (original .last) false 2 =
    inspectAll (selected tablelast) false 2 := by rfl
theorem oklastfalse3 :
    inspectAll (original .last) false 3 =
    inspectAll (selected tablelast) false 3 := by rfl
theorem oklastfalse4 :
    inspectAll (original .last) false 4 =
    inspectAll (selected tablelast) false 4 := by rfl
theorem oklastfalse5 :
    inspectAll (original .last) false 5 =
    inspectAll (selected tablelast) false 5 := by rfl
theorem oklastfalse6 :
    inspectAll (original .last) false 6 =
    inspectAll (selected tablelast) false 6 := by rfl
theorem oklasttrue0 :
    inspectAll (original .last) true 0 =
    inspectAll (selected tablelast) true 0 := by rfl
theorem oklasttrue1 :
    inspectAll (original .last) true 1 =
    inspectAll (selected tablelast) true 1 := by rfl
theorem oklasttrue2 :
    inspectAll (original .last) true 2 =
    inspectAll (selected tablelast) true 2 := by rfl
theorem oklasttrue3 :
    inspectAll (original .last) true 3 =
    inspectAll (selected tablelast) true 3 := by rfl
theorem oklasttrue4 :
    inspectAll (original .last) true 4 =
    inspectAll (selected tablelast) true 4 := by rfl
theorem oklasttrue5 :
    inspectAll (original .last) true 5 =
    inspectAll (selected tablelast) true 5 := by rfl
theorem oklasttrue6 :
    inspectAll (original .last) true 6 =
    inspectAll (selected tablelast) true 6 := by rfl
theorem inspectedlast (d : Bool) (s : Nat) (hs : s ≤ 6) :
    inspectAll (original .last) d s =
    inspectAll (selected tablelast) d s := by
  have h : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases d
  · exact oklastfalse0
  · exact oklasttrue0
  · exact oklastfalse1
  · exact oklasttrue1
  · exact oklastfalse2
  · exact oklasttrue2
  · exact oklastfalse3
  · exact oklasttrue3
  · exact oklastfalse4
  · exact oklasttrue4
  · exact oklastfalse5
  · exact oklasttrue5
  · exact oklastfalse6
  · exact oklasttrue6
end FastPoint.Factors
end
