import ShrincsGolfCandidate.Caps2833.Occupancy.Chronology
import ShrincsGolfCandidate.Caps2833.Occupancy.GridPairs
import ShrincsGolfCandidate.Caps2833.Occupancy.PhysicalThin

set_option Elab.async false
namespace F5Caps2833.Occupancy.Tape
open ShrincsGolfCandidate.F5_2871.OccOwner
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
open Classical
variable {I:Type} [Fintype I] (p:Site) (r:Bool) (z:(I→Fields r)×Fields r)

def bandHistory (z:(I→Fields r)×Fields r) := history (fun i=>readField p r (z.1 i))

theorem high_path (h:halfDirect true (bandHistory p r z) (readField p r z.2)) :
 Path.pass (Path.sequence 6 (fun j=>(mark I r true (firstRow j)).row)) (chronologicalState p r z 0)
 (Path.orderedEquiv 6 (fun j=>(mark I r true (firstRow j)).row) (fun j=>(mark I r true (firstRow j)).draw ((byRow I r z).2.1 (firstRow j)))) := by
 apply Path.trajectory_open 6 _ _ (chronologicalState p r z)
 · intro j
   apply (mark I r true (firstRow j)).covered p z
   exact fun k hk=>h _ k j.isLt hk
 · intro j hj
   exact (mark I r true (firstRow j)).shift p z (by change j.val<11;omega) (Or.inr (by change j.val≠5;omega))

theorem low_path (h:halfDirect false (bandHistory p r z) (readField p r z.2)) :
 Path.pass (Path.sequence 6 (fun j=>(mark I r false (lastRow j)).row)) (chronologicalState p r z 6)
 (Path.orderedEquiv 6 (fun j=>(mark I r false (lastRow j)).row) (fun j=>(mark I r false (lastRow j)).draw ((byRow I r z).2.1 (lastRow j)))) := by
 apply Path.trajectory_open 6 _ _ (fun k=>chronologicalState p r z (6+k))
 · intro j
   apply (mark I r false (lastRow j)).covered p z
   exact fun k hk=>h _ k (Nat.le_add_right 6 j.val) hk
 · intro j hj
   exact (mark I r false (lastRow j)).shift p z (by change 6+j.val<11;omega) (Or.inl rfl)

/-- The first lower physical row consumes the freshly exposed row-five edge. Enlarging
its initial matched-owner set leaves all later states of the trajectory unchanged. -/
theorem low_promoted [DecidableEq I] (owners:Path.OwnerState I) (v:Path.Tape (Path.lowRows r))
 (h:Path.pass (Path.lowRows r) owners v) :
 Path.pass (Path.lowRows r) (fun i=>Round.promote owners.2 (owners.1 i),owners.2) v := by
   exact Round.promote_suffix (Replay.oDigits r 6) owners.1 owners.2 v.1.1 v.1.2.1 v.1.2.2.1 v.1.2.2.2
    (fun o t=>Path.pass _ (o,t) v.2) h

#print axioms high_path
#print axioms low_path
#print axioms low_promoted
end
end F5Caps2833.Occupancy.Tape
