import ShrincsGolfCandidate.Caps2833.Occupancy.FastCell0J0
import ShrincsGolfCandidate.Caps2833.Occupancy.FastCell0J1
import ShrincsGolfCandidate.Caps2833.Occupancy.FastCell0J2
import ShrincsGolfCandidate.Caps2833.Occupancy.FastCell0J3
import ShrincsGolfCandidate.Caps2833.Occupancy.FastCell0J4
import ShrincsGolfCandidate.Caps2833.Occupancy.FastCell0J5
import ShrincsGolfCandidate.Caps2833.Occupancy.FastCell0J6
import ShrincsGolfCandidate.Caps2833.Occupancy.FastCell0J7
import ShrincsGolfCandidate.Caps2833.Occupancy.FastCell0J8
import ShrincsGolfCandidate.Caps2833.Occupancy.FastCell0J9
import ShrincsGolfCandidate.Caps2833.Occupancy.FastCell0J10
import ShrincsGolfCandidate.Caps2833.Occupancy.FastCell0J11
import ShrincsGolfCandidate.Caps2833.Occupancy.FastCell1J0
import ShrincsGolfCandidate.Caps2833.Occupancy.FastCell1J1
import ShrincsGolfCandidate.Caps2833.Occupancy.FastCell1J2
import ShrincsGolfCandidate.Caps2833.Occupancy.FastCell1J3
import ShrincsGolfCandidate.Caps2833.Occupancy.FastCell1J4
import ShrincsGolfCandidate.Caps2833.Occupancy.FastCell1J5
import ShrincsGolfCandidate.Caps2833.Occupancy.FastCell1J6
import ShrincsGolfCandidate.Caps2833.Occupancy.FastCell1J7
import ShrincsGolfCandidate.Caps2833.Occupancy.FastCell1J8
import ShrincsGolfCandidate.Caps2833.Occupancy.FastCell1J9
import ShrincsGolfCandidate.Caps2833.Occupancy.FastCell1J10
import ShrincsGolfCandidate.Caps2833.Occupancy.FastCell1J11

set_option Elab.async false
namespace F5Caps2833.Occupancy.FastLoc
set_option autoImplicit false
set_option maxHeartbeats 1500000
theorem packed_sound (r:Bool) (j h:Nat):packed r j h=((Replay.row r j)[h]?).getD 0:=by
  by_cases hj:j<12
  · cases r
    · interval_cases j <;> first | exact FastCell0J0.all h | exact FastCell0J1.all h | exact FastCell0J2.all h | exact FastCell0J3.all h | exact FastCell0J4.all h | exact FastCell0J5.all h | exact FastCell0J6.all h | exact FastCell0J7.all h | exact FastCell0J8.all h | exact FastCell0J9.all h | exact FastCell0J10.all h | exact FastCell0J11.all h
    · interval_cases j <;> first | exact FastCell1J0.all h | exact FastCell1J1.all h | exact FastCell1J2.all h | exact FastCell1J3.all h | exact FastCell1J4.all h | exact FastCell1J5.all h | exact FastCell1J6.all h | exact FastCell1J7.all h | exact FastCell1J8.all h | exact FastCell1J9.all h | exact FastCell1J10.all h | exact FastCell1J11.all h
  · obtain ⟨x,rfl⟩:∃ x,j=x+12:=⟨j-12,by omega⟩
    have arr:Replay.row r (x+12)=#[]:=by cases r <;> rfl
    have z:packed r (x+12) h=0:=by cases r <;> rfl
    simp [arr,z]
theorem entry_sound (r:Bool) (j i:Nat) : entry r j i = Replay.get (Replay.row r j) i := by
   rw [entry_packed,packed_sound];rfl
end F5Caps2833.Occupancy.FastLoc
namespace F5Caps2833.Occupancy.FastTable
theorem ordinary (r:Bool) (j:Nat):gl r j = Replay.gl (Replay.row r j):=by
  funext v o u;simp only [gl,Replay.gl,FastLoc.entry_sound]
theorem guarded (r:Bool) (j:Nat):gu r j = Replay.gu (Replay.row r j):=by
  funext m v;simp only [gu,Replay.gu,FastLoc.entry_sound]
theorem levels (r:Bool) (q offset:Nat) (seed:ShrincsGolfCandidate.F5_2871.OccNumeric.Mat):reg5 r q offset seed=Replay.reg5 r q offset seed:=by
  simp only [reg5,Replay.reg5,ordinary]
theorem invoice_sound (r:Bool) (q:Nat) : invoice3 r q=Replay.invoice3 r q:=by
  simp only [invoice3,low,mid,high,Replay.invoice3,Replay.low,Replay.mid,Replay.high,levels,guarded,initialValue,Replay.initialValue]
#print axioms invoice_sound
end F5Caps2833.Occupancy.FastTable
