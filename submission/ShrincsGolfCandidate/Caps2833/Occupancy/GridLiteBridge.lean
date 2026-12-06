import ShrincsGolfCandidate.Caps2833.Occupancy.GridLite
import ShrincsGolfCandidate.Caps2833.Occupancy.Kronecker

set_option Elab.async false
namespace F5Caps2833.Occupancy.Grid
set_option autoImplicit false
set_option maxHeartbeats 1300000
/-- The arithmetic-only evaluator used for the 416 concrete checks is definitionally
identical to the two-variable geometric series whose coefficients were proved in Kronecker. -/
theorem lite_pair (p mask d:Nat) (axis:List Nat) (w j stride index old:Nat):
 Lite.pairAt p mask d axis w j stride index old=pairAt p mask d axis w j stride index old := by
 induction axis generalizing w j stride index old with
 | nil=>rfl
 | cons D axes ih=>
   simp only [Lite.pairAt,pairAt,Lite.readPrefix,readPrefix] at *
   apply ih

namespace Lite
open private geometric from ShrincsGolfCandidate.Caps2833.Occupancy.GridLite in
private theorem equal_geom (x:Nat):∀s,geometric x s=Moments.geom x s
 | 0=>rfl
 | n+1=>by rw [geometric,Moments.geom,equal_geom x n]
end Lite
theorem lite_mixed (r:Bool) (j:Nat) (axis:List Nat) (d mask width side p i n:Nat):
 Lite.mixedChunk r j axis d mask width side p i n=mixedChunk r j axis d mask width side p i n := by
 unfold Lite.mixedChunk mixedChunk
 simp_rw [lite_pair,Lite.equal_geom]
#print axioms lite_pair
#print axioms lite_mixed
end F5Caps2833.Occupancy.Grid
