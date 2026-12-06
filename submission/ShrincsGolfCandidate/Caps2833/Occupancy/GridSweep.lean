import ShrincsGolfCandidate.Caps2833.Occupancy.GridSlab
import ShrincsGolfCandidate.Caps2833.Occupancy.Spatial

set_option Elab.async false
namespace F5Caps2833.Occupancy.Grid
open ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
set_option autoImplicit false
set_option maxHeartbeats 1300000

open private enc_append enc_group from ShrincsGolfCandidate.Caps2833.Occupancy.GridSlab in
private theorem shift_groups (B gap keep n:Nat) (f:Nat→Nat) :
  B^gap*enc (B^(gap+keep)) n (fun z=>enc B keep (fun k=>f ((gap+keep)*z+k))) =
  enc B ((gap+keep)*n) (fun i=>if gap≤ i%(gap+keep) then f (i-gap) else 0) := by
   let m:=gap+keep
   rw [enc_group,←enc_scale]
   apply enc_congr; intro z hz
   change _=enc B (gap+keep) (fun i=>if gap≤(m*z+i)%m then f (m*z+i-gap) else 0)
   rw [enc_append]
   have left : enc B gap (fun i=>if gap≤(m*z+i)%m then f (m*z+i-gap) else 0)=0 := by
      apply Eq.trans _ (enc_zero gap B)
      apply enc_congr;intro i hi
      have small:i<m:=by unfold m;omega
      rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt small,if_neg (by omega)]
   rw [left,Nat.zero_add]
   apply congrArg (fun x:Nat=>B^gap*x)
   apply enc_congr;intro i hi
   have x:gap+i<m:=by unfold m;omega
   rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt x,if_pos (by omega)]
   apply congrArg f;change m*z+i=m*z+(gap+i)-gap;omega

/-- Each packed shift is precisely the clipped shift of its own coordinate.
The input coefficient bound is the only carry assumption. -/
theorem stage_flat (b D h n:Nat) (hb:0<b) (hD:0<D) (hh:h≤D)
 (f:Nat→Nat) (small:∀i<b*D*n,f i<2^17) :
 stage (b*D*n) (enc (2^17) (b*D*n) f) (b,D,h) =
 enc (2^17) (b*D*n) (fun i=>f i + if b*h≤ i%(b*D) then f (i-b*h) else 0) := by
   let keep:=b*(D-h)
   let gap:=b*h
   have M:gap+keep=b*D:=by unfold gap keep;rw [←Nat.mul_add,show h+(D-h)=D by omega]
   have K:keep+gap=b*D:=by rw [Nat.add_comm,M]
   have hb1:17*b*D=17*(b*D):=by ac_rfl
   have hb2:17*b*(D-h)=17*keep:=by unfold keep;ac_rfl
   have hb3:17*b*h=17*gap:=by unfold gap;ac_rfl
   rw [stage_chunks b D h n _ hb hD hh,enc_add]
   apply congrArg (_+·)
   rw [Nat.shiftLeft_eq,hb1,hb2,hb3,Nat.pow_mul 2 17 (b*D),Nat.pow_mul 2 17 gap,Nat.mul_comm]
   have part (z:Nat) (hz:z<n):
     slice (17*(b*D)) (17*keep) (enc (2^17) (b*D*n) f) z=
        enc (2^17) keep (fun i=>f (b*D*z+i)) := by
      rw [←K]
      exact slab_slice 17 keep gap n f (K ▸ small) z hz
   have E:=enc_congr (B:=(2^17)^(b*D)) (fun z hz=>part z hz)
   rw [E,←M]
   exact shift_groups (2^17) gap keep n f
#print axioms stage_flat
end F5Caps2833.Occupancy.Grid
