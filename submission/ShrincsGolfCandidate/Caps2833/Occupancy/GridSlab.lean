import ShrincsGolfCandidate.Caps2833.Occupancy.Diagonal
import ShrincsGolfCandidate.Caps2833.Occupancy.Diagonal

set_option Elab.async false
namespace F5Caps2833.Occupancy.Grid
open ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
open F5Caps2833.Occupancy.Moments
set_option autoImplicit false
set_option maxHeartbeats 1300000

private theorem enc_append (B a b:Nat) (f:Nat→Nat) :
 enc B (a+b) f=enc B a f + B^a*enc B b (fun k=>f (a+k)) := by
 induction a generalizing f with
 | zero=>simp [enc]
 | succ a ih=>
    rw [Nat.succ_add,enc,ih (fun k=>f (k+1)),enc,pow_succ']
    have shift:(fun k=>f (a+k+1))=(fun k=>f (a+1+k)):=funext (fun k=>congrArg f (by omega))
    rw [shift];ring

private theorem enc_bound (B n:Nat) (pos:0<B) (f:Nat→Nat) (hf:∀i<n,f i<B) : enc B n f<B^n := by
 induction n generalizing f with
 | zero=>simp [enc]
 | succ n ih=>
    rw [enc,pow_succ']
    have hi:=ih (fun k=>f (k+1)) (fun i h=>hf _ (by omega))
    calc f 0+B*enc B n (fun i=>f (i+1)) < B+B*enc B n (fun i=>f (i+1)):=Nat.add_lt_add_right (hf 0 (by omega)) _
         _=B*(enc B n (fun i=>f (i+1))+1):=by ring
         _≤B*B^n:=Nat.mul_le_mul_left _ hi

private theorem enc_group (B m n:Nat) (f:Nat→Nat) :
 enc B (m*n) f=enc (B^m) n (fun z=>enc B m (fun i=>f (m*z+i))) := by
 induction n generalizing f with
 | zero=>simp [enc]
 | succ n h=>
    rw [Nat.mul_succ,Nat.add_comm (m*n) m,enc_append,enc]
    simp only [Nat.mul_zero,Nat.zero_add]
    rw [h];apply congrArg (_+·);apply congrArg (fun x:Nat=>B^m*x);apply enc_congr;intro z _
    apply enc_congr;intro k _;congr 1;ring

/-- Truncating a slab selects the first `keep` packed coefficients, with no
arithmetic approximation. All other complete slabs remain in their original order. -/
theorem slab_slice (b keep drop n:Nat) (f:Nat→Nat) (small:∀i<(keep+drop)*n,f i<2^b)
 (z:Nat) (hz:z<n) :
 slice (b*(keep+drop)) (b*keep) (enc (2^b) ((keep+drop)*n) f) z =
 enc (2^b) keep (fun k=>f ((keep+drop)*z+k)) := by
 let m:=keep+drop
 let piece:=fun i=>enc (2^b) m (fun k=>f (m*i+k))
 have hb(i:Nat)(hi:i<n):piece i<(2^b)^m := by
    apply enc_bound _ _ (Nat.two_pow_pos _)
    intro k hk;apply small
    calc m*i+k < m*i+m:=Nat.add_lt_add_left hk _
         _=m*(i+1):=by ring
         _≤m*n:=Nat.mul_le_mul_left _ hi
 have pos:0<(2^b)^m:=Nat.pow_pos (Nat.two_pow_pos _)
 have part (k:Nat)(hk:k<keep):f (m*z+k)<2^b := by
   apply small
   calc m*z+k < m*z+m:=Nat.add_lt_add_left (by unfold m;omega) _
        _=m*(z+1):=by ring
        _≤m*n:=Nat.mul_le_mul_left _ hz
 have modB: ∀X:Nat,X%((2^b)^keep) = X%((2^b)^m)%((2^b)^keep) := fun X=>
    (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by unfold m;omega))).symm
 unfold slice
 change (enc (2^b) (m*n) f / (2^(b*m))^z) % 2^(b*keep)=_
 rw [Nat.pow_mul,Nat.pow_mul,enc_group,modB]
 rw [enc_slot pos piece hb z hz]
 change enc _ (keep+drop) _ % (2^b)^keep=_
 rw [enc_append,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (enc_bound _ _ (Nat.two_pow_pos _) _ part)]

#print axioms slab_slice
end F5Caps2833.Occupancy.Grid
