import ShrincsGolfCandidate.Caps2833.Occupancy.Diagonal
import ShrincsGolfCandidate.Caps2833.Occupancy.Prefix

set_option Elab.async false
namespace F5Caps2833.Occupancy.Prefix
open ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
open F5Caps2833.Occupancy.Moments
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem spike (b n k:Nat) (hk:k<n) :
 enc b n (fun i=>if i=k then 1 else 0)=b^k := by
   induction n generalizing k with
   | zero=>omega
   | succ n ih=>
     cases k with
     | zero=>
       rw [enc];simp only [↓reduceIte,Nat.add_one_ne_zero,ite_false]
       rw [enc_zero];simp
     | succ k=>
       rw [enc];simp only [Nat.zero_ne_add_one,ite_false,Nat.zero_add,Nat.add_left_inj]
       rw [ih k (by omega),pow_succ']

/-- The spatial histogram starts at the physical CDF frequencies. Repeated addresses, if
present in a codebook, accumulate the complete coefficient of that address. -/
theorem sparse {W:Type} [Fintype W] (b n:Nat) (w adr:W→Nat) (inside:∀x,adr x<n) :
 (∑x,w x*b^(adr x))=enc b n (fun i=>∑x,if adr x=i then w x else 0) := by
   calc _=∑x,enc b n (fun i=>w x*(if i=adr x then 1 else 0)) := by
              apply Finset.sum_congr rfl;intro x _
              rw [enc_scale,spike b n (adr x) (inside x)]
        _=enc b n (fun i=>∑x,w x*(if i=adr x then 1 else 0)):=sum_enc b n _
        _=_:=by
          apply enc_congr;intro i _
          apply Finset.sum_congr rfl;intro x _
          by_cases h:adr x=i
          · simp [h]
          · simp [h,Ne.symm h]

theorem prefix_slot (b n m:Nat) (hB:0<b) (line:Nat→Nat→Nat) (coord:Nat→Nat)
 (bound:∀i<n,window (line i) (2*m) (coord i)<b) (i:Nat) (hi:i<n) :
 (enc b n (fun t=>window (line t) m (coord t))+
  enc b n (fun t=>if m≤coord t then window (line t) m (coord t-m) else 0))/b^i%b
  =window (line i) (2*m) (coord i) := by
   rw [←enc_add]
   simp_rw [←doubled]
   exact enc_slot hB _ bound i hi
#print axioms sparse
#print axioms prefix_slot
end F5Caps2833.Occupancy.Prefix
