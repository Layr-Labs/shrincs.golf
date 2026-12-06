import ShrincsGolfCandidate.F5_2871.OccNumeric
import ShrincsGolfCandidate.Caps2833.Occupancy.Filter

set_option Elab.async false

section
namespace F5Caps2833.Occupancy.Replay
open ShrincsGolfCandidate.F5_2871.OccNumeric
set_option autoImplicit false
set_option maxHeartbeats 1300000
private theorem round_unit (x:Nat):round2 (unit*x)=round x := by
   change (unit*x+unit*unit-1)/(unit*unit)=(x+unit-1)/unit
   rw [←Nat.div_div_eq_div_mul]
   have eq:unit*x+unit*unit-1=(unit-1)+unit*(x+unit-1) := by
      unfold unit;omega
   rw [eq,Nat.add_mul_div_left _ _ (by decide : 0<unit),Nat.div_eq_of_lt (by decide : unit-1<unit),Nat.zero_add]

private theorem entry (q z m:Nat) (hz:z≤q) (hm:m≤z) :
 read (bins 1 q) z m=if m=z then unit else 0 := by
  change ((tab (q+1) (fun z=>tab (z+1) (bin 1 z))).getD z #[]).getD m 0=_
  rw [tab_get _ _ _ (Nat.lt_succ_of_le hz),tab_get _ _ _ (Nat.lt_succ_of_le hm)]
  rw [bin,if_neg (by omega),chooseFast_eq]
  by_cases eq:m=z
  · subst m;simp [ceilDiv]
  · have nz:z-m≠0:=by omega
    simp [ceilDiv,eq,zero_pow nz]

/-- Initializing all matched-recent owners to the target uses exactly the packed
one-bin diagonal in the independently emitted lower-half invoice. -/
theorem initial_diagonal (q:Nat) (p a:Mat) :
 initial q p (bins 1 q) a=round (sum (q+1) (fun z=>read p q z*read a z z)) := by
  unfold initial
  rw [←round_unit]
  apply congrArg round2
  rw [sum_eq,sum_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro z hz
  have zq:z≤q:=by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hz
  rw [sum_eq,Finset.sum_eq_single z]
  · rw [entry q z z zq (Nat.le_refl _),if_pos rfl];ac_rfl
  · intro j hj ne
    have jz:j≤z:=by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj
    simp only [entry q z j zq jz,if_neg ne,Nat.mul_zero,Nat.zero_mul]
  · simp
#print axioms initial_diagonal
end F5Caps2833.Occupancy.Replay
end

section
namespace F5Caps2833.Occupancy.Grid
open ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem low_shift (x k:Nat):(x<<<k)%2^k=0 := by simp [Nat.shiftLeft_eq]
private theorem high_shift (x k:Nat):(x<<<k)/2^k=x := by simp [Nat.shiftLeft_eq]
private theorem and_shift (x y k:Nat): (x<<<k) &&& (y<<<k)=(x &&& y)<<<k := by
  calc _ = (((x<<<k) &&& (y<<<k))%2^k +2^k*(((x<<<k) &&& (y<<<k))/2^k)) :=
             (Nat.mod_add_div _ _).symm
       _ = _ := by rw [Nat.and_mod_two_pow,Nat.and_div_two_pow,low_shift,low_shift,high_shift,high_shift];simp [Nat.shiftLeft_eq,Nat.mul_comm]

/-- The mask in the physical prefix-grid recurrence removes exactly the overflowing
part of each independent line. A complete slab carries its own lower-bit slice. -/
theorem stage_chunks (b D h n x:Nat) (hb:0<b) (hD:0<D) (hh:h≤D) :
 stage (b*D*n) x (b,D,h) = x +
  (enc (2^(17*b*D)) n (slice (17*b*D) (17*b*(D-h)) x) <<< (17*b*h)) := by
  let s:=17*b*D
  let w:=17*b*(D-h)
  let c:=17*b*h
  have ss:0<s:=Nat.mul_pos (Nat.mul_pos (by decide) hb) hD
  have ws:w≤s:=Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have i:17*(b*D*n)=s*n:=by unfold s;ac_rfl
  have m: ((2^w-1)<<<c)*((2^(17*(b*D*n))-1)/(2^s-1))=mask s w n <<< c := by
     rw [quickMask_eq _ _ _ ss,i]
     simp only [quickMask,Nat.shiftLeft_eq,Nat.one_mul];ac_rfl
  change x+((x<<<c) &&& (((2^w-1)<<<c)*((2^(17*(b*D*n))-1)/(2^s-1))))=_
  rw [m,and_shift,←read_mask s w n x ws]

#print axioms stage_chunks
end F5Caps2833.Occupancy.Grid
end

section
namespace F5Caps2833.Occupancy.Moments
open ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
abbrev base288 : Nat := 2^288
theorem sum_enc {W:Type} [Fintype W] (B:Nat) :
 ∀(n:Nat) (f:W→Nat→Nat), (∑ w,enc B n (f w))=enc B n (fun i=>∑ w,f w i)
 | 0,_=>by simp [enc]
 | n+1,f=>by simp only [enc,Finset.sum_add_distrib,←Finset.mul_sum,sum_enc B n]
theorem enc_slot {B n:Nat} (hB:0<B) (f:Nat→Nat) (hf:∀i<n,f i<B) :
 ∀ i, i<n→enc B n f/B^i%B=f i := by
   induction n generalizing f with
   | zero=>omega
   | succ n ih=>
     intro i hi
     cases i with
     | zero=>simp only [enc,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf 0 (by omega))]
     | succ i=>
       rw [pow_succ',←Nat.div_div_eq_div_mul,enc,Nat.add_mul_div_left _ _ hB,Nat.div_eq_of_lt (hf 0 (by omega)),Nat.zero_add]
       exact ih (fun i=>f (i+1)) (fun k hk=>hf _ (by omega)) i (by omega)

def moment {W:Type} [Fintype W] (w a b:W→Nat) (v o:Nat) := ∑ x,w x*(a x^v*b x^o)
theorem moment_bound {W:Type} [Fintype W] (w a b:W→Nat) (hw:(∑ x,w x)≤65536)
 (ha:∀x,a x≤2^20) (hb:∀x,b x≤2^20) (v o:Nat) (h:v+o≤12) :
 moment w a b v o < base288 := by
   unfold moment
   calc _ ≤ ∑ x,w x*((2^20)^v*(2^20)^o) := by
             apply Finset.sum_le_sum;intro x _
             exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left (ha x) v) (Nat.pow_le_pow_left (hb x) o))
        _=(∑ x,w x)*(2^20)^(v+o):=by rw [pow_add,Finset.sum_mul]
        _ ≤65536*(2^20)^12:=Nat.mul_le_mul hw (Nat.pow_le_pow_right (by decide) h)
        _ <base288:=by decide +kernel

/-- All 66 ordinary or 78 guarded moments from one vector equality. Multiplication and
addition take place over unbounded natural numbers and the digit bound excludes any carry. -/
theorem vector_moments {W:Type} [Fintype W] (w a b:W→Nat) (v o:Nat→Nat) (n:Nat)
 (hw:(∑ x,w x)≤65536) (ha:∀x,a x≤2^20) (hb:∀x,b x≤2^20) (deg:∀i<n,v i+o i≤12)
 (i:Nat) (hi:i<n) :
 (∑ x,w x*enc base288 n (fun j=>a x^(v j)*b x^(o j)))/base288^i%base288 =
 moment w a b (v i) (o i) := by
   simp_rw [←enc_scale]
   rw [sum_enc]
   exact enc_slot (by decide) _ (fun j hj=>moment_bound w a b hw ha hb _ _ (deg j hj)) _ hi
#print axioms vector_moments
end F5Caps2833.Occupancy.Moments
end
