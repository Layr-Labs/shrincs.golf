import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Arithmetic

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Verify.Carry
open WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 150000
/-- The nonzero digest is decremented as a 128-bit little-endian integer. -/
theorem sub_one (a b : U64) (positive:0<pairNat a b) :
    pairNat (a+0xffffffffffffffff#64) (b-(if a==0#64 then 1#64 else 0#64))=pairNat a b-1 := by
  have low (x:U64):x+0xffffffffffffffff#64=x-1#64:=by
    rw [BitVec.sub_eq_add_neg];rfl
  have carry (x:U64):borrow x 1#64=(if x==0#64 then 1#64 else 0#64):=by
    by_cases h:x=0#64
    · subst x;rfl
    · have nz:x.toNat≠0:=fun e=>h (BitVec.eq_of_toNat_eq e)
      have positive:0<x.toNat:=by omega
      have lo:¬x.toNat<(1#64).toNat:=by change ¬x.toNat<1;omega
      rw [borrow,if_neg lo,if_neg (fun e=>h (eq_of_beq e))];rfl
  have pred : pairNat 1#64 0#64≤pairNat a b:=positive
  have general:=pair_sub a b 1#64 0#64 pred
  have high:b-0#64-borrow a 1#64=b-(if a==0#64 then 1#64 else 0#64):=by rw [BitVec.sub_zero,carry]
  have q:pairNat (a-1#64) (b-0#64-borrow a 1#64)=pairNat (a+0xffffffffffffffff#64) (b-(if a==0#64 then 1#64 else 0#64)):=by
    rw [low a,high]
  exact q.symm.trans general

#print axioms sub_one
end ShrincsGolfCandidate.Caps2833.Verify.Carry
