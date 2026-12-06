import ShrincsGolfCandidate.Caps2833.Semantics.OracleSites
import ShrincsGolfCandidate.Caps2833.Signer.PoolGeometry
import ShrincsGolfCandidate.Caps2833.Forest.Decode

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833.Signer.PrivateSites
open ShrincsGolf F5Caps2833 OracleSites FrameSites Frames
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def seed (sk : SecretKey) : Key := ⟨sk.toNat%2^128,Nat.mod_lt _ (by decide)⟩

/-- Uniform framing lemma for every top or active lower packet word. -/
theorem query_eq (sk : SecretKey) (x : Point) (tag l tree idx : Nat)
    (fields : words (cell x)=(tag+256*l+4096*idx,tree)) :
    query (seed sk) x=Logical.privateQuery sk tag l tree idx := by
  have limits:=word_bounds x
  rw [fields] at limits
  simp only [OracleSites.query,OracleSites.payload,fields,Logical.privateQuery,seed,Nat.mod_eq_of_lt limits.1,
    Nat.mod_eq_of_lt limits.2]

theorem wots_lower (sk : SecretKey) (a : Active) (l : Fin 3) (kind : a.val.1=l.castLE (by decide))
    (j : Fin 258) : query (seed sk) (.inl (a,j))=
      Logical.privateQuery sk 45 l a.val.2.1 (258*a.val.2.2+j.val) := by
  apply query_eq
  change (code a.val.1+4096*(258*a.val.2.2+j.val),a.val.2.1)=_
  rw [kind]
  fin_cases l <;> rfl

theorem wots_top (sk : SecretKey) (t : TopSegment) :
    query (seed sk) (.inr t)=Logical.privateQuery sk 45 3 0 (topBlocks t).val :=
  query_eq sk _ _ _ _ _ rfl

theorem guard_frame (sk : SecretKey) (pos row idx : Nat) :
    Forest.privateQuery sk pos row idx=Logical.privateQuery sk 46 row pos idx := by
  unfold Forest.privateQuery Forest.frame Logical.privateQuery
  apply congrArg (fun x : BitVec 512=>(⟨0,x⟩:Query))
  apply congrArg (BitVec.ofNat 512)
  simp only [Forest.word64,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  norm_num
  omega

theorem guard_lower (sk : SecretKey) (a : Active) (row : Nat) (kind :
    (a.val.1=3 ∧ row=5) ∨ (a.val.1=4 ∧ row=11)) (j : Fin 258) :
    query (seed sk) (.inl (a,j))=Forest.privateQuery sk a.val.2.1 row (258*a.val.2.2+j.val) := by
  rw [guard_frame]
  apply query_eq
  change (code a.val.1+4096*(258*a.val.2.2+j.val),a.val.2.1)=_
  rcases kind with ⟨k,rfl⟩|⟨k,rfl⟩ <;> rw [k] <;> rfl

#print axioms wots_lower
#print axioms wots_top
#print axioms guard_lower
end ShrincsGolfCandidate.Caps2833.Signer.PrivateSites
