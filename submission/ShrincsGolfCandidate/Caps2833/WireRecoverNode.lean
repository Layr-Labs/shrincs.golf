import ShrincsGolfCandidate.Caps2833.WireChecks

set_option Elab.async false
namespace F5Caps2833.Wire
open Radix
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option exponentiation.threshold 24000
set_option maxRecDepth 8192
attribute [local irreducible] pack digit Simplex.decode4

theorem node_low (r : Bool) (p : Nat→Nat) (i : Fin 172) :
    (assemble r p).nodes i%nodeBase=digit (fun _=>nodeBase) (p 0) i.val :=
  join_mod _ _ _ (digit_lt (fun _=>nodeBase) (p 0) i.val (by decide))

theorem node_extra (r : Bool) (p : Nat→Nat) (i : Fin 172) (small : i.val<136) :
    (assemble r p).nodes i/nodeBase%2=digit (fun _=>2) (p 3) i.val := by
  change (_+nodeBase*(if i.val<136 then _ else _))/nodeBase%2=_
  rw [if_pos small,join_div _ _ _ (digit_lt (fun _=>nodeBase) (p 0) i.val (by decide)),
    join_mod _ _ _ (digit_lt (fun _=>2) (p 3) i.val (by decide))]

theorem high_out (r : Bool) (p : Nat→Nat) (hp : smalls p) (j : Nat) (hj : j<173) :
    hi (assemble r p) j=getHigh r p j := by
  cases j with
  | zero =>
    exact join2_div _ _ _ _ (hp 2 (by decide)) (hp 4 (by decide))
  | succ i =>
    have hi' : i<172 := by omega
    simp only [hi,atN,dif_pos hi']
    let z : Fin 172 := ⟨i,hi'⟩
    change (_+nodeBase*(if i<136 then _ else _))/(nodeFactor i*nodeBase)=_
    by_cases small : i<136
    · rw [if_pos small,nodeFactor,if_pos small]
      exact join2_div _ _ _ _ (digit_lt (fun _=>nodeBase) (p 0) i (by decide))
        (digit_lt (fun _=>2) (p 3) i (by decide))
    · rw [if_neg small,nodeFactor,if_neg small,Nat.one_mul]
      exact join_div _ _ _ (digit_lt (fun _=>nodeBase) (p 0) i (by decide))


end F5Caps2833.Wire
