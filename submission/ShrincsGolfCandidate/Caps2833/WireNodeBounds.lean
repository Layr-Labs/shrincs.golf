import ShrincsGolfCandidate.Caps2833.WirePlanes

set_option Elab.async false
namespace F5Caps2833.Wire
open Radix
set_option autoImplicit false
set_option exponentiation.threshold 24000
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
attribute [local irreducible] pack digit

theorem output_node_bound (r : Bool) (p : Nat→Nat) (i : Fin 172) :
    (assemble r p).nodes i < radix*(nodeFactor i*nodeBase) := by
  have hn := i.isLt
  have h := high_any r p (i.val+1) (by omega)
  have hlo := digit_lt (fun _=>nodeBase) (p 0) i.val (by decide)
  have hex := digit_lt (fun _=>2) (p 3) i.val (by decide)
  change digit (fun _=>nodeBase) (p 0) i.val + nodeBase*(if i.val<136 then
    digit (fun _=>2) (p 3) i.val+2*getHigh r p (i.val+1) else getHigh r p (i.val+1))<_
  by_cases sm : i.val<136
  · rw [if_pos sm,nodeFactor,if_pos sm]
    have b := join_bound 2 _ _ radix hex h
    have q := join_bound nodeBase _ _ (2*radix) hlo b
    change _ < nodeBase*(2*radix) at q
    exact q.trans_eq (by ac_rfl)
  · rw [if_neg sm,nodeFactor,if_neg sm,Nat.one_mul,Nat.mul_comm radix nodeBase]
    exact join_bound nodeBase _ _ radix hlo h

theorem output_salt_bound (p : Nat→Nat) (hp : smalls p) : readSalt p<saltCap := by
  have a : p 2<nodeBase := hp 2 (by decide)
  have b : p 4<2 := hp 4 (by decide)
  have d := digit_lt (fun _=>radix) (p 5) 0 (by decide)
  have q := join_bound nodeBase (p 2) _ (2*radix) a (join_bound 2 _ _ radix b d)
  exact q.trans_eq (by unfold saltCap;ac_rfl)

end F5Caps2833.Wire
