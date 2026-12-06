import ShrincsGolfCandidate.Caps2833.WireRecoverTail

set_option Elab.async false
namespace F5Caps2833.Wire
open Radix
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option exponentiation.threshold 24000
set_option maxRecDepth 8192
attribute [local irreducible] pack digit Simplex.decode4

def physicalChecks (r : Bool) (raw : Raw) : Prop :=
  (∀ g<4, readPlane raw (5+g)<radix^36) ∧ readPlane raw 9<volume (tailRad r) 38 ∧
  ∀ i,(assemble r (readPlane raw)).quotients i<qCap r i

theorem recovered (r : Bool) (p : Nat→Nat) (hp : smalls p) (blockOK : ∀ g<4,p (5+g)<radix^36)
    (tailOK : p 9<volume (tailRad r) 38) : (i : Nat) → i<10 → plane r (assemble r p) i=p i
 | 0,_ => by
   apply pack_recover
   · rw [volume_const];exact hp 0 (by decide)
   · intro i hi'
     rw [atN,dif_pos hi']
     exact node_low r p ⟨i,hi'⟩
 | 1,_ => by
   apply pack_recover
   · rw [volume_const];exact hp 1 (by decide)
   · intro i hi'
     rw [atN,dif_pos hi']
     exact join_mod _ _ _ (digit_lt (fun _=>quotientBase) (p 1) i (by decide))
 | 2,_ => join_mod _ _ _ (hp 2 (by decide))
 | 3,_ => by
   apply pack_recover
   · rw [volume_const];exact hp 3 (by decide)
   · intro i hi'
     have hi172 : i<172 := by omega
     rw [atN,dif_pos hi172]
     exact node_extra r p ⟨i,hi172⟩ hi'
 | 4,_ => by
   change (_+nodeBase*(p 4+2*_))/nodeBase%2=p 4
   have P : p 2<nodeBase := hp 2 (by decide)
   have Q : p 4<2 := hp 4 (by decide)
   rw [join_div _ _ _ P,join_mod _ _ _ Q]
 | 5,_ => block_recover _ _ hp 0 (by decide) (blockOK _ (by decide))
 | 6,_ => block_recover _ _ hp 1 (by decide) (blockOK _ (by decide))
 | 7,_ => block_recover _ _ hp 2 (by decide) (blockOK _ (by decide))
 | 8,_ => block_recover _ _ hp 3 (by decide) (blockOK _ (by decide))
 | 9,_ => tail_recover _ _ hp tailOK
 | n+10,h => by omega


end F5Caps2833.Wire
