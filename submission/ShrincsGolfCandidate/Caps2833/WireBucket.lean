import ShrincsGolfCandidate.Caps2833.WireNodeBounds

set_option Elab.async false
namespace F5Caps2833.Wire
open Radix
set_option autoImplicit false
set_option exponentiation.threshold 24000
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
attribute [local irreducible] pack digit Simplex.decode4

theorem last_digit (r : Bool) (p : Nat→Nat) :
    digit (tailRad r) (p 9) 37<simplexRadix := digit_lt (tailRad r) _ _ (by change 0<simplexRadix;decide)

theorem bucket_digit (r : Bool) (p : Nat→Nat) (i : Fin 4) :
    digit (tailRad r) (p 9) (33+i.val) < bucket r i.val := by
  have hi' := i.isLt
  have e : tailRad r (33+i.val)=bucket r i.val := by
    simp only [tailRad, if_neg (by omega : ¬33+i.val<29),if_neg (by omega : ¬33+i.val<33),
      if_pos (by omega : 33+i.val<37),Nat.add_sub_cancel_left]
  rw [←e];apply digit_lt;rw [e];exact bucket_pos _ _ hi'


end F5Caps2833.Wire
