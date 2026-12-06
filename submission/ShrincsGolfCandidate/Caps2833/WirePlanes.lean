import ShrincsGolfCandidate.Caps2833.WireLaws
import ShrincsGolfCandidate.Caps2833.WireUnpack

set_option Elab.async false
namespace F5Caps2833.Wire
open Radix
set_option autoImplicit false
set_option exponentiation.threshold 24000
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
attribute [local irreducible] pack digit

def smalls (p : Nat → Nat) := ∀ i<10, p i<widths i

theorem width_pos : (i : Nat) → 0<widths i
  | 0 => Nat.two_pow_pos (172*112)
  | 1 => Nat.two_pow_pos (4*96)
  | 2 => Nat.two_pow_pos 112
  | 3 => Nat.two_pow_pos 136
  | 4 => Nat.zero_lt_succ _
  | 5 | 6 | 7 | 8 => Nat.two_pow_pos 545
  | _+9 => Nat.two_pow_pos 587

theorem smalls_read (raw : Raw) : smalls (readPlane raw) :=
  fun i _ => digit_lt widths raw.toNat i (width_pos i)

theorem high_any (r : Bool) (p : Nat → Nat) (i : Nat) (hi' : i<173) :
    getHigh r p i<radix := by
  by_cases hh : i<144
  · rw [getHigh,if_pos hh]
    exact digit_lt (fun _=>radix) _ _ (by decide)
  · have e : tailRad r (i-144)=radix := if_pos (by omega)
    rw [getHigh,if_neg hh,←e]
    exact digit_lt _ _ _ (by rw [e];decide)

theorem join_mod (x f b : Nat) (hx : x<b) : (x+b*f)%b=x := by simp [Nat.mod_eq_of_lt hx]
theorem join_div (x f b : Nat) (hx : x<b) : (x+b*f)/b=f := by
  simp [Nat.add_mul_div_left _ _ (by omega : 0<b),Nat.div_eq_of_lt hx]

theorem join2_div (a e v b : Nat) (ha : a<b) (he : e<2) :
    (a+b*(e+2*v))/(2*b)=v := by
  rw [Nat.mul_comm 2 b,←Nat.div_div_eq_div_mul,join_div _ _ _ ha,join_div _ _ _ he]

end F5Caps2833.Wire
