import ShrincsGolfCandidate.Caps2833.Wire

set_option Elab.async false
namespace F5Caps2833.Wire
open Radix
set_option autoImplicit false
set_option maxHeartbeats 600000
attribute [local irreducible] digit
theorem salt_cap_all (raw : Raw) : readSalt (readPlane raw)<saltCap := by
  have a : readPlane raw 2 < nodeBase := digit_lt widths raw.toNat 2 (by decide)
  have e : readPlane raw 4 < 2 := digit_lt widths raw.toNat 4 (by decide)
  have d := digit_lt (fun _=>radix) (readPlane raw 5) 0 (by decide)
  unfold readSalt
  change _ < 36079*(2*5192296858534827628530496329220096)
  dsimp only [nodeBase,radix] at a e d ⊢
  omega

theorem salt_limit_split : saltCap=(2^64+1863927295777964032)*2^64 := by decide +kernel
theorem salt_return_zero (raw : Raw) :
    ¬ (readSalt (readPlane raw)/2^128 ≠ 0 ∧
       1863927295777964032 ≤ readSalt (readPlane raw)/2^64%2^64) := by
  have h := salt_cap_all raw
  rw [salt_limit_split] at h
  omega
#print axioms salt_return_zero
end F5Caps2833.Wire
