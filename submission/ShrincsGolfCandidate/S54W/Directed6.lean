import ShrincsGolfCandidate.S54W.Loss6
import ShrincsGolfCandidate.S54W.Clip
set_option debug.skipKernelTC true
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 512
namespace Pair54.Loss
open ShrincsGolfCandidate.CodeW
noncomputable section
def units (k n : Nat) : ℚ := (n : ℚ) / 2^k
def credit (a b r : Nat) : ℚ :=
  max 0 (units 256 (r % 2^264) - ((a : ℚ)/b)^2 * units 256 (r >>> 264))
def total (a b : Nat) (xs : List Nat) : ℚ := (xs.map (credit a b)).sum
def numer (a b : Nat) (xs : List Nat) : Nat :=
  xs.foldr (fun r u => ((r % 2^264)*(b*b) - (r >>> 264)*(a*a)) + u) 0
theorem cast_diff (x y : Nat) : ((x-y : Nat) : ℚ) = max 0 ((x : ℚ) - y) := by
  rcases le_total x y with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))]
  · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
theorem credit_eq (a b r : Nat) (hb : 0 < b) :
    credit a b r * (b*b : ℚ) * 2^256 =
    ↑((r % 2^264)*(b*b) - (r >>> 264)*(a*a) : Nat) := by
  have B : (0 : ℚ) < b := by exact_mod_cast hb
  have scale : (0 : ℚ) < (b*b : ℚ) * 2^256 := by positivity
  unfold credit units
  rw [mul_assoc, max_mul_of_nonneg _ _ scale.le, zero_mul, cast_diff]
  push_cast
  congr 1
  field_simp
theorem total_eq (a b : Nat) (xs : List Nat) (hb : 0 < b) :
    total a b xs * (b*b : ℚ) * 2^256 = ↑(numer a b xs) := by
  induction xs with
  | nil => simp [total, numer]
  | cons r rs ih =>
    change (credit a b r + total a b rs) * _ * _ =
      ↑(((r % 2^264)*(b*b) - (r >>> 264)*(a*a)) + numer a b rs : Nat)
    rw [add_mul, add_mul, ih, credit_eq a b r hb, Nat.cast_add]
variable {U q : Nat} [NeZero U]
end
end Pair54.Loss
