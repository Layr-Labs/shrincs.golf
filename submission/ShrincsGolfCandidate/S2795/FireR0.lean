import ShrincsGolfCandidate.S2795.FireR1s
import Mathlib.Data.Finset.Sort
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Fire
open ShrincsGolfCandidate.S2795
open Finset
open scoped Classical
variable {ι : Type*} {j : Nat} {t : Choice}
def RelT (b r o : Nat) : Prop := (r = 1 → o < 16 ∧ ¬ (b ≤ o ∧ o < 2 * b)) ∧ (r = 2 → o < 16) ∧ (r = 3 → o < 128)
def half0 (b : Nat) (f : Choice) : Prop := owner (2 ^ 6) f 0 = 0 ∧ b ≤ f.leaf 0 ∧ f.leaf 0 < 2 * b
def priceT (j q b : Nat) : ℚ := if j = 6 then q.descFactorial b / (64 ^ (b / 4) * 1024 ^ (b - b / 4)) * (64 * (16 / b : Nat)) else 0
def Rel0 (B : Nat) (Y : Finset Nat) (r o : Nat) : Prop :=
  (r = 1 → o < 16 ∧ o ≠ B) ∧ (r = 2 → o < 256 ∧ o / 16 ≠ B) ∧ (r = 3 → ∀ y ∈ Y, o / 8 ≠ 16 * (B % 4) + y)
end ShrincsGolfCandidate.S2795.Fire
