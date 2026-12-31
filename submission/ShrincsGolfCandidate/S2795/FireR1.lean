import ShrincsGolfCandidate.S2795.FireYs
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Fire
open ShrincsGolfCandidate.S2795
open Finset
open scoped Classical
variable {j : Nat} {t : Choice}
def RelA (B r o : Nat) : Prop :=
  (r = 1 → 0 < o ∧ o < 4) ∧ (r = 2 → o < 16 ∧ o ≠ B) ∧ (r = 3 → o < 128 ∧ o / 8 ≠ B) ∧ (r = 4 → o / 64 ≠ B % 8)
def RelB (r o : Nat) : Prop := (r = 1 → 0 < o ∧ o < 4) ∧ r ≠ 2 ∧ (r = 3 → o < 8) ∧ (r = 4 → o < 64)
def same1 (j : Nat) (t f : Choice) : Prop := owner (2 ^ j) f 1 = 0 ∧ f.leaf 1 = 0 ∧ f.wd 1 = t.wd 1
end ShrincsGolfCandidate.S2795.Fire
