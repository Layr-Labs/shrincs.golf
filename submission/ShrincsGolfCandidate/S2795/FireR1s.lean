import ShrincsGolfCandidate.S2795.FireR1
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Fire
open ShrincsGolfCandidate.S2795
open Finset
open scoped Classical
variable {ι : Type*} {j : Nat} {t : Choice}
def RelE (r o : Nat) : Prop := (r = 1 → 0 < o ∧ o < 16) ∧ (r = 2 → o < 8) ∧ (r = 3 → o < 8) ∧ (r = 4 → o < 64)
def half1 (j : Nat) (f : Choice) : Prop := owner (2 ^ j) f 1 = 0 ∧ 8 ≤ f.leaf 1
end ShrincsGolfCandidate.S2795.Fire
