import ShrincsGolfCandidate.S2795.FireR0
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Fire
open ShrincsGolfCandidate.S2795
open Finset
open scoped Classical
variable {ι : Type*} {j : Nat} {t : Choice}
def RelD (M r o : Nat) : Prop := o < 8 ∧ (r = 1 → o < 4) ∧ r ≠ M + 1
def SD (U : Nat) (t : Choice) (k : Nat) (H : ι → Choice) : Prop := St U t 208 2 1 H ∧
  ∀ r, 2 ≤ r → r < k → opened U (Set.range H) r 0 ∨ opened U (Set.range H) (r + 1) 0
def same2 (j m : Nat) (t f : Choice) : Prop := owner (2 ^ j) f m = 0 ∧ f.leaf m = 0 ∧ f.leaf (m + 1) = 0 ∧
  ∀ r : Fin 15, r.val = m ∨ r.val = m + 1 → f.wd r = t.wd r
end ShrincsGolfCandidate.S2795.Fire
