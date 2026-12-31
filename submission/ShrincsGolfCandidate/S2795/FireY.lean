import ShrincsGolfCandidate.S2795.FireSt
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Fire
open ShrincsGolfCandidate.S2795
variable {ι : Type*} {j : Nat} {t : Choice}
def RelY (m B r o : Nat) : Prop :=
  (r = m → 0 < o ∧ o < 8) ∧ (r = m + 1 → o < 8 ∧ o ≠ B) ∧ (r = m + 2 → o < 64 ∧ o / 8 ≠ B) ∧ (r = m + 3 → o / 64 ≠ B)
end ShrincsGolfCandidate.S2795.Fire
