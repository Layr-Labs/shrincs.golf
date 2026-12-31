import ShrincsGolfCandidate.S2795.CenCount
import ShrincsGolfCandidate.S2795.FireF4
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Cross
open ShrincsGolfCandidate.S2795.Cen
open scoped BigOperators
set_option maxRecDepth 100000
attribute [local instance 10] Classical.propDecidable
variable {U : Nat} {l : List Choice}
noncomputable def knw (U : Nat) (l : List Choice) (r : Nat) : Finset Nat := (Finset.range 512).filter fun o => known U {c | c ∈ l} r o
def Sev (U : Nat) (l : List Choice) (r g : Nat) : Prop := ∃ a < 8, ∀ x < 8, x ≠ a → known U {c | c ∈ l} r (8 * g + x)
noncomputable def sev (U : Nat) (l : List Choice) (r : Nat) : Finset Nat := (Finset.range 64).filter (Sev U l r)
noncomputable def usT (U : Nat) (l : List Choice) (r : Nat) : Finset Nat := opn U l r ∪ (Finset.range 512).filter fun o => o % 64 ∈ sev U l (r + 1)
def cT (q : Nat) : ℚ := (q * (q + 8 * ((q + 24) / 7)) ^ 4 : Nat) / 2 ^ 45
end ShrincsGolfCandidate.S2795.Cross
