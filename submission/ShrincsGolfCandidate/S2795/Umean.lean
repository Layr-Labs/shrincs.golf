import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795
open scoped BigOperators
noncomputable def umean (A : Type*) [Fintype A] (f : A → ℚ) : ℚ :=
  (∑ a : A, f a) / (Fintype.card A : ℚ)
end ShrincsGolfCandidate.S2795
