-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.S2795.PairK2Gen
import ShrincsGolfCandidate.S2795.PairK2Law
set_option debug.skipKernelTC true
namespace PD0.MM
/-- Two targets with one owner at the same leaf, generated. -/
noncomputable def K2g : List (List ℕ) := pairK2% 28
end PD0.MM
