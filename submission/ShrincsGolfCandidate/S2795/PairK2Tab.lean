-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairK2Gen
import ShrincsGolfCandidate.S2795.PairK2Law
namespace PD0.MM
/-- Two targets with one owner at the same leaf, generated. -/
noncomputable def K2g : List (List ℕ) := pairK2% 28
end PD0.MM
