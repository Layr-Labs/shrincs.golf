-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairD0Prog
import ShrincsGolfCandidate.S2795.PairKSGen
namespace PD0
noncomputable def KS : List (List (List ℕ)) := pairKS% 28
end PD0
