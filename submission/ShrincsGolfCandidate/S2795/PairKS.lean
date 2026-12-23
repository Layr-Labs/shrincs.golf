-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.S2795.PairD0Prog
import ShrincsGolfCandidate.S2795.PairKSGen
set_option debug.skipKernelTC true
namespace PD0
noncomputable def KS : List (List (List ℕ)) := pairKS% 28
end PD0
