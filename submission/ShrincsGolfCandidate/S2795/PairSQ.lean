-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.S2795.PairProgB
import ShrincsGolfCandidate.S2795.PairGen
set_option debug.skipKernelTC true
namespace PD0.M2
noncomputable def SQ : List (List (List ℕ)) := pairSQ% 28
noncomputable def TJ : List (List ℕ) := pairTJ% 28
end PD0.M2
