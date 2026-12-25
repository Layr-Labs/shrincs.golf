-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.S2795.PathMidGen
set_option debug.skipKernelTC true
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
namespace P512E
noncomputable def KA : List (List (List ℕ)) := midK% 1 140 250
noncomputable def KB : List (List (List ℕ)) := midK% 2 140 275
end P512E
