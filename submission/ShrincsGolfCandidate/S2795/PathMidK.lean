-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PathMidGen
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
namespace P512E
noncomputable def KA : List (List (List ℕ)) := midK% 1 140 250
noncomputable def KB : List (List (List ℕ)) := midK% 2 140 275
end P512E
