-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairProgB
import ShrincsGolfCandidate.S2795.PairGen
namespace PD0.M2
noncomputable def SQ : List (List (List ℕ)) := pairSQ% 28
noncomputable def TJ : List (List ℕ) := pairTJ% 28
end PD0.M2
