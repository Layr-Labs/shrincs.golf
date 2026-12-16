-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairMProg
import ShrincsGolfCandidate.S2795.PairTSGen
namespace PD0.MM
/-- One owner, two targets at different leaves, generated. -/
noncomputable def TS : List (List (List ℕ)) := pairTS% 28
end PD0.MM
