-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.S2795.PairMProg
import ShrincsGolfCandidate.S2795.PairTSGen
set_option debug.skipKernelTC true
namespace PD0.MM
/-- One owner, two targets at different leaves, generated. -/
noncomputable def TS : List (List (List ℕ)) := pairTS% 28
end PD0.MM
