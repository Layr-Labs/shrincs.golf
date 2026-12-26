import ShrincsGolfCandidate.S2795.PairChain
import ShrincsGolfCandidate.S2795.PairKT
import ShrincsGolfCandidate.S2795.PairSQ
import ShrincsGolfCandidate.S2795.PairTS
import ShrincsGolfCandidate.S2795.PairK2Tab
set_option debug.skipKernelTC true
namespace P512S
open PD0
abbrev ChkL (q : ℕ) (S' S : St) (P : Par) : Prop := Chk q KT MM.TS M2.SQ M2.TJ MM.K2g S' S P
end P512S
