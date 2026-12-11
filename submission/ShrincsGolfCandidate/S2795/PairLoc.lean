import ShrincsGolfCandidate.S2795.PairChain
import ShrincsGolfCandidate.S2795.PairKT
import ShrincsGolfCandidate.S2795.PairProgB
import ShrincsGolfCandidate.S2795.PairGen
import ShrincsGolfCandidate.S2795.PairMProg
import ShrincsGolfCandidate.S2795.PairTSGen
import ShrincsGolfCandidate.S2795.PairK2Gen
import ShrincsGolfCandidate.S2795.PairK2Law
/-! The local tables of the middle rounds, all generated, for loads up to 28. -/
namespace PD0.M2
noncomputable def SQ : List (List (List ℕ)) := pairSQ% 28
noncomputable def TJ : List (List ℕ) := pairTJ% 28
end PD0.M2
namespace PD0.MM
/-- One owner, two targets at different leaves, generated. -/
noncomputable def TS : List (List (List ℕ)) := pairTS% 28
/-- Two targets with one owner at the same leaf, generated. -/
noncomputable def K2g : List (List ℕ) := pairK2% 28
end PD0.MM
namespace P512S
open PD0
/-- The kernel checks of one round at load `q`, with the generated local tables. -/
abbrev ChkL (q : ℕ) (S' S : St) (P : Par) : Prop := Chk q KT MM.TS M2.SQ M2.TJ MM.K2g S' S P
end P512S
