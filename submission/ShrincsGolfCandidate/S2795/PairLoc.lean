-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairChain
import ShrincsGolfCandidate.S2795.PairKT
import ShrincsGolfCandidate.S2795.PairSQ
import ShrincsGolfCandidate.S2795.PairTS
import ShrincsGolfCandidate.S2795.PairK2Tab
/-! The local tables of the middle rounds, all generated, for loads up to 28. -/
namespace P512S
open PD0
/-- The kernel checks of one round at load `q`, with the generated local tables. -/
abbrev ChkL (q : ℕ) (S' S : St) (P : Par) : Prop := Chk q KT MM.TS M2.SQ M2.TJ MM.K2g S' S P
end P512S
