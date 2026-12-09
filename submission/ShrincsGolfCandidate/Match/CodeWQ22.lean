import ShrincsGolfCandidate.S2795.PairKCut
import ShrincsGolfCandidate.Match.CodeWS2
import ShrincsGolfCandidate.Match.CodeWSheetP
/-! Pair tables, weighted middle code: literals of round 1, load 22. -/
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace PWK
open P512K P512P P512V
open PWS (S2)
namespace R22
rnd1W 22
noncomputable def c : Ck := ⟨W, G, VX, VO, Y, bW, bG, bX, bO, bH, bD, F1, F2, d, DT, DS, D8, ⟨MO, MT, U, PH, PD⟩⟩
end R22
end PWK
