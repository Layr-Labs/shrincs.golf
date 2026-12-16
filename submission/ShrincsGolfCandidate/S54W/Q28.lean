-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Loc0
import ShrincsGolfCandidate.S54W.Loc1
import ShrincsGolfCandidate.S54W.M28
import ShrincsGolfCandidate.Match.CodeWTQ
import ShrincsGolfCandidate.S2795.PairKCut
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Wide
open P512K
def L0r : Ls0 := ⟨aJ0, [Kh0, Kh1, Kh2, Kh3, Kh4], [sF0, sF1, sF2, sF3, sF4], sPH, sPD⟩
noncomputable def Lcr : Lc := ⟨KOr, KVr, [(4, KHr4), (2, KHr2), (1, KHr1), (4, KHr12), (2, KHr10), (1, KHr9)], [(4, KDr4), (2, KDr2), (1, KDr1), (4, KDr12), (2, KDr10), (1, KDr9)], Jr, T14r, T8r, S14r, S8r, PWK.K1r⟩
open P512K P512P P512S P512V P512G PD0 Lean Meta Elab
/-- `roundWide q`: the literals of round 1 at load `q`, in the current namespace. -/
elab "roundWide " q:num : command => do
  let ns ← getCurrNamespace
  Command.liftTermElabM do
    let q := q.getNat; let env ← getEnv
    let S ← rdSt env (mkConst ``PDW.A91R28.S0)
    let K1 ← rdL (rdL (rdL (rdN env) env) env) env (mkConst ``PWK.K1r)
    let L : P512K.Lc := ⟨KOr, KVr, [(4, KHr4), (2, KHr2), (1, KHr1), (4, KHr12), (2, KHr10), (1, KHr9)], [(4, KDr4), (2, KDr2), (1, KDr1), (4, KDr12), (2, KDr10), (1, KDr9)], Jr, T14r, T8r, S14r, S8r, K1⟩
    let (T, d, U) := gen1 q S L
    for (n, t) in T do addL (ns ++ .mkSimple n) t
    addL (ns ++ `d) d
    addL (ns ++ `U) U
namespace Test28
roundWide 28
noncomputable def c : Ck := ⟨W, G, VX, VO, Y, bW, bG, bX, bO, bH, bD, F1, F2, d, DT, DS, D8, ⟨MO, MT, U, PH, PD⟩⟩
end Test28
end Pair54.Wide
