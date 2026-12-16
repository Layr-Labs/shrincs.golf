-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54W.Radix7
import ShrincsGolfCandidate.S54W.Mixed
import ShrincsGolfCandidate.S54W.R9Rise7
import ShrincsGolfCandidate.S54W.Q28b
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
namespace Pair54.Split
open P512K P512G
-- Supplied two-leaf inputs, in the r4 layout.
noncomputable def T14r : P512K.T2 := Pair54.Packed.T14r
noncomputable def T8r : P512K.T2 := Pair54.Packed.T8r
noncomputable def S14r : P512K.T2 := Pair54.Packed.S14r
noncomputable def S8r : P512K.T2 := Pair54.Packed.S8r
noncomputable def Lcr : Lc := ⟨KOr, KVr, [(4, KHr4), (2, KHr2), (1, KHr1), (4, KHr12), (2, KHr10), (1, KHr9)], [(4, KDr4), (2, KDr2), (1, KDr1), (4, KDr12), (2, KDr10), (1, KDr9)], Jr, T14r, T8r, S14r, S8r, PWK.K1r⟩
open P512K P512P P512S P512V P512G PD0 Lean Meta Elab
/-- `round16 q`: the literals of round 1 at load `q`, in the current namespace. -/
elab "round16 " q:num : command => do
  let ns ← getCurrNamespace
  Command.liftTermElabM do
    let q := q.getNat; let env ← getEnv
    let S ← rdSt env (mkConst ``PDW.A91R28.S0)
    let K1 ← rdL (rdL (rdL (rdN env) env) env) env (mkConst ``PWK.K1r)
    let T14r ← rdL (rdL (rdN env) env) env (mkConst ``Pair54.Packed.T14r)
    let T8r ← rdL (rdL (rdN env) env) env (mkConst ``Pair54.Packed.T8r)
    let S14r ← rdL (rdL (rdN env) env) env (mkConst ``Pair54.Packed.S14r)
    let S8r ← rdL (rdL (rdN env) env) env (mkConst ``Pair54.Packed.S8r)
    let L : P512K.Lc := ⟨KOr, KVr, [(4, KHr4), (2, KHr2), (1, KHr1), (4, KHr12), (2, KHr10), (1, KHr9)], [(4, KDr4), (2, KDr2), (1, KDr1), (4, KDr12), (2, KDr10), (1, KDr9)], Jr, T14r, T8r, S14r, S8r, K1⟩
    let (T, _, U) := gen1 q S L
    for (n, t) in T.drop 13 do addL (ns ++ .mkSimple n) t

    addL (ns ++ `U) U
namespace Test28
round16 28
noncomputable def c : Ck := { Pair54.Wide.Test28.c with DT := DT, DS := DS, D8 := D8, o := ⟨MO, MT, U, PH, PD⟩ }
end Test28
end Pair54.Split
