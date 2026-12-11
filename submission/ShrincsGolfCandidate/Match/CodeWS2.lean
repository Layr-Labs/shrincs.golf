import ShrincsGolfCandidate.Match.CodeWL2
import ShrincsGolfCandidate.Match.CodeWL18
import ShrincsGolfCandidate.Match.CodeWL19
import ShrincsGolfCandidate.Match.CodeWL20
import ShrincsGolfCandidate.Match.CodeWL21
import ShrincsGolfCandidate.Match.CodeWL22
import ShrincsGolfCandidate.Match.CodeWL23
import ShrincsGolfCandidate.Match.CodeWL24
import ShrincsGolfCandidate.Match.CodeWL25
import ShrincsGolfCandidate.Match.CodeWL26
import ShrincsGolfCandidate.Match.CodeWL27
import ShrincsGolfCandidate.Match.CodeWL28
import ShrincsGolfCandidate.S2795.PairKStA
import ShrincsGolfCandidate.Match.CodeWTQ
/-! Weighted middle code: the integers at round 2 for every load, and the literals of round 1. -/
namespace PWS
open PDW
/-- The integers at round 2 for load `q`. -/
noncomputable def S2 (q : ℕ) : P512S.St := match q with | 2 => R2.S0 | 3 => R3.S0 | 4 => R4.S0 | 5 => R5.S0 | 6 => R6.S0 | 7 => R7.S0 | 8 => R8.S0 | 9 => R9.S0 | 10 => R10.S0 | 11 => R11.S0 | 12 => R12.S0 | 13 => R13.S0 | 14 => R14.S0 | 15 => R15.S0 | 16 => R16.S0 | 17 => R17.S0 | 18 => R18.S0 | 19 => R19.S0 | 20 => R20.S0 | 21 => R21.S0 | 22 => R22.S0 | 23 => R23.S0 | 24 => R24.S0 | 25 => R25.S0 | 26 => R26.S0 | 27 => R27.S0 | _ => R28.S0
end PWS
namespace P512K
open P512P P512S P512V P512G PD0 Lean Meta Elab
/-- `rnd1W q`: the literals of round 1 at load `q`, in the current namespace. -/
elab "rnd1W " q:num : command => do
  let ns ← getCurrNamespace
  Command.liftTermElabM do
    let q := q.getNat; let env ← getEnv
    let S ← rdSt env (mkApp (mkConst ``PWS.S2) (mkRawNatLit q))
    let K1 ← rdL (rdL (rdL (rdN env) env) env) env (mkConst ``PWK.K1r)
    let L : Lc := ⟨KOr, KVr, [(4, KHr4), (2, KHr2), (1, KHr1), (4, KHr12), (2, KHr10), (1, KHr9)], [(4, KDr4), (2, KDr2), (1, KDr1), (4, KDr12), (2, KDr10), (1, KDr9)], Jr, T14r, T8r, S14r, S8r, K1⟩
    let (T, d, U) := gen1 q S L
    for (n, t) in T do addL (ns ++ .mkSimple n) t
    addL (ns ++ `d) d
    addL (ns ++ `U) U
end P512K
