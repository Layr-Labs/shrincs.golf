-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairKGen
import ShrincsGolfCandidate.S2795.PairKT
set_option Elab.async false
/-! # Local table of round 2, one leaf (`PairKLk.lean`) -/
namespace P512K
open P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
open Lean in
/-- A list (of lists ...) of numbers as a literal, evaluated by the kernel. -/
partial def nfL (env : Environment) (e : Expr) : Elab.Term.TermElabM Expr := do
  let .ok e := Kernel.whnf env {} e | throwError "kernel"
  match e with
  | .lit _ => return e
  | _ => if e.isAppOfArity ``List.cons 3 then return mkApp3 (mkConst ``List.cons [.zero]) (e.getArg! 0) (← nfL env (e.getArg! 1)) (← nfL env (e.getArg! 2)) else if e.isAppOfArity ``List.nil 1 then return mkApp (mkConst ``List.nil [.zero]) (e.getArg! 0) else throwError "no literal {e}"
open Lean in
elab "klit% " t:term : term <= ty => do nfL (← getEnv) (← instantiateMVars (← Elab.Term.elabTermEnsuringType t ty))
noncomputable def K1r : T3 := klit% rK PD0.KT
theorem K1r_eq : rK PD0.KT = K1r := e3_eq _ _ (by decide +kernel)
end P512K
