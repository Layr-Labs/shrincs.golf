import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.Trace
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine
open Lean Meta Elab Tactic Command ShrincsGolfCandidate.F5_2871.Machine.Rv

/-- Quote the fixed branch conditions, with a kernel-checked definitional equality. -/
elab "wots_guards " id:ident " := " t:term : command => do
  liftTermElabM do
    let ty := mkApp (mkConst ``List [0]) (mkConst ``Guard)
    let e ← Term.elabTermEnsuringType t ty
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let lit ← evalToLiteral e
    let base := (← getCurrNamespace) ++ id.getId
    let valName := base ++ `val
    addDecl <| Declaration.defnDecl {name:=valName,levelParams:=[],type:=ty,value:=lit,hints:=.abbrev,safety:=.safe}
    enableRealizationsForConst valName
    compileDecls #[valName]
    let eq ← mkEq e (mkConst valName)
    let proof ← mkEqRefl (mkConst valName)
    addDecl <| Declaration.thmDecl {name:=base,levelParams:=[],type:=eq,value:=proof}
    enableRealizationsForConst base

end ShrincsGolfCandidate.Caps2833.WotsRank.Machine
