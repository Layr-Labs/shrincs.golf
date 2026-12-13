import ShrincsGolfCandidate.M167_2832.Machine.RvPath

/-!
# Kernel-checked symbolic execution witnesses

Adapted from the existing `Rv_Tactic` section of `Merge045.lean`. Native
computation only constructs a candidate result; each generated equality is
proved by reflexivity and checked by Lean's kernel. It adds no proof axioms.
-/

section

namespace ShrincsGolfCandidate.M167_2832.Machine.Rv
open Lean Meta Elab Tactic Command
section Shared
deriving instance DecidableEq for E

/-- A structural cache for shared subexpressions in the symbolic registers and memory. -/
abbrev ShareM := StateM (List (E × Expr))
def eToExprShared (e : E) : ShareM Expr := do
  for (k, x) in ← get do
    if let .isTrue _ := withPtrEqDecEq e k (fun _ => inferInstance) then return x
  let x ← match e with
    | .c _ | .reg _ => pure (toExpr e)
    | .ld a => do pure (mkApp (mkConst ``E.ld) (← eToExprShared a))
    | .un op a => do pure (mkApp2 (mkConst ``E.un) (toExpr op) (← eToExprShared a))
    | .bin op a b => do
      pure (mkApp3 (mkConst ``E.bin) (toExpr op) (← eToExprShared a) (← eToExprShared b))
    | .ite op x y a b => do
      pure (mkApp5 (mkConst ``E.ite) (toExpr op) (← eToExprShared x) (← eToExprShared y)
        (← eToExprShared a) (← eToExprShared b))
  modify ((e, x) :: ·)
  return x
def addrToExprShared (a : Addr) : ShareM Expr := do
  let b ← match a.base with
    | none => pure (mkApp (mkConst ``Option.none [0]) (mkConst ``E))
    | some b => do
      let x ← eToExprShared b
      pure (mkApp2 (mkConst ``Option.some [0]) (mkConst ``E) x)
  return mkApp2 (mkConst ``Addr.mk) b (toExpr a.off)
def obligToExprShared : Oblig → ShareM Expr
  | .valid a w => return mkApp2 (mkConst ``Oblig.valid) (← addrToExprShared a) (toExpr w)
  | .align8 b => return mkApp (mkConst ``Oblig.align8) (← eToExprShared b)
  | .ne a b => return mkApp2 (mkConst ``Oblig.ne) (← addrToExprShared a) (← addrToExprShared b)
def listLit (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) ty x acc)
    (mkApp (mkConst ``List.nil [0]) ty)
def resultToExprSharedM (r : Result) : ShareM Expr := do
  let regs ← r.st.regs.fields.mapM eToExprShared
  let regsE := mkAppN (mkConst ``RegFile.mk) regs.toArray
  let pairTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Addr) (mkConst ``E)
  let mem ← r.st.mem.mapM fun (k, v) => do
    return mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Addr) (mkConst ``E)
      (← addrToExprShared k) (← eToExprShared v)
  let obl ← r.st.obl.mapM obligToExprShared
  let st := mkApp3 (mkConst ``SymState.mk) regsE (listLit pairTy mem)
    (listLit (mkConst ``Oblig) obl)
  return mkApp5 (mkConst ``Result.mk) st (← eToExprShared r.pc) (toExpr r.stop)
    (toExpr r.steps) (toExpr r.cycles)
def resultToExprShared (r : Result) : Expr :=
  (resultToExprSharedM r).run' []
end Shared
elab "shrincs_kernel_rfl" : tactic => do
  let goal ← getMainGoal
  let t ← instantiateMVars (← goal.getType)
  let some (_, lhs, rhs) := t.eq? | throwError "kernel_rfl: goal is not an equation"
  if t.hasFVar || t.hasMVar then throwError "kernel_rfl: goal must be closed"
  let pf ← mkEqRefl lhs
  let name ← mkAuxLemma [] t (← mkExpectedTypeHint pf t)
  let _ := rhs
  goal.assign (mkConst name)
  replaceMainGoal []

/-- The symbolic value is normally consumed only by proofs. Request executable
code for a chain whose next symbolic run reads this value during elaboration. -/
register_option shrincs.compileBlock : Bool := {
  defValue := false
  descr := "compile symbolic results used as input to later runs"
}

/-- Compute the witness with Lean's standard command elaborator. The caller then
checks the entire result against the original expression by kernel reflexivity. -/
def materializeBlock (resName : Name) (v : Option Result) : TermElabM Unit := do
  let some r := v | throwError "sym_block: symbolic execution failed"
  addDecl <| Declaration.defnDecl {
    name := resName, levelParams := [], type := mkConst ``Result, value := resultToExprShared r,
    hints := .abbrev, safety := .safe }
  enableRealizationsForConst resName
  if shrincs.compileBlock.get (← getOptions) then compileDecls #[resName]

elab "shrincs_block " id:ident " := " t:term : command => do
  let base := (← getCurrNamespace) ++ id.getId
  let resName := base ++ `res
  elabCommand (← `(run_elab materializeBlock $(quote resName) $t))
  liftTermElabM do
    let e ← Term.elabTermEnsuringType t (mkApp (mkConst ``Option [0]) (mkConst ``Result))
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasFVar || e.hasMVar then
      throwError "sym_block: the executor call must be a closed term"
    let lit := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Result) (mkConst resName)
    let ty ← mkEq e lit
    let pf ← mkEqRefl lit
    addDecl <| Declaration.thmDecl { name := base, levelParams := [], type := ty, value := pf }
    enableRealizationsForConst base
end ShrincsGolfCandidate.M167_2832.Machine.Rv
end
