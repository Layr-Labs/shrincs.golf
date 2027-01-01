-- SPDX-License-Identifier: Apache-2.0
import Lean

/-!
# Zero-Source-Byte Elaboration Witness Materializer

Provides `snap_opt_nat name := expr` and `snap_nat name := expr` commands that
evaluate closed `expr` at elaboration time via `Kernel.whnf` and emit a pure
kernel `def name : Nat := <Nat literal>` directly into the `.olean`,
contributing zero literal bytes to `.lean` source files and zero axioms to proofs.

Every materialized literal MUST be independently verified by a pure kernel
theorem (`by decide +kernel`).
-/

open Lean Elab Command Meta

namespace A156.RowsClosed.Calendar8.Grid

syntax (name := snapOptNatCmd) "snap_opt_nat " ident " := " term : command
syntax (name := snapNatCmd) "snap_nat " ident " := " term : command

@[command_elab snapOptNatCmd]
def elabSnapOptNat : CommandElab
  | `(snap_opt_nat $id:ident := $t:term) => do
    let n ← liftTermElabM do
      let optNatTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``Nat)
      let e ← Term.elabTermAndSynthesize t (some optNatTy)
      let e ← instantiateMVars e
      if e.hasMVar || e.hasFVar then
        throwError "snap_opt_nat: expected closed input"
      let env ← getEnv
      let r ← ofExceptKernelException (Kernel.whnf env {} e)
      match r with
      | .app (.app (.const ``Option.some _) _) arg =>
        let r' ← ofExceptKernelException (Kernel.whnf env {} arg)
        match r' with
        | .lit (.natVal v) => pure v
        | _ => throwError "snap_opt_nat: `some` payload did not reduce to a Nat literal"
      | _ => throwError "snap_opt_nat: expression did not reduce to `some <nat>`"
    let ns ← getCurrNamespace
    let fullName := ns ++ id.getId
    let decl := Declaration.defnDecl {
      name := fullName
      levelParams := []
      type := mkConst ``Nat
      value := mkRawNatLit n
      hints := .abbrev
      safety := .safe
    }
    liftCoreM (addAndCompile decl)
  | _ => throwUnsupportedSyntax

@[command_elab snapNatCmd]
def elabSnapNat : CommandElab
  | `(snap_nat $id:ident := $t:term) => do
    let n ← liftTermElabM do
      let e ← Term.elabTermAndSynthesize t (some (mkConst ``Nat))
      let e ← instantiateMVars e
      if e.hasMVar || e.hasFVar then
        throwError "snap_nat: expected closed input"
      let env ← getEnv
      let r ← ofExceptKernelException (Kernel.whnf env {} e)
      match r with
      | .lit (.natVal v) => pure v
      | _ => throwError "snap_nat: expression did not reduce to a Nat literal"
    let ns ← getCurrNamespace
    let fullName := ns ++ id.getId
    let decl := Declaration.defnDecl {
      name := fullName
      levelParams := []
      type := mkConst ``Nat
      value := mkRawNatLit n
      hints := .abbrev
      safety := .safe
    }
    liftCoreM (addAndCompile decl)
  | _ => throwUnsupportedSyntax

end A156.RowsClosed.Calendar8.Grid
