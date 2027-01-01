-- SPDX-License-Identifier: Apache-2.0
import Lean

/-! Specialize existing RAM-frame proofs to a new static table.
The operation is a simultaneous change of constant names in both statement
and term. Every result is a fresh, kernel-checked declaration. Primitive
reads whose address needs a new argument are proved separately. -/
set_option autoImplicit false
namespace A156.Compact.Specialize
open Lean Elab Command

def parseId (s : String) : Name :=
  (s.splitOn ".").foldl (fun n k => match k.toNat? with
    | some i => .num n i
    | none => .str n k) .anonymous

def target (n : Name) := (privateToUserName n).replacePrefix `A156 `Rebuilt

def replaceNames (env : Environment) (cur : Name) (e : Expr) : CoreM Expr := do
  let subst := fun (n : Name) =>
    let out := target n
    if out.getRoot == `Rebuilt && (n == cur || env.contains out) then out else n
  Core.transform e (post := fun x => do
    match x with
    | .const n us => return .done (.const (subst n) us)
    | .proj n i v => return .done (.proj (subst n) i v)
    | _ => return .done x)

def specializeOne (n : Name) : CoreM Unit := do
  let env ← getEnv
  let name := target n
  unless name.getRoot == `Rebuilt do throwError "unexpected origin {n}"
  let ci ← getConstInfo n
  let adapt := replaceNames env n
  let type ← adapt ci.type
  let levelParams := ci.levelParams
  match ci with
  | .thmInfo t =>
    addDecl (.thmDecl {name,levelParams,type,value:= ← adapt t.value})
  | .defnInfo d =>
    addDecl (.defnDecl {name,levelParams,type,value:= ← adapt d.value,hints:=d.hints,safety:=.safe})
  | .inductInfo info =>
    unless info.all == [n] && info.ctors.length == 1 do throwError "expected a record {n}"
    let ctors ← info.ctors.mapM fun k => do
      let c ← getConstInfo k
      return {name:=target k,type:= ← adapt c.type : Constructor}
    addDecl (.inductDecl levelParams info.numParams [{name,type,ctors}] false)
  | _ => throwError "unsupported declaration {n}"

elab "specialize_rom " names:str : command => do
  liftCoreM do
    for id in names.getString.splitOn " " do
      if !id.isEmpty then
        let n := parseId id
        try specializeOne n
        catch ex => throwError "cannot specialize {n}\n{ex.toMessageData}"

end A156.Compact.Specialize
