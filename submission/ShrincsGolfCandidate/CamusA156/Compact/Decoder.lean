-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.DecoderInit

/-! Generalize the three entry-dependent decoder lemmas over a Platform.
The transformed types and values are abstracted over the same new argument
and checked together by Lean. All inner decoder stages remain unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 36000

namespace A156.Compact.Specialize
open Lean Meta Elab Command

def adaptEntry (provider : Expr) (term : Expr) : MetaM Expr := do
  let env ← getEnv
  Core.transform term (post := fun x => do
    match x with
    | .const n us =>
      let out := n.replacePrefix `A156 `Rebuilt
      if out.getRoot == `Rebuilt && env.contains out && (
        n == `A156.Clock.Local.Data.start || n == `A156.Clock.Local.Entry.before_read ||
        n == `A156.Clock.Local.Entry.to_first_read || (`A156.LinkedDecode).isPrefixOf n) then
        return .done (.app (.const out us) provider)
      return .done x
    | _ => return .done x)

def abstractEntry (n : Name) : MetaM Unit := do
  let ci ← getConstInfo n
  let name := target n
  withLocalDeclD `platform (mkConst ``Platform) fun p => do
    let type ← mkForallFVars #[p] (← adaptEntry p ci.type)
    let levelParams := ci.levelParams
    match ci with
    | .thmInfo t =>
      let value ← mkLambdaFVars #[p] (← adaptEntry p t.value)
      addDecl (.thmDecl {name,levelParams,type,value})
    | .defnInfo d =>
      let value ← mkLambdaFVars #[p] (← adaptEntry p d.value)
      addDecl (.defnDecl {name,levelParams,type,value,hints:=d.hints,safety:=.safe})
    | _ => throwError "unexpected decoder declaration {n}"

elab "generalize_decoder" : command => do
  liftTermElabM do
    for n in [`A156.LinkedDecode.Branch.malformed_to_return.match_1_1,
         `A156.LinkedDecode.Branch.malformed_to_return,
         `A156.LinkedDecode.Branch.valid_to_stage4.match_1_1,
         `A156.LinkedDecode.Branch.valid_to_stage4,
         `A156.LinkedDecode.Stage78.valid_to_return] do
      abstractEntry n

generalize_decoder
end A156.Compact.Specialize
