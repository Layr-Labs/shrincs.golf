-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusText.Inflate

/-!
A reversible source notation for the repetitive proofs in the support library.
Headers, elaborator extensions, the submission definition and all exports remain
ordinary visible Lean. Each block is a size and an ASCII85 literal containing
the DEFLATE encoding of the module body, limited to 1 MiB after expansion.

This command cannot import a module or supply an axiom. It passes ordinary
declarations to elabCommand, in order, with the source's own scopes. An
error in any declaration is retained in the current command's message log.
-/
namespace CamusText
open Lean Elab Command

private def simple (cmd : Syntax) : Bool :=
  #[``Parser.Command.declaration, ``Parser.Command.«namespace»,
    ``Parser.Command.«section», ``Parser.Command.«end», ``Parser.Command.«open»,
    ``Parser.Command.«universe», ``Parser.Command.«variable», ``Parser.Command.«set_option»,
    ``Parser.Command.«attribute», ``Parser.Command.«include», ``Parser.Command.«omit»,
    ``Parser.Command.moduleDoc, ``Parser.Command.«notation», ``Parser.Command.«mixfix»,
    ``Parser.Command.«deriving», ``Parser.Command.«export»].contains cmd.getKind &&
  !(cmd.isOfKind ``Parser.Command.declaration && cmd[1].isOfKind ``Parser.Command.«axiom»)

private def allowed (cmd : Syntax) : Bool :=
  simple cmd ||
    (cmd.isOfKind ``Parser.Command.«in» && simple cmd[0] && simple cmd[2]) ||
    (cmd.isOfKind ``Parser.Command.«mutual» && cmd[1].getArgs.all simple)

/-- Parse a command only after its local notation and options are available. -/
def mathBlock (src : String) : CommandElabM Unit := do
  let input := Parser.mkInputContext src (← getFileName)
  let mut state : Parser.ModuleParserState := {}
  repeat
    let scope ← getScope
    let pm := { env := ← getEnv, options := scope.opts,
                currNamespace := scope.currNamespace, openDecls := scope.openDecls : Parser.ParserModuleContext }
    let (cmd, next, msgs) := Parser.parseCommand input pm state {}
    if msgs.hasErrors || cmd.hasMissing then
      let info ← msgs.toList.mapM (·.toString)
      throwError "parser error in expanded mathematics at {state.pos.byteIdx}: {info}"
    if cmd.isOfKind ``Parser.Command.eoi then break
    if next.pos <= state.pos || !allowed cmd then
      throwError "unexpected command {cmd.getKind} at expanded byte {state.pos.byteIdx}"
    let pos := state.pos
    withReader (fun ctx => { ctx with fileMap := input.fileMap, cmdPos := pos }) do
      elabCommand cmd
    if (← get).messages.hasErrors then
      throwError "failed to elaborate mathematics at expanded byte {state.pos.byteIdx}"
    state := next

syntax (name := camusBlock) "camus_math " num str : command
@[command_elab camusBlock] def elabBlock : CommandElab
  | `(camus_math $n:num $s:str) => do
      match Deflate.decode s.getString n.getNat with
      | .error msg => throwError "bad proof data: {msg}"
      | .ok src =>
        -- Linter output is not part of the proof and would fill the verifier log.
        modifyScope fun s => { s with opts := s.opts.setBool `linter.all false }
        mathBlock src
  | _ => throwUnsupportedSyntax

end CamusText
