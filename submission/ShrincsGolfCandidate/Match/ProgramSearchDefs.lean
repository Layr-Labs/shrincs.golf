import ShrincsGolfCandidate.Match.ProgramDefs
import ShrincsGolfCandidate.Match.BudGen
import ShrincsGolfCandidate.Match.SearchUP
import ShrincsGolfCandidate.S2795.Transfer
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Top
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2769.Red (Sizes69)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open ShrincsGolfCandidate.S2795.Transfer (calls)
def idealProgramS (S : SearchFn) (U : WordFn) : (p : Program) → Input Sizes69 p → OracleComp HashSpec (Option (Output Sizes69 p))
  | .keygen, sk => some <$> keygenIdealS S sk
  | .sign, (sk, msg) => signIdealS S U sk msg
  | .verify, (msg, pk, sig) => (fun ok => if ok then some () else none) <$> verifyIdeal pk msg sig
def ProgOkS (S : SearchFn) (U : WordFn) (layout : Layout) (image : Program → Riscv.Image) (p : Program) : Prop := ∀ (h : Hash) (input : Input Sizes69 p),
  let r := evalWithAnswerFn h ((sub69 layout image).run p input)
  r.output = evalWithAnswerFn h (idealProgramS S U p input) ∧ r.compressions = compBlocks h (idealProgramS S U p input) ∧
    calls h ((sub69 layout image).run p input) = calls h (idealProgramS S U p input) ∧ r.cycles < CYCLE_LIMIT
abbrev ProgOkP := ProgOkS searchP (againU fullUP)
end ShrincsGolfCandidate.S2769.Top
