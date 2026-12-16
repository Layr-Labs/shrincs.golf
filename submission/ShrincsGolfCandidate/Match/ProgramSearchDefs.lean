-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.ProgramDefs
import ShrincsGolfCandidate.Match.BudGen
import ShrincsGolfCandidate.Match.SearchUP
import ShrincsGolfCandidate.S2795.Transfer

/-! Program refinement with explicit search implementations. -/
namespace ShrincsGolfCandidate.S2769.Top
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2769.Red (Sizes69)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open ShrincsGolfCandidate.S2795.Transfer (calls)

/-- `idealProgram` with the searches `S` and `U`. -/
def idealProgramS (S : SearchFn) (U : WordFn) : (p : Program) → Input Sizes69 p → OracleComp HashSpec (Option (Output Sizes69 p))
  | .keygen, sk => some <$> keygenIdealS S sk
  | .sign, (sk, msg) => signIdealS S U sk msg
  | .verify, (msg, pk, sig) => (fun ok => if ok then some () else none) <$> verifyIdeal pk msg sig

/-- Output, compressions, calls and termination of one program. -/
def ProgOkS (S : SearchFn) (U : WordFn) (layout : Layout) (image : Program → Riscv.Image) (p : Program) : Prop := ∀ (h : Hash) (input : Input Sizes69 p),
  let r := evalWithAnswerFn h ((sub69 layout image).run p input)
  r.output = evalWithAnswerFn h (idealProgramS S U p input) ∧ r.compressions = compBlocks h (idealProgramS S U p input) ∧
    calls h ((sub69 layout image).run p input) = calls h (idealProgramS S U p input) ∧ r.cycles < CYCLE_LIMIT

/-- **What the program proofs must show**, for each of the three programs. -/
abbrev ProgOkP := ProgOkS searchP (againU fullUP)

end ShrincsGolfCandidate.S2769.Top
