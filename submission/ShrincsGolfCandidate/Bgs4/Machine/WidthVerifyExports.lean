import ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyTop
import ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyReady
import ShrincsGolfCandidate.Bgs4.WidthPublicCost
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyExports
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Rv Base Wire Codebook Scheme WidthImages Security.FiniteTable
open private run_verify_eval_fields calls_run_verify from ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
set_option maxRecDepth 16000
set_option maxHeartbeats 900000

theorem execSim (full : WidthVerifyTop.Forest) (input : Input submission.sizes .verify) :
    ExecSim (fun e res blks _calls=>
      (if e.exit=.success then some () else none)=res ∧ e.compressions=blks ∧ e.cycles≤597800)
      (Riscv.execute verifyImage CYCLE_LIMIT (initialState submission .verify input)) (WidthPublic.verify input) := by
  rcases input with ⟨msg,pk,sig⟩
  apply (WidthVerifyTop.run WidthVerifyReady.view full msg pk sig).halt (by decide : 250000+1≤CYCLE_LIMIT)
  rintro t res c ⟨hf,halt,out,cy⟩ _
  refine ⟨hf,halt,?_,rfl,by change c.cycles+1≤597800; omega⟩
  by_cases z : t.getReg .x10=0#64 <;> simpa [z] using out

theorem output (full : WidthVerifyTop.Forest) (h : Hash) (input : Input submission.sizes .verify) :
    (evalWithAnswerFn h (submission.run .verify input)).output=evalWithAnswerFn h (WidthPublic.programs .verify input) := by
  rw [(run_verify_eval_fields h submission input).1];exact ((execSim full input).eval h).1

theorem compressions (full : WidthVerifyTop.Forest) (h : Hash) (input : Input submission.sizes .verify) :
    (evalWithAnswerFn h (submission.run .verify input)).compressions=compBlocks h (WidthPublic.programs .verify input) := by
  rw [(run_verify_eval_fields h submission input).2.1];exact ((execSim full input).eval h).2.1

theorem calls (full : WidthVerifyTop.Forest) (h : Hash) (input : Input submission.sizes .verify) :
    Security.FiniteTable.calls h (WidthPublic.programs .verify input)≤Security.FiniteTable.calls h (submission.run .verify input) := by
  rw [calls_run_verify];exact le_of_eq ((execSim full input).hashCalls_eq h).symm

theorem cycles (full : WidthVerifyTop.Forest) : submission.VerificationCycles 597800 := by
  intro h input;rw [(run_verify_eval_fields h submission input).2.2];exact ((execSim full input).eval h).2.2

theorem limit (full : WidthVerifyTop.Forest) : submission.VerificationCompressionLimit := by
  intro h input
  rw [compressions full h input]
  have b := WidthPublic.verify_cost h input
  change VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR*compBlocks h (WidthPublic.verify input) ≤ _
  exact (Nat.mul_le_mul_left _ b).trans (by decide)

theorem termination (full : WidthVerifyTop.Forest) (h : Hash) (input : Input submission.sizes .verify) :
    (evalWithAnswerFn h (submission.run .verify input)).cycles<CYCLE_LIMIT :=
  lt_of_le_of_lt (cycles full h input) (by decide)
end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyExports
