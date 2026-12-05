import ShrincsGolfCandidate.V3.VerifyRun
import ShrincsGolfCandidate.V3.VerifyQueries

namespace ShrincsGolfCandidate.V3.VerifyRefinement

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon Requests Spec BgsCode

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem verify_output (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2933) :
    (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).output =
      if Spec.v3VerifyShortF h msg pk (Selective2940.widen sig) then some () else none :=
  VerifyRun.output_eq h msg pk sig

theorem verify_cycles (h : Hash) (input : Input Images.submission.sizes .verify) :
    (evalWithAnswerFn h (Images.submission.run .verify input)).cycles ≤ 586600 := by
  obtain ⟨msg, pk, sig⟩ := input
  exact VerifyRun.cycles_le h msg pk sig

theorem verify_compressions (h : Hash) (input : Input Images.submission.sizes .verify) :
    (evalWithAnswerFn h (Images.submission.run .verify input)).compressions ≤ 2405 := by
  obtain ⟨msg, pk, sig⟩ := input
  exact VerifyRun.compressions_le h msg pk sig

theorem verify_calls (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2933) :
    Security.verifyShortCallsF h msg (Selective2940.widen sig) ≤
      Spec.hashCalls h (Images.submission.run .verify (msg, pk, sig)) :=
  VerifyRun.calls_le h msg pk sig

theorem verify_queries_bounded (input : Input Images.submission.sizes .verify) :
    Spec.AllQueriesBounded (Images.submission.run .verify input) :=
  VerifyQueries.verify_queries_bounded input

end ShrincsGolfCandidate.V3.VerifyRefinement
