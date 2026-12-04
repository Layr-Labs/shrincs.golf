import ShrincsGolfCandidate.V3.VerifyRun
import ShrincsGolfCandidate.V3.VerifyQueries

namespace ShrincsGolfCandidate.V3.VerifyRefinement

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon Requests Spec BgsCode

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

theorem verify_output (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2940) :
    (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).output =
      if Spec.v3VerifyRecF h msg pk (Spec.decodeSig (Selective2940.widen sig)) then some () else none :=
  VerifyRun.output_eq h msg pk sig

theorem verify_cycles (h : Hash) (input : Input Images.submission.sizes .verify) :
    (evalWithAnswerFn h (Images.submission.run .verify input)).cycles ≤ 588000 := by
  obtain ⟨msg, pk, sig⟩ := input
  exact VerifyRun.cycles_le h msg pk sig

theorem verify_compressions (h : Hash) (input : Input Images.submission.sizes .verify) :
    (evalWithAnswerFn h (Images.submission.run .verify input)).compressions ≤ 2411 := by
  obtain ⟨msg, pk, sig⟩ := input
  exact VerifyRun.compressions_le h msg pk sig

theorem verify_calls (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes 2940) :
    Spec.verifyRecCallsF h msg (Spec.decodeSig (Selective2940.widen sig)) ≤
      Spec.hashCalls h (Images.submission.run .verify (msg, pk, sig)) :=
  VerifyRun.calls_le h msg pk sig

theorem verify_queries_bounded (input : Input Images.submission.sizes .verify) :
    Spec.AllQueriesBounded (Images.submission.run .verify input) := VerifyQueries.verify_queries_bounded input

end ShrincsGolfCandidate.V3.VerifyRefinement
