import ShrincsGolfCandidate.V3.VerifyRun

/-!
# R2a verifier refinement exports (`S = 2921`)

Thin wrapper around `VerifyRun` exporting the verifier output, cycle, compression, call-count,
query-bound, and carry-cleared theorems in the interface consumed by `R2a.Security` and
`Solution.lean`.
-/

namespace ShrincsGolfCandidate.V3.VerifyRefinement

open ShrincsGolf
open ShrincsGolfCandidate.V3

theorem verify_output (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes Images.SIG_BYTES) :
    (evalWithAnswerFn h (Images.submission.run .verify (msg, pk, sig))).output =
      if (decide (UnpackSpec.canonical sig) &&
          R2a.Spec.v3VerifyStructF h msg pk (R2aSigWire.decodeSig sig)) = true
        then some () else none :=
  VerifyRun.output_eq h msg pk sig

theorem verify_cycles (h : Hash) (input : Input Images.submission.sizes .verify) :
    (evalWithAnswerFn h (Images.submission.run .verify input)).cycles ≤ 584200 := by
  obtain ⟨msg, pk, sig⟩ := input
  exact VerifyRun.cycles_le h msg pk sig

theorem verify_compressions (h : Hash) (input : Input Images.submission.sizes .verify) :
    (evalWithAnswerFn h (Images.submission.run .verify input)).compressions ≤ 2389 := by
  obtain ⟨msg, pk, sig⟩ := input
  exact VerifyRun.compressions_le h msg pk sig

theorem verify_calls (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes Images.SIG_BYTES) :
    (if decide (UnpackSpec.canonical sig) then
      R2a.Spec.verifyCallsF h msg (R2aSigWire.decodeSig sig) else 0) ≤
      R2a.Spec.hashCalls h (Images.submission.run .verify (msg, pk, sig)) := by
  have hc := VerifyRun.calls_le h msg pk sig
  by_cases hcan : UnpackSpec.canonical sig
  · simp [hcan] at hc ⊢; exact hc
  · simp [hcan]

theorem verify_queries_bounded (input : Input Images.submission.sizes .verify) :
    R2a.Spec.AllQueriesBounded (Images.submission.run .verify input) := by
  obtain ⟨msg, pk, sig⟩ := input
  exact VerifyRun.queries_bounded msg pk sig

theorem decodeSig_cleared (sig : Bytes Images.SIG_BYTES) :
    R2a.Spec.CarryCleared (R2aSigWire.decodeSig sig) :=
  VerifyRun.decodeSig_cleared sig

end ShrincsGolfCandidate.V3.VerifyRefinement
