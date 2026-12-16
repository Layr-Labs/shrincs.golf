-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.CorrectProof

/-! # Signatures of the ideal signer verify (`Correct.lean`). Lane `correct`. -/

namespace ShrincsGolfCandidate.S2795.Scheme

open ShrincsGolf OracleComp OracleSpec

/-- Every signature that the signer returns is accepted (`CorrectProof.lean`). -/
theorem verify_sign (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig) (hs : evalWithAnswerFn h (signIdeal sk msg) = some sig) :
    evalWithAnswerFn h (verifyIdeal (evalWithAnswerFn h (keygenIdeal sk)) msg sig) = true :=
  Correct.verify_sign_proof h sk msg sig hs

end ShrincsGolfCandidate.S2795.Scheme
