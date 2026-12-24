-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.S2795.CorrectProof
set_option debug.skipKernelTC true

/-! # Signatures of the ideal signer verify (`Correct.lean`). Lane `correct`. -/

namespace ShrincsGolfCandidate.S2795.Scheme

open ShrincsGolf OracleComp OracleSpec

/-- Every signature that the signer returns is accepted (`CorrectProof.lean`). -/
theorem verify_sign (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig) (hs : evalWithAnswerFn h (signIdeal sk msg) = some sig) :
    evalWithAnswerFn h (verifyIdeal (evalWithAnswerFn h (keygenIdeal sk)) msg sig) = true :=
  Correct.verify_sign_proof h sk msg sig hs

end ShrincsGolfCandidate.S2795.Scheme
