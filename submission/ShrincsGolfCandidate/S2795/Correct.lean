import ShrincsGolfCandidate.S2795.CorrectProof
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolf OracleComp OracleSpec
theorem verify_sign (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig) (hs : evalWithAnswerFn h (signIdeal sk msg) = some sig) :
    evalWithAnswerFn h (verifyIdeal (evalWithAnswerFn h (keygenIdeal sk)) msg sig) = true :=
  Correct.verify_sign_proof h sk msg sig hs
end ShrincsGolfCandidate.S2795.Scheme
