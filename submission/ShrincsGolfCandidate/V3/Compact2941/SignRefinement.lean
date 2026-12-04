import ShrincsGolfCandidate.V3.Selective2940Wire
import ShrincsGolfCandidate.V3.Compact2941.SignJoin
import ShrincsGolfCandidate.V3.Compact2941.SignSerializer

namespace ShrincsGolfCandidate.V3.Compact2941.SignRefinement
open ShrincsGolf ShrincsGolf.Riscv OracleComp

private theorem role (h : Hash) (sk : SecretKey) (msg : Message) : SignRole.Good h sk msg :=
  SignJoin.sign SignSerializer.saved h sk msg

theorem sign_output (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (SignImage.submission.run .sign (sk,msg))).output =
      (Spec.v3SignStructF h sk msg).bind (fun sig => Selective2940.reduceWire (Spec.encodeSig sig)) := (role h sk msg).1

theorem sign_compressions (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (SignImage.submission.run .sign (sk,msg))).compressions ≤ Spec.signCompBoundF h sk msg :=
  (role h sk msg).2.1

theorem sign_calls (h : Hash) (sk : SecretKey) (msg : Message) :
    Spec.signCallsF h sk msg ≤ Spec.hashCalls h (SignImage.submission.run .sign (sk,msg)) := (role h sk msg).2.2.1

theorem sign_cycles (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (SignImage.submission.run .sign (sk,msg))).cycles < CYCLE_LIMIT := (role h sk msg).2.2.2.1

theorem sign_calls_eq (h : Hash) (sk : SecretKey) (msg : Message) :
    Spec.hashCalls h (LongImages.submission.run .sign (sk,msg)) = Spec.hashCalls h (SignImage.submission.run .sign (sk,msg)) := (role h sk msg).2.2.2.2

end ShrincsGolfCandidate.V3.Compact2941.SignRefinement
