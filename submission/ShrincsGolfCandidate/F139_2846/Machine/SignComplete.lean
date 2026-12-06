import ShrincsGolfCandidate.F139_2846.Machine.SignCompletePartial
import ShrincsGolfCandidate.F139_2846.Machine.SignHtComplete

namespace ShrincsGolfCandidate.F139_2846.Machine.SignComplete

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Wire
open ShrincsGolfCandidate.F139_2846.Machine.Images

theorem sign_output (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (submission.run .sign (sk, msg))).output =
      (signStructF h sk msg).map WireCodec.encodeSig :=
  SignCompletePartial.sign_output SignHtComplete.ht_run_spec h sk msg

theorem sign_compressions (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (submission.run .sign (sk, msg))).compressions ≤ signCompBoundF h sk msg :=
  SignCompletePartial.sign_compressions SignHtComplete.ht_run_spec h sk msg

theorem sign_calls (h : Hash) (sk : SecretKey) (msg : Message) :
    signCallsF h sk msg ≤ Spec.hashCalls h (submission.run .sign (sk, msg)) :=
  SignCompletePartial.sign_calls SignHtComplete.ht_run_spec h sk msg

theorem sign_cycles (h : Hash) (sk : SecretKey) (msg : Message) :
    (evalWithAnswerFn h (submission.run .sign (sk, msg))).cycles < CYCLE_LIMIT :=
  SignCompletePartial.sign_cycles SignHtComplete.ht_run_spec h sk msg

theorem sign_bounded (sk : SecretKey) (msg : Message) :
    AllQueriesBounded (submission.run .sign (sk, msg)) :=
  SignCompletePartial.sign_bounded SignHtComplete.ht_run_spec sk msg

end ShrincsGolfCandidate.F139_2846.Machine.SignComplete
