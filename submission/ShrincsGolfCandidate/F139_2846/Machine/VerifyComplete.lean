import ShrincsGolfCandidate.F139_2846.Machine.VerifyGlue
import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtMain

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyComplete

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Wire
open ShrincsGolfCandidate.F139_2846.Machine.Images

private theorem ht_phase_spec : VerifyGlue.HtPhaseSpec := by
  intro s pk sig d payload child h
  exact VerifyAccHtMain.ht_and_top_spec s pk d.pos.val payload sig child d.pos.isLt h.payloadBound
    { stackReg := h.stack
      saved := h.savedReturn
      key := h.key
      data := h.data
      slots := h.slots
      counterBounds := h.counterBounds
      position := h.position
      payloadWord := h.payloadWord
      pc := h.pc_eq
      index := h.layer
      answerPtr := h.answerReg
      mask := h.mask
      answerSlot := h.answerPtr
      headerSlot := h.keyPtr
      child0 := h.child0
      child1 := h.child1
      child2 := h.child2
      child3 := h.child3 }

theorem verify_output :
    ∀ (h : Hash) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES),
      (evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).output =
        if verifyWireF h pk msg raw then some () else none :=
  VerifyGlue.verify_output ht_phase_spec

theorem verify_cycles :
    ∀ (h : Hash) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES),
      (evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).cycles ≤ 569200 :=
  VerifyGlue.verify_cycles ht_phase_spec

theorem verify_compressions :
    ∀ (h : Hash) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES),
      (evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).compressions ≤ VERIFY_COMPS :=
  VerifyGlue.verify_compressions ht_phase_spec

theorem verify_calls :
    ∀ (h : Hash) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES),
      Spec.verifyWireCallsF h msg raw ≤ Spec.hashCalls h (submission.run .verify (msg, pk, raw)) :=
  VerifyGlue.verify_calls ht_phase_spec

theorem verify_bounded :
    ∀ (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES),
      AllQueriesBounded (submission.run .verify (msg, pk, raw)) :=
  VerifyGlue.verify_bounded ht_phase_spec

end ShrincsGolfCandidate.F139_2846.Machine.VerifyComplete
