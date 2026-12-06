import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsMain
import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeRun

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyGlue

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Wire
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base

/-- The hypertree and top-tree simulation from the BGS exit to HALT. -/
def HtPhaseSpec : Prop :=
  ∀ (s : MachineState) (pk : PublicKey) (sig : Sig) (d : HMsgDecoded)
    (payload : Nat) (child : BitVec 256),
    VerifyAccBgsMain.PhaseExit s pk sig d payload child →
    SimRun verifyImage s (VerifyHtIdeal.verify pk d.pos.val payload child sig)
      407000 (VerifyAfterTail.Halts 407000)

/-- Continue after the message check has accepted. The message gate in
    `VerifyAfterTail.run` handles the invalid-answer branch before this entry. -/
theorem accepted_run (hHt : HtPhaseSpec) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES)
    (hv : (WireCodec.decodeSig raw).validTail = true) :
    VerifyAssemble.AcceptedRun msg pk raw 533000 := by
  intro s a ha hpc hAnswer hsp hcode hsaved hloaded hslots
  simp only [VerifyIdeal.afterMessage, ha, Bool.not_true, Bool.false_eq_true, if_false]
  have hbgs := (VerifyAccBgsMain.bgs_phase_after_message msg pk raw s a hv ha hpc hAnswer
    hsp hcode hsaved hloaded hslots).2
  refine hbgs.bind_accumulate (m₂ := 407000) ?_
  intro t child c₁ ht _
  refine (hHt t pk (WireCodec.decodeSig raw) (decodeHMsg a) (hmsgPayload a) child ht.1).conseq
    le_rfl ?_
  rintro u ok c₂ ⟨hf, h5, h10, hcy⟩ _
  exact ⟨hf, h5, h10, Nat.add_le_add ht.2.1 hcy⟩

theorem refinement (hHt : HtPhaseSpec) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    VerifyProof.Refinement msg pk raw :=
  VerifyAssemble.refinement_when_valid msg pk raw 35328 533000 (by decide)
    (VerifyDecodeRun.decode msg pk raw) (accepted_run hHt msg pk raw)

theorem verify_output (hHt : HtPhaseSpec) :
    ∀ (h : Hash) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES),
      (evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).output =
        if verifyWireF h pk msg raw then some () else none :=
  fun h msg pk raw => VerifyProof.output_of_refinement h msg pk raw (refinement hHt msg pk raw)

theorem verify_cycles (hHt : HtPhaseSpec) :
    ∀ (h : Hash) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES),
      (evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).cycles ≤ 569200 :=
  fun h msg pk raw => VerifyProof.cycles_of_refinement h msg pk raw (refinement hHt msg pk raw)

theorem verify_compressions (hHt : HtPhaseSpec) :
    ∀ (h : Hash) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES),
      (evalWithAnswerFn h (submission.run .verify (msg, pk, raw))).compressions ≤ VERIFY_COMPS :=
  fun h msg pk raw => VerifyProof.compressions_of_refinement h msg pk raw (refinement hHt msg pk raw)

theorem verify_calls (hHt : HtPhaseSpec) :
    ∀ (h : Hash) (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES),
      Spec.verifyWireCallsF h msg raw ≤ Spec.hashCalls h (submission.run .verify (msg, pk, raw)) :=
  fun h msg pk raw => VerifyProof.calls_of_refinement h msg pk raw (refinement hHt msg pk raw)

theorem verify_bounded (hHt : HtPhaseSpec) :
    ∀ (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES),
      AllQueriesBounded (submission.run .verify (msg, pk, raw)) :=
  fun msg pk raw => VerifyProof.bounded_of_refinement msg pk raw (refinement hHt msg pk raw)

end ShrincsGolfCandidate.F139_2846.Machine.VerifyGlue
