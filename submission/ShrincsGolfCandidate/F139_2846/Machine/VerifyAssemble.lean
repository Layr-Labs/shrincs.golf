import ShrincsGolfCandidate.F139_2846.Machine.VerifyAfterTail
import ShrincsGolfCandidate.F139_2846.Machine.VerifyProof

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAssemble

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Wire
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyInputs (Loaded)

def DecodeRun (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) (budget : Nat) : Prop :=
  ∀ s : MachineState, s.pc = verify_pc_unpack_signature → s.getReg .x2 = VerifyStart.stack →
    s.getReg .x1 = 0x1050#64 → s.getMem (VerifyStart.stack + 264#64) = 0x1008#64 →
    Loaded s msg pk raw →
    ∃ steps cycles t, steps ≤ budget ∧ cycles ≤ budget ∧ Steps verifyImage s steps cycles t ∧
      t.pc = 0x1050#64 ∧ t.getReg .x2 = VerifyStart.stack ∧
      t.getMem (VerifyStart.stack + 264#64) = 0x1008#64 ∧ Loaded t msg pk raw ∧
      let sig := WireCodec.decodeSig raw
      t.getReg .x10 = (if sig.validTail then 1#64 else 0#64) ∧
        (sig.validTail = true → WireSlots.At t (sigParts sig))

def AcceptedRun (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) (budget : Nat) : Prop :=
  let sig := WireCodec.decodeSig raw
  ∀ s : MachineState, ∀ a : BitVec 256, hmsgValid a = true → s.pc = 0x108c#64 → AnswerAt s a →
    s.getReg .x2 = VerifyStart.stack → s.getReg .x22 = 1#64 →
    s.getMem (VerifyStart.stack + 264#64) = 0x1008#64 →
    Loaded s msg pk raw → WireSlots.At s (sigParts sig) →
    SimRun verifyImage s (VerifyIdeal.afterMessage pk sig a) budget (VerifyAfterTail.Halts budget)

/-- Assemble the entry, two early-rejection paths, and the message query.
    The decoder and the accepted BGS/hypertree path supply their own simulations. -/
theorem refinement_when_valid (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) (dBudget aBudget : Nat)
    (hbudget : dBudget + aBudget + 219 ≤ 569199)
    (decode : DecodeRun msg pk raw dBudget)
    (accept : (WireCodec.decodeSig raw).validTail = true → AcceptedRun msg pk raw aBudget) :
    VerifyProof.Refinement msg pk raw := by
  let sig : Sig := WireCodec.decodeSig raw
  obtain ⟨entry, hEntry, hPc, hSp, hRa, hSave, hFrame, hLoaded⟩ := VerifyStart.start msg pk raw
  have heLoaded := hLoaded.of_frame hFrame (by decide) (by decide) (by decide)
  obtain ⟨ds, dc, t, hds, hdc, hDecode, htPc, htSp, htSave, htLoaded, ha0, htSig⟩ :=
    decode entry hPc hSp hRa hSave heLoaded
  have hs := hEntry.trans hDecode
  apply VerifyProof.refinement_of_run
  change SimRun verifyImage _ (VerifyIdeal.verify msg pk sig) 569199 _
  unfold VerifyIdeal.verify
  by_cases hv : sig.validTail = true
  · have hn : t.getReg .x10 ≠ 0#64 := by
      change t.getReg .x10 = (if sig.validTail then 1#64 else 0#64) at ha0
      rw [ha0, if_pos hv]
      decide
    obtain ⟨u, htu, huPc, huCode, huRegs, huMem⟩ := VerifyFinish.afterUnpack t htPc
    rw [if_neg hn] at huPc
    have huSp := (huRegs .x2 (by decide)).trans htSp
    have huSave : u.getMem (VerifyStart.stack + 264#64) = 0x1008#64 := by
      simpa only [MachineState.getMem, huMem] using htSave
    have huSig : WireSlots.At u (sigParts sig) :=
      (htSig hv).of_mem (fun a _ _ => by simp only [MachineState.getMem, huMem])
    have huLoaded := htLoaded.of_mem huMem
    have hmsg := VerifyAfterTail.run u msg pk sig aBudget huPc huSp huLoaded.data huCode huSave huSig
      (huLoaded.message 0) (huLoaded.message 1) (huLoaded.message 2) (huLoaded.message 3)
      (by
        intro v a hValid hvPc hvAnswer hvReg hvMem hvSig
        have hvLoaded := huLoaded.of_frame hvMem (by decide) (by decide) (by decide)
        exact accept hv v a hValid hvPc hvAnswer
          ((hvReg .x2 (by decide)).trans huSp) ((hvReg .x22 (by decide)).trans huCode)
          ((hvMem _ (by decide)).trans huSave) hvLoaded hvSig)
    simp only [hv, Bool.not_true, Bool.false_eq_true, if_false]
    refine (SimRun.steps_then (hs.trans htu) hmsg).conseq (by omega) ?_
    rintro v ok c ⟨c', ⟨hf, h0, ha, hc⟩, _, rfl⟩ _
    refine ⟨hf, h0, ha, ?_⟩
    simp only [ExecCost.add]
    omega
  · have hz : t.getReg .x10 = 0#64 := by
      change t.getReg .x10 = (if sig.validTail then 1#64 else 0#64) at ha0
      rw [ha0, if_neg hv]
    have hFalse : sig.validTail = false := Bool.eq_false_iff.mpr hv
    obtain ⟨u, htu, huFetch, hu0, huCode⟩ := VerifyFinish.rejectUnpack t htPc hz htSp htSave
    simp only [hFalse, Bool.not_false, if_true]
    refine (SimRun.of_steps_val false (hs.trans htu)).conseq (by omega) ?_
    rintro t ok cost ⟨rfl, rfl, rfl⟩ _
    exact ⟨huFetch, hu0, huCode, by dsimp only; omega⟩

theorem refinement (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) (dBudget aBudget : Nat)
    (hbudget : dBudget + aBudget + 219 ≤ 569199)
    (decode : DecodeRun msg pk raw dBudget) (accept : AcceptedRun msg pk raw aBudget) :
    VerifyProof.Refinement msg pk raw :=
  refinement_when_valid msg pk raw dBudget aBudget hbudget decode (fun _ => accept)

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAssemble
