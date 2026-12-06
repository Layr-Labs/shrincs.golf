import ShrincsGolfCandidate.F139_2846.Machine.VerifyMessage
import ShrincsGolfCandidate.F139_2846.Machine.VerifyIdeal
import ShrincsGolfCandidate.F139_2846.Machine.WireSlots

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAfterTail

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Wire
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)

def Halts (budget : Nat) (s : MachineState) (accepted : Bool) (cost : ExecCost) : Prop :=
  fetch verifyImage s = some (.base .ECALL) ∧ s.getReg .x5 = 1#64 ∧
    s.getReg .x10 = (if accepted then 0#64 else 1#64) ∧ cost.cycles ≤ budget

/-- Connect the decoded signature to the verifier's message query. The
    accepted path supplies the simulation of BGS, hypertree and top-root checks. -/
theorem run (s : MachineState) (msg : Message) (pk : PublicKey) (sig : Sig) (budget : Nat)
    (hpc : s.pc = 0x1058#64) (hsp : s.getReg .x2 = VerifyStart.stack)
    (hro : RodataAt verifyImage s)
    (hcode : s.getReg .x22 = 1#64) (hret : s.getMem (VerifyStart.stack + 264#64) = 0x1008#64)
    (hSig : WireSlots.At s (sigParts sig))
    (hm0 : s.getMem 48#64 = msg.extractLsb' 0 64)
    (hm1 : s.getMem 56#64 = msg.extractLsb' 64 64)
    (hm2 : s.getMem 64#64 = msg.extractLsb' 128 64)
    (hm3 : s.getMem 72#64 = msg.extractLsb' 192 64)
    (body : ∀ t a, hmsgValid a = true → t.pc = 0x108c#64 → AnswerAt t a →
      RegsPreserved VerifyMessage.clobbers s t → MemEqOutside VerifyMessage.workRanges s t →
      WireSlots.At t (sigParts sig) →
      SimRun verifyImage t (VerifyIdeal.afterMessage pk sig a) budget (Halts budget)) :
    SimRun verifyImage s (qQuery (reqHMsgFolded sig.salt msg) >>= VerifyIdeal.afterMessage pk sig)
      (70 + budget) (Halts (199 + budget)) := by
  obtain ⟨hs0, hs1, hs2⟩ := hSig.salt
  have hm := VerifyMessage.checked s sig.salt msg hpc hsp hro hcode hret hs0 hs1 hs2 hm0 hm1 hm2 hm3
  have h := hm.bind (ideal₂ := VerifyIdeal.afterMessage pk sig) (m₂ := budget) (by
    rintro t a c ⟨_, _, _, hPath⟩ _
    by_cases ha : hmsgValid a = true
    · rw [if_pos ha] at hPath
      obtain ⟨hp, hAnswer, hreg, hmem⟩ := hPath
      exact body t a ha hp hAnswer hreg hmem (hSig.of_frame hmem (by decide))
    · rw [if_neg ha] at hPath
      obtain ⟨hf, ht0, ha0⟩ := hPath
      have hFalse : hmsgValid a = false := Bool.eq_false_iff.mpr ha
      simp only [VerifyIdeal.afterMessage, hFalse, Bool.not_false, if_true]
      refine (SimRun.of_steps_val false (Steps.refl t)).conseq (Nat.zero_le _) ?_
      rintro u b cost ⟨rfl, rfl, rfl⟩ _
      exact ⟨hf, ht0, ha0, Nat.zero_le _⟩)
  refine h.conseq le_rfl ?_
  rintro t b c ⟨_, _, c₁, c₂, ⟨hCyc, _, _, _⟩, _, ⟨hf, ht0, ha0, hBody⟩, _, rfl⟩ _
  exact ⟨hf, ht0, ha0, Nat.add_le_add hCyc hBody⟩

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAfterTail
