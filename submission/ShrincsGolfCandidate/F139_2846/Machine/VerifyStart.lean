import ShrincsGolfCandidate.F139_2846.Machine.VerifyInputs
import ShrincsGolfCandidate.F139_2846.Machine.EntryProof

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyStart

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base

set_option maxRecDepth 8000
set_option maxHeartbeats 75000

attribute [local irreducible] verifyRodataBytes initialState
abbrev stack : Word := 0xfdee80#64

private def prologueCode := (verifyCode.drop 4).take 16

private theorem prologueCodeAt : CodeAt verifyImage 0x1010#64 prologueCode :=
  verify_codeAt_slice 4 16 (by rw [verifyCode_length]; decide)

private def frameStart : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c verifyDataBase) }

shrincs_block prologueBlock := symRunAux {} prologueCode 0x1010#64 17 frameStart

private theorem frameStart_eq (s : MachineState) (hpc : s.pc = 0x1010#64)
    (hsp : s.getReg .x2 = verifyDataBase) : frameStart.toState s 0x1010#64 = s := by
  refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hsp.symm

private theorem frameStores :
    prologueBlock.res.st.mem.all (fun kv =>
      kv.1.base.isNone && decide (stack.toNat ≤ kv.1.off.toNat ∧ kv.1.off.toNat < verifyDataBase.toNat)) =
        true := rfl

private theorem prologue (s : MachineState) (hpc : s.pc = 0x1010#64)
    (hsp : s.getReg .x2 = verifyDataBase) :
    ∃ t, Steps verifyImage s 16 16 t ∧ t.pc = verify_pc_unpack_signature ∧
      t.getReg .x2 = stack ∧ t.getReg .x1 = 0x1050#64 ∧
      t.getMem (stack + 264#64) = s.getReg .x1 ∧
      MemEqOutside [(stack.toNat, verifyDataBase.toNat)] s t := by
  let t := prologueBlock.res.toState s
  have ho : ∀ o ∈ prologueBlock.res.st.obl, o.holds s := by simp [prologueBlock.res]
  have hs := (symRunAux_sound {} verifyImage s prologueCode 0x1010#64 17 frameStart prologueBlock.res
    prologueBlock prologueCodeAt ho).1
  rw [frameStart_eq s hpc hsp] at hs
  refine ⟨t, hs, rfl, rfl, rfl, rfl, ?_⟩
  apply SymState.memEqOutside
  intro kv hk addr hAddr he
  have hdisj := hAddr (stack.toNat, verifyDataBase.toNat) (by simp)
  have hc := List.all_eq_true.mp frameStores kv hk
  obtain ⟨hb, hr⟩ := (Bool.and_eq_true _ _).mp hc
  have hb' : kv.1.base = none := by simpa using hb
  have hout := of_decide_eq_true hr
  rw [show kv.1.eval s = kv.1.off by simp [Addr.eval, hb']] at he
  rw [he] at hdisj
  exact hdisj.elim (fun h => (Nat.not_lt_of_ge hout.1) h) (fun h => (Nat.not_le_of_lt hout.2) h)

/-- Enter the signature decoder with the verifier's original loader memory
    preserved below its stack frame and throughout the read-only region. -/
theorem start (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES) :
    let s := initialState submission .verify (msg, pk, raw)
    ∃ t, Steps verifyImage s 18 18 t ∧ t.pc = verify_pc_unpack_signature ∧
      t.getReg .x2 = stack ∧ t.getReg .x1 = 0x1050#64 ∧
      t.getMem (stack + 264#64) = 0x1008#64 ∧
      MemEqOutside [(stack.toNat, verifyDataBase.toNat)] s t ∧ VerifyInputs.Loaded s msg pk raw := by
  dsimp only
  obtain ⟨hpc, hsp, hLoaded⟩ := VerifyInputs.initial msg pk raw
  obtain ⟨u, hentry, huPc, huRa, huSp, huMem⟩ := EntryProof.enter .verify (initialState submission .verify (msg, pk, raw)) hpc
  obtain ⟨t, hst, htPc, htSp, htRa, htSaved, htFrame⟩ := prologue u huPc (huSp.trans hsp)
  refine ⟨t, hentry.trans hst, htPc, htSp, htRa, htSaved.trans huRa, ?_, hLoaded⟩
  intro a ha
  rw [htFrame a ha]
  simp only [MachineState.getMem, huMem]

end ShrincsGolfCandidate.F139_2846.Machine.VerifyStart
