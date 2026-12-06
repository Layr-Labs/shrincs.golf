import ShrincsGolfCandidate.F139_2846.Machine.VerifyTailMemory
import ShrincsGolfCandidate.F139_2846.Machine.VerifyStart

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base

set_option maxRecDepth 8000

abbrev stack : Word := VerifyStart.stack - 464#64
abbrev limbs : Word := stack + 184#64
abbrev count : Word := stack + 4#64
abbrev digits : Word := stack + 11#64
abbrev savedReturn : Word := stack + 456#64
abbrev frameRange : List (Nat × Nat) := [(stack.toNat, VerifyStart.stack.toNat)]

private def startState : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c VerifyStart.stack) }

private def endState : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c stack) }

shrincs_block decoderEntry := symRunAux {} verify_block_1458 0x1458#64 23 startState
shrincs_block decoderReturn := symRunAux {} verify_block_1a24 0x1a24#64 16 endState

private theorem start_eq (s : MachineState) (hpc : s.pc = 0x1458#64)
    (hsp : s.getReg .x2 = VerifyStart.stack) :
    startState.toState s 0x1458#64 = s := by
  refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hsp.symm

private theorem end_eq (s : MachineState) (hpc : s.pc = 0x1a24#64) (hsp : s.getReg .x2 = stack) :
    endState.toState s 0x1a24#64 = s := by
  refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hsp.symm

private theorem entry_frame (s : MachineState) :
    MemEqOutside frameRange s (decoderEntry.res.toState s) := by
  apply SymState.memEqOutside
  intro kv hk p hp
  have hp' := hp (stack.toNat, VerifyStart.stack.toNat) (by simp)
  have hc : decoderEntry.res.st.mem.all (fun kv =>
      kv.1.base.isNone && decide (stack.toNat ≤ kv.1.off.toNat ∧ kv.1.off.toNat < VerifyStart.stack.toNat)) =
        true := rfl
  obtain ⟨hb, hr⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hc kv hk)
  have hb' : kv.1.base = none := by simpa using hb
  obtain ⟨hl, hh⟩ := of_decide_eq_true hr
  rw [show kv.1.eval s = kv.1.off by simp [Addr.eval, hb']]
  intro he
  rw [he] at hp'
  omega

/-- Save the caller frame and initialize the limb count before loading
    the first 43 full input words and the final two-byte word. -/
theorem enter (s : MachineState) (hpc : s.pc = verify_pc_unpack_signature)
    (hsp : s.getReg .x2 = VerifyStart.stack) :
    ∃ t, Steps verifyImage s 22 22 t ∧ t.pc = 0x14b0#64 ∧ t.getReg .x2 = stack ∧
      t.getReg .x10 = 0#64 ∧ t.getReg .x11 = -1#64 ∧ t.getReg .x12 = 43#64 ∧
      t.getReg .x13 = limbs ∧ t.getReg .x20 = 0xffffffff#64 ∧
      t.getWord32 count = 44#32 ∧ t.getMem savedReturn = s.getReg .x1 ∧ MemEqOutside frameRange s t := by
  let t := decoderEntry.res.toState s
  have ho : ∀ o ∈ decoderEntry.res.st.obl, o.holds s := by simp [decoderEntry.res]
  have hs := (symRunAux_sound {} verifyImage s verify_block_1458 0x1458#64 23 startState decoderEntry.res
    decoderEntry codeAt_verify_block_1458 ho).1
  rw [start_eq s hpc hsp] at hs
  refine ⟨t, hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, entry_frame s⟩
  change extractWord32 (replaceWord32 (s.getMem stack) 1 44#32) 1 = 44#32
  have hm := VerifyTailMemory.word32_same s (s.setWord32 count 44#32) count 44#32 rfl
  exact hm

/-- Return the decoder result with its original stack pointer restored. -/
theorem finish (s : MachineState) (hpc : s.pc = 0x1a24#64) (hsp : s.getReg .x2 = stack)
    (hret : s.getMem savedReturn = 0x1050#64) :
    ∃ t, Steps verifyImage s 15 15 t ∧ t.pc = 0x1050#64 ∧ t.getReg .x2 = VerifyStart.stack ∧
      t.getReg .x10 = s.getReg .x10 ∧ t.mem = s.mem := by
  let t := decoderReturn.res.toState s
  have ho : ∀ o ∈ decoderReturn.res.st.obl, o.holds s := by simp [decoderReturn.res]
  have hs := (symRunAux_sound {} verifyImage s verify_block_1a24 0x1a24#64 16 endState decoderReturn.res
    decoderReturn codeAt_verify_block_1a24 ho).1
  rw [end_eq s hpc hsp] at hs
  refine ⟨t, hs, ?_, rfl, rfl, rfl⟩
  change s.getMem savedReturn &&& ~~~1#64 = _
  rw [hret]
  rfl

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame
