import ShrincsGolfCandidate.F139_2846.Machine.VerifyAfterTail

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyBgsEntry

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)

set_option maxRecDepth 8000

abbrev decoded : Word := VerifyStart.stack + 72#64
abbrev payloadAddr : Word := VerifyStart.stack + 8#64
abbrev payloadRange : List (Nat × Nat) := [(payloadAddr.toNat, payloadAddr.toNat + 8)]

private def startState : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c VerifyStart.stack) }

shrincs_block toDecode := symRunAux {} verify_block_108c 0x108c#64 14 startState
shrincs_block toBgs := symRunAux {} verify_block_10c0 0x10c0#64 4 startState

private theorem start_eq (s : MachineState) (pc : Word) (hpc : s.pc = pc)
    (hsp : s.getReg .x2 = VerifyStart.stack) : startState.toState s pc = s := by
  refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hsp.symm

private theorem payloadWord (w : Word) :
    BinOp.eval (.w .remu) (w >>> 37) 110558#64 =
      BitVec.ofNat 64 (w.toNat / 2 ^ 37 % BGS_T_MSG) := by
  change (((w >>> 37).truncate 32 % 110558#32).signExtend 64) = _
  apply BitVec.eq_of_toNat_eq
  have hw := w.isLt
  have hr : ((w >>> 37).truncate 32 % 110558#32).toNat = w.toNat / 2 ^ 37 % BGS_T_MSG := by
    simp only [BitVec.toNat_umod, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    change w.toNat / 2 ^ 37 % 2 ^ 32 % 110558 = w.toNat / 2 ^ 37 % 110558
    rw [Nat.mod_eq_of_lt (by omega : w.toNat / 2 ^ 37 < 2 ^ 32)]
  have hm : ((w >>> 37).truncate 32 % 110558#32).msb = false := by
    rw [BitVec.msb_eq_decide, hr]
    exact decide_eq_false (by change ¬2 ^ 31 ≤ w.toNat / 2 ^ 37 % 110558; omega)
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm, BitVec.toNat_setWidth, hr, BitVec.toNat_ofNat]

abbrev entryClobbers : List Reg := [.x1, .x2, .x8, .x10, .x11, .x18, .x27]

/-- Retain the message payload for the top-root check and call the
    H_MSG decoder with its scratch address. -/
theorem enter (s : MachineState) (a : BitVec 256)
    (hpc : s.pc = 0x108c#64) (hsp : s.getReg .x2 = VerifyStart.stack) (ha : AnswerAt s a) :
    ∃ t, Steps verifyImage s 13 16 t ∧ t.pc = verify_pc_decode_hmsg ∧ t.getReg .x1 = 0x10c0#64 ∧
      t.getReg .x10 = decoded ∧ t.getMem payloadAddr = BitVec.ofNat 64 (hmsgPayload a) ∧
      AnswerAt t a ∧ MemEqOutside payloadRange s t ∧ RegsPreserved entryClobbers s t := by
  let t := toDecode.res.toState s
  have ho : ∀ o ∈ toDecode.res.st.obl, o.holds s := by simp [toDecode.res]
  have hs := (symRunAux_sound {} verifyImage s verify_block_108c 0x108c#64 14 startState
    toDecode.res toDecode codeAt_verify_block_108c ho).1
  rw [start_eq s _ hpc hsp] at hs
  have hf : MemEqOutside payloadRange s t := by
    apply SymState.memEqOutside
    intro kv hk p hp
    have hh := hp (payloadAddr.toNat, payloadAddr.toNat + 8) (by simp)
    simp only [toDecode.res, List.mem_singleton] at hk
    subst kv
    change p ≠ payloadAddr
    rintro rfl
    omega
  refine ⟨t, hs, rfl, rfl, rfl, ?_, ?_, hf, SymState.regsPreserved (st := toDecode.res.st) rfl s _⟩
  · change BinOp.eval (.w .remu) (s.getMem 0x1180#64 >>> 37) 110558#64 = _
    rw [ha.1, payloadWord]
    rfl
  · exact ⟨(hf _ (by decide)).trans ha.1, (hf _ (by decide)).trans ha.2.1,
      (hf _ (by decide)).trans ha.2.2.1, (hf _ (by decide)).trans ha.2.2.2⟩

theorem callBgs (s : MachineState) (hpc : s.pc = 0x10c0#64)
    (hsp : s.getReg .x2 = VerifyStart.stack) :
    ∃ t, Steps verifyImage s 3 3 t ∧ t.pc = verify_pc_bgs_verify ∧ t.getReg .x1 = 0x10cc#64 ∧
      t.getReg .x10 = decoded ∧ t.mem = s.mem ∧ RegsPreserved [.x1, .x2, .x10] s t := by
  let t := toBgs.res.toState s
  have ho : ∀ o ∈ toBgs.res.st.obl, o.holds s := by simp [toBgs.res]
  have hs := (symRunAux_sound {} verifyImage s verify_block_10c0 0x10c0#64 4 startState
    toBgs.res toBgs codeAt_verify_block_10c0 ho).1
  rw [start_eq s _ hpc hsp] at hs
  exact ⟨t, hs, rfl, rfl, rfl, rfl, SymState.regsPreserved (st := toBgs.res.st) rfl s _⟩

end ShrincsGolfCandidate.F139_2846.Machine.VerifyBgsEntry
