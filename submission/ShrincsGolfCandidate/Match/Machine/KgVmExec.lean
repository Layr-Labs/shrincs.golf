-- Modified 2026-12-15 for the follow-up entry: keygen stream re-encoded (operand order of commutative
-- operations chosen by the encoder, copy-with-step tags added, register slots renumbered); layout constants updated.
import ShrincsGolfCandidate.Match.Machine.KgVmSpec

section -- VmExec
/-!
# RV64IM Bytecode VM v2.4 Execution Verification (`VmExec.lean`)

Verifies `emuKeygenImage`'s 160-word VM interpreter loop (`PV 91 .. PV 159`):
- 7-bit direct handler word offsets (no JTAB table or `x19` register);
- `emu_ordinary_step`: any cold guest instruction in `kgGuestImage` is simulated
  in `≤ 30` host steps and `≤ 30` host cycles;
- `emu_ecall_pre`, `emu_hash_post`, `emu_hash_input_eq`: cold guest `ECALL` (`HASH`/`HALT`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.KgVm

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

/-! ### VM memory layout & `HostMatches kgUops64` invariant -/

private theorem uopCommutative_sound {op : BinOp} (h : uopCommutative op = true)
    (a b : Word) : op.eval a b = op.eval b a := by
  cases op <;> simp [uopCommutative] at h
  · exact BitVec.add_comm a b
  · exact BitVec.and_comm a b
  · exact BitVec.or_comm a b
  · exact BitVec.xor_comm a b
  · exact BitVec.mul_comm a b
  · apply BitVec.eq_of_toNat_eq
    change (rv64_mulhu a b).toNat = (rv64_mulhu b a).toNat
    simp only [ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.rv64_mulhu_toNat,
      Nat.mul_comm a.toNat b.toNat]

abbrev VM_UOPS : Word := 0xfd0000#64
abbrev VM_REGS : Word := 0xfd2e68#64

/-- Guest / VM-host correspondence invariant at `PC_VM_FETCH`. -/
structure HostMatches (uops : List (BitVec 64))
    (h g : MachineState) : Prop where
  pcH   : h.pc = PC_VM_FETCH
  s0H   : h.getReg .x8 = 0xfce000#64
  s1H   : h.getReg .x9 = VM_REGS
  s2H   : h.getReg .x18 = g.pc
  s4H   : h.getReg .x21 = PC_DECODE_LINK
  uopsH : ∀ (idx : Nat) (hi : idx < uops.length),
    h.getMem (VM_UOPS + BitVec.ofNat 64 (8 * idx)) = uops[idx]'hi
  regsH : ∀ r : Reg, h.getMem (VM_REGS + BitVec.ofNat 64 (8 * vmSlot r)) = g.getReg r
  memH  : ∀ a : Word, SafeWord a → h.getMem a = g.getMem a

private theorem safeWord_alignToDword {a : Word} (h : SafeWord a) : SafeWord (alignToDword a) := by
  have hal := alignToDword_toNat a
  rcases h with hlt | hge
  · left; omega
  · right; unfold VM_HI at *; omega

private theorem alignToDword_idemp (a : Word) : alignToDword (alignToDword a) = alignToDword a := by
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat, alignToDword_toNat]; omega

theorem setMem_getMem_ne (s : MachineState) {a b : Word} (v : Word) (hne : b ≠ a) :
    (s.setMem a v).getMem b = s.getMem b := by
  simp [MachineState.setMem, MachineState.getMem, hne]

private theorem setMem_getMem_self (s : MachineState) (a v : Word) : (s.setMem a v).getMem a = v := by
  simp [MachineState.setMem, MachineState.getMem]

private theorem vmSlot_lt (r : Reg) : vmSlot r < 32 := by
  cases r <;> decide

private theorem getReg_x0_eq_zero (s : MachineState) : s.getReg .x0 = 0#64 := rfl

theorem HostMatches.getByte_eq {uops h g} (hm : HostMatches uops h g)
    {a : Word} (ha : SafeWord a) : h.getByte a = g.getByte a := by
  unfold MachineState.getByte
  rw [hm.memH (alignToDword a) (safeWord_alignToDword ha)]

theorem HostMatches.read_eq {uops h g} (hm : HostMatches uops h g)
    (lk : LoadKind) {a : Word} (ha : SafeWord a) : lk.read h a = lk.read g a := by
  cases lk <;> simp only [LoadKind.read, MachineState.getWord32, MachineState.getHalfword,
    MachineState.getByte]
  · exact hm.memH a ha
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword ha)]
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword ha)]
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword ha)]
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword ha)]
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword ha)]
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword ha)]

theorem HostMatches.readBuffer_eq {uops h g} (hm : HostMatches uops h g)
    {base len : Nat} (hs : base + len ≤ VM_LO ∨ (VM_HI ≤ base ∧ base + len < 2 ^ 64)) :
    readBuffer h base len = readBuffer g base len := by
  unfold readBuffer
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < len := Finset.mem_range.mp hi
  have hlt : base + i < 2 ^ 64 := by
    rcases hs with h1 | ⟨_, h2⟩ <;> (simp only [VM_LO, VM_HI] at *; omega)
  have hsa : SafeWord (BitVec.ofNat 64 (base + i)) := by
    unfold SafeWord
    rw [bv_ofNat_toNat_of_lt hlt]
    rcases hs with h1 | ⟨h1, _⟩ <;> (simp only [VM_LO, VM_HI] at *; omega)
  rw [hm.getByte_eq hsa]

/-! ### Code slice & `shrincs_block` witnesses -/

theorem codeAt_vmKg : CodeAt emuKeygenImage 0x1000#64 vmKgCode :=
  ⟨by decide, by decide, by decide, List.prefix_rfl⟩

theorem vmBlk {cfg : Config} {k len fuel : Nat} {r : Result}
    (hrun : symRun cfg ((vmKgCode.drop k).take len) (PV k) fuel = some r)
    (h : k + len ≤ 151)
    (s : MachineState) (hpc : s.pc = PV k) (ho : r.obligs s) :
    Steps emuKeygenImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hrun (CodeAt.sub codeAt_vmKg k len h) s hpc ho

theorem vm_fetch_word (k : Nat) (w : BitVec 32) (hw : vmKgCode[k]? = some w)
    (s : MachineState) (hpc : s.pc = PV k) :
    fetch emuKeygenImage s = decodeInstruction w :=
  CodeAt.fetch_at codeAt_vmKg k w hw s hpc

private theorem Steps.of_micro {image : Image} {s t : MachineState} {i : Instruction} {m : Micro}
    (hf : fetch image s = some i) (hc : classify i = some m) (he : m.exec s = some t) :
    Steps image s 1 (instructionCycles i) t :=
  Steps.step hf ((classify_sound hc s).trans he) (Steps.refl t)

shrincs_block b_fetch_head := symRun {} ((vmKgCode.drop 97).take 12) (PV 97) 20
shrincs_block b_fetch_rs2  := symRun {} ((vmKgCode.drop 109).take 2) (PV 109) 10
shrincs_block b_vm_disp    := symRun {} ((vmKgCode.drop 111).take 4) (PV 111) 10
shrincs_block b_h_jal      := symRun {} ((vmKgCode.drop 91).take 3)  (PV 91) 10
shrincs_block b_br_taken   := symRun {} ((vmKgCode.drop 93).take 2)  (PV 93) 10
shrincs_block b_wb_chk     := symRun {} ((vmKgCode.drop 94).take 1)  (PV 94) 10
shrincs_block b_wb_st      := symRun {} ((vmKgCode.drop 95).take 2)  (PV 95) 10
shrincs_block b_h_jalr     := symRun {} ((vmKgCode.drop 133).take 3) (PV 133) 10
shrincs_block b_h_ecall_ld := symRun {} ((vmKgCode.drop 136).take 2) (PV 136) 10
shrincs_block b_h_ecall_j  := symRun {} ((vmKgCode.drop 139).take 2) (PV 139) 10

private theorem setReg_x10_setPC_getReg_eq (s : MachineState) (v p : Word) :
    ((s.setReg .x10 v).setPC p).getReg .x10 = v := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]

private theorem setReg_x10_setPC_getReg_ne (s : MachineState) (v p : Word) {r : Reg} (hr : r ≠ .x10) :
    ((s.setReg .x10 v).setPC p).getReg r = s.getReg r := by
  cases r <;> first | exact absurd rfl hr | rfl

private theorem setReg_setPC_getMem (s : MachineState) (r : Reg) (v p a : Word) :
    ((s.setReg r v).setPC p).getMem a = s.getMem a := by
  cases r <;> rfl

/-! ### Pointer arithmetic & disjointness lemmas -/

private theorem extractByte_eq_extractLsb (u : BitVec 64) (bo : Nat) :
    extractByte u bo = u.extractLsb' (8 * bo) 8 := by
  unfold extractByte
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  congr 1; omega

private theorem extractWord32_eq_extractLsb (u : BitVec 64) (wo : Nat) :
    extractWord32 u wo = u.extractLsb' (32 * wo) 32 := by
  unfold extractWord32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  congr 1; omega

private theorem uop_ptr_eq (gpc : Word) (hge : 0x1000 ≤ gpc.toNat) (hal : gpc.toNat % 4 = 0)
    (_hlt : (gpc.toNat - 0x1000) / 4 < 1485) :
    0xfce000#64 + (gpc <<< ((1#64 : Word).toNat % 64)) =
      VM_UOPS + BitVec.ofNat 64 (8 * ((gpc.toNat - 0x1000) / 4)) := by
  have hsh : ((1#64 : Word).toNat % 64) = 1 := by decide
  rw [hsh]
  apply BitVec.eq_of_toNat_eq
  simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  omega

theorem uop_ptr_valid (idx : Nat) (hi : idx < 1485) :
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx)) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 1#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 2#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 3#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 4#64) 4 = true ∧
    (VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat % 8 = 0 := by
  have hto : (VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat = 0xfd0000 + 8 * idx := by
    simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, by omega⟩
  · exact accessValid_of_nat _ 1 (by simp only [MEMORY_BYTES]; omega) (by omega)
  · apply accessValid_of_nat _ 1 _ (by omega)
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hto, MEMORY_BYTES]; omega
  · apply accessValid_of_nat _ 1 _ (by omega)
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hto, MEMORY_BYTES]; omega
  · apply accessValid_of_nat _ 1 _ (by omega)
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hto, MEMORY_BYTES]; omega
  · apply accessValid_of_nat _ 4
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hto, MEMORY_BYTES]; omega
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hto]; omega

theorem reg_ptr_valid (r : Reg) :
    accessValid (VM_REGS + BitVec.ofNat 64 (8 * vmSlot r)) 8 = true := by
  have hr : vmSlot r < 32 := vmSlot_lt r
  apply accessValid_of_nat _ 8
    (by simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES]; omega)
    (by simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

theorem reg_ptr_align (r : Reg) :
    alignToDword (VM_REGS + BitVec.ofNat 64 (8 * vmSlot r)) =
      VM_REGS + BitVec.ofNat 64 (8 * vmSlot r) := by
  have hr : vmSlot r < 32 := vmSlot_lt r
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat]
  simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem uop_ptr_align (idx : Nat) (_hi : idx < 1485) :
    alignToDword (VM_UOPS + BitVec.ofNat 64 (8 * idx)) =
      VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat]
  simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem uop_align_ne_reg (idx : Nat) (hi : idx < 1485) (r : Reg) :
    VM_UOPS + BitVec.ofNat 64 (8 * idx) ≠ VM_REGS + BitVec.ofNat 64 (8 * vmSlot r) := by
  have hr : vmSlot r < 32 := vmSlot_lt r
  intro h
  have ht := congrArg BitVec.toNat h
  simp only [VM_UOPS, VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at ht
  omega

theorem reg_align_ne_safe (a : Word) (ha : SafeWord a) (r : Reg) :
    a ≠ VM_REGS + BitVec.ofNat 64 (8 * vmSlot r) := by
  have hr : vmSlot r < 32 := vmSlot_lt r
  intro h; rw [h] at ha
  rcases ha with hlo | hhi
  · simp only [VM_REGS, VM_LO, BitVec.toNat_add, BitVec.toNat_ofNat] at hlo; omega
  · simp only [VM_REGS, VM_HI, BitVec.toNat_add, BitVec.toNat_ofNat] at hhi; omega

theorem safe_align_ne_uop (a : Word) (ha : SafeWord a) (idx : Nat) (hi : idx < 1485) :
    VM_UOPS + BitVec.ofNat 64 (8 * idx) ≠ alignToDword a := by
  intro h
  have hs := safeWord_alignToDword ha; rw [← h] at hs
  rcases hs with h1 | h1
  · simp only [VM_UOPS, VM_LO, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
  · simp only [VM_UOPS, VM_HI, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega

private theorem vmSlot_inj {a b : Reg} (h : vmSlot a = vmSlot b) : a = b := by
  let inv : Nat → Reg := fun n => ([.x0, .x2, .x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x3, .x4, .x6, .x5, .x31, .x28, .x29, .x30, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] : List Reg).getD n .x0
  have left : ∀ r : Reg, inv (vmSlot r) = r := by intro r; cases r <;> rfl
  exact (left a).symm.trans ((congrArg inv h).trans (left b))

theorem reg_align_ne_reg {r r' : Reg} (hne : r' ≠ r) :
    VM_REGS + BitVec.ofNat 64 (8 * vmSlot r') ≠ VM_REGS + BitVec.ofNat 64 (8 * vmSlot r) := by
  intro h
  have ht := congrArg BitVec.toNat h
  have hr1 : vmSlot r' < 32 := vmSlot_lt r'
  have hr2 : vmSlot r < 32 := vmSlot_lt r
  simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at ht
  apply hne
  have heq : vmSlot r' = vmSlot r := by omega
  exact vmSlot_inj heq

private theorem sext_byte_and_1_ne_zero (n : Nat) (hn : n < 256) :
    (((BitVec.ofNat 8 n).signExtend 64 &&& 1#64) != 0#64) = decide (n % 2 = 1) := by
  have : n < 256 := hn
  interval_cases n <;> decide

private theorem pc_add_op_and_not1 (n : Nat) (hn : n < 256) :
    ((PC_HANDLERS_BASE + (BitVec.ofNat 8 n).signExtend 64) &&& 0xfffffffffffffffe#64) =
      ((PC_HANDLERS_BASE + (BitVec.ofNat 8 (n - n % 2)).signExtend 64) &&& ~~~1#64) := by
  have : n < 256 := hn
  interval_cases n <;> decide

private theorem zext_extractByte_eq (u : BitVec 64) (bo : Nat) :
    (extractByte u bo).zeroExtend 64 = BitVec.ofNat 64 (u.extractLsb' (8 * bo) 8).toNat := by
  rw [extractByte_eq_extractLsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem sext_extractByte_eq (u : BitVec 64) (bo : Nat) :
    (extractByte u bo).signExtend 64 = (BitVec.ofNat 8 (u.extractLsb' (8 * bo) 8).toNat).signExtend 64 := by
  rw [extractByte_eq_extractLsb]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp

/-! ### Fetch-Decode-Dispatch (`PV 97 .. PV 114` -> handler) -/

theorem step_fetch_disp {h g : MachineState} {idx : Nat} {u : Word} {rd rs1 rs2 : Reg}
    (hm : HostMatches kgUops64 h g)
    (hpc_idx : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0 ∧ (g.pc.toNat - 0x1000) / 4 = idx)
    (hidx : idx < N_UOPS)
    (hu_at : u = kgUops64[idx]'(by rw [kgUops_len]; exact hidx))
    (hrd : uopRd8 u = 8 * vmSlot rd)
    (hrs1 : uopRs1_8 u = 8 * vmSlot rs1)
    (hrs2 : uopRs2_8 u = 8 * vmSlot rs2) :
    ∃ hd k, k ≤ 18 ∧ Steps emuKeygenImage h k k hd ∧
      hd.pc = ((PC_HANDLERS_BASE + (BitVec.ofNat 8 (uopBase u)).signExtend 64) &&& ~~~1#64) ∧
      hd.getReg .x8  = 0xfce000#64 ∧
      hd.getReg .x9  = VM_REGS ∧
      hd.getReg .x18 = g.pc + 4#64 ∧
      hd.getReg .x21 = PC_DECODE_LINK ∧
      hd.getReg .x7  = g.getReg rs1 + uopImm u ∧
      hd.getReg .x10 = g.getReg rs1 ∧
      hd.getReg .x11 = (if uopUseImm u then uopImm u else g.getReg rs2) ∧
      hd.getReg .x31 = BitVec.ofNat 64 (8 * vmSlot rd) ∧
      hd.getReg .x30 = uopImm u ∧
      (∀ a, hd.getMem a = h.getMem a) := by
  have hptr : 0xfce000#64 + (g.pc <<< ((1#64 : Word).toNat % 64)) =
      VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
    rw [← hpc_idx.2.2]
    exact uop_ptr_eq g.pc hpc_idx.1 hpc_idx.2.1 (by unfold N_UOPS at hidx; omega)
  have huop_mem : h.getMem (VM_UOPS + BitVec.ofNat 64 (8 * idx)) = u := by
    rw [hu_at]; exact hm.uopsH idx (by rw [kgUops_len]; exact hidx)
  have hv_uop := uop_ptr_valid idx (by unfold N_UOPS at hidx; omega)
  have hv_rs1 := reg_ptr_valid rs1
  have hv_rs2 := reg_ptr_valid rs2
  have h_b0 : (extractByte u 0).signExtend 64 = (BitVec.ofNat 8 (uopOp u)).signExtend 64 :=
    sext_extractByte_eq u 0
  have h_b1 : (extractByte u 1).zeroExtend 64 = BitVec.ofNat 64 (8 * vmSlot rd) := by
    rw [zext_extractByte_eq u 1]; exact congrArg (BitVec.ofNat 64) hrd
  have h_b2 : (extractByte u 2).zeroExtend 64 = BitVec.ofNat 64 (8 * vmSlot rs1) := by
    rw [zext_extractByte_eq u 2]; exact congrArg (BitVec.ofNat 64) hrs1
  have h_b3 : (extractByte u 3).zeroExtend 64 = BitVec.ofNat 64 (8 * vmSlot rs2) := by
    rw [zext_extractByte_eq u 3]; exact congrArg (BitVec.ofNat 64) hrs2
  have h_w1 : (extractWord32 u 1).signExtend 64 = uopImm u := by
    rw [extractWord32_eq_extractLsb u 1]; rfl
  have hobl1 : b_fetch_head.res.obligs h := by
    simp only [Result.obligs, b_fetch_head.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BinOp.eval, UnOp.eval, LoadKind.fromWord, hm.s0H, hm.s1H, hm.s2H, hptr, huop_mem,
      h_b2, BitVec.add_zero]
    exact ⟨hv_rs1, hv_uop.2.2.2.2.1, hv_uop.2.2.2.1, hv_uop.2.2.1, hv_uop.2.1, hv_uop.2.2.2.2.2, hv_uop.1⟩
  have st1 := vmBlk b_fetch_head (by decide) h hm.pcH hobl1
  set h1 := b_fetch_head.res.toState h
  have h1_s0 : h1.getReg .x8  = 0xfce000#64 := hm.s0H
  have h1_s1 : h1.getReg .x9  = VM_REGS := hm.s1H
  have h1_s2 : h1.getReg .x18 = g.pc := hm.s2H
  have h1_s4 : h1.getReg .x21 = PC_DECODE_LINK := hm.s4H
  have h1_mem : ∀ a, h1.getMem a = h.getMem a := fun _ => rfl
  have h1_t1 : h1.getReg .x6 = (BitVec.ofNat 8 (uopOp u)).signExtend 64 := by
    change (extractByte (h.getMem (h.getReg .x8 + (h.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 0).signExtend 64 = _
    rw [hm.s0H, hm.s2H, hptr, huop_mem, h_b0]
  have h1_t6 : h1.getReg .x31 = BitVec.ofNat 64 (8 * vmSlot rd) := by
    change (extractByte (h.getMem (h.getReg .x8 + (h.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 1).zeroExtend 64 = _
    rw [hm.s0H, hm.s2H, hptr, huop_mem, h_b1]
  have h1_t3 : h1.getReg .x28 = BitVec.ofNat 64 (8 * vmSlot rs2) := by
    change (extractByte (h.getMem (h.getReg .x8 + (h.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 3).zeroExtend 64 = _
    rw [hm.s0H, hm.s2H, hptr, huop_mem, h_b3]
  have h1_t5 : h1.getReg .x30 = uopImm u := by
    change (extractWord32 (h.getMem (h.getReg .x8 + (h.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 1).signExtend 64 = _
    rw [hm.s0H, hm.s2H, hptr, huop_mem, h_w1]
  have h1_a0 : h1.getReg .x10 = g.getReg rs1 := by
    change h.getMem (h.getReg .x9 + (extractByte (h.getMem (h.getReg .x8 + (h.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 2).zeroExtend 64) = _
    rw [hm.s0H, hm.s1H, hm.s2H, hptr, huop_mem, h_b2, hm.regsH rs1]
  have h1_a1 : h1.getReg .x11 = uopImm u := h1_t5
  have h1_pc_eq : h1.pc = if uopUseImm u then PV 111 else PV 109 := by
    simp only [h1, Result.toState_pc, b_fetch_head.res, E.eval, BinOp.eval, CmpOp.eval,
      UnOp.eval, LoadKind.fromWord, Addr.eval, hm.s0H, hm.s2H, hptr, huop_mem, h_b0]
    rw [sext_byte_and_1_ne_zero (uopOp u) (u.extractLsb' 0 8).isLt]
    unfold uopUseImm; split <;> decide
  have hreach_disp :
      ∃ h2 k2, k2 ≤ 14 ∧ Steps emuKeygenImage h k2 k2 h2 ∧
      h2.pc = PV 111 ∧
      h2.getReg .x8  = 0xfce000#64 ∧
      h2.getReg .x9  = VM_REGS ∧
      h2.getReg .x18 = g.pc ∧
      h2.getReg .x21 = PC_DECODE_LINK ∧
      h2.getReg .x6  = (BitVec.ofNat 8 (uopOp u)).signExtend 64 ∧
      h2.getReg .x10 = g.getReg rs1 ∧
      h2.getReg .x11 = (if uopUseImm u then uopImm u else g.getReg rs2) ∧
      h2.getReg .x31 = BitVec.ofNat 64 (8 * vmSlot rd) ∧
      h2.getReg .x30 = uopImm u ∧
      (∀ a, h2.getMem a = h.getMem a) := by
    cases himm : uopUseImm u
    · rw [himm] at h1_pc_eq
      have hobl2 : b_fetch_rs2.res.obligs h1 := by
        simp only [Result.obligs, b_fetch_rs2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          BinOp.eval, h1_s1, h1_t3, BitVec.add_zero]
        exact hv_rs2
      have st2 := vmBlk b_fetch_rs2 (by decide) h1 h1_pc_eq hobl2
      refine ⟨b_fetch_rs2.res.toState h1, 14, le_rfl, st1.trans st2, rfl,
        h1_s0, h1_s1, h1_s2, h1_s4, h1_t1, h1_a0, ?_, h1_t6, h1_t5, fun _ => rfl⟩
      change h1.getMem (h1.getReg .x9 + h1.getReg .x28) = g.getReg rs2
      rw [h1_s1, h1_t3, h1_mem, hm.regsH rs2]
    · rw [himm] at h1_pc_eq
      exact ⟨h1, 12, by decide, st1, h1_pc_eq,
        h1_s0, h1_s1, h1_s2, h1_s4, h1_t1, h1_a0, h1_a1, h1_t6, h1_t5, h1_mem⟩
  obtain ⟨h2, k2, hk2, st12, h2_pc, h2_s0, h2_s1, h2_s2, h2_s4,
          h2_t1, h2_a0, h2_a1, h2_t6, h2_t5, h2_mem⟩ := hreach_disp
  have st3 := vmBlk b_vm_disp (by decide) h2 h2_pc trivial
  set h3 := b_vm_disp.res.toState h2
  have h3_pc : h3.pc = ((PC_HANDLERS_BASE + (BitVec.ofNat 8 (uopBase u)).signExtend 64) &&& ~~~1#64) := by
    change (h2.getReg .x21 + h2.getReg .x6 + 272#64) &&& 0xfffffffffffffffe#64 = _
    rw [h2_s4, h2_t1, add_right_comm PC_DECODE_LINK _ (272#64 : Word),
      show PC_DECODE_LINK + 272#64 = PC_HANDLERS_BASE from rfl]
    exact pc_add_op_and_not1 (uopOp u) (u.extractLsb' 0 8).isLt
  have h3_t2 : h3.getReg .x7 = g.getReg rs1 + uopImm u := by
    change h2.getReg .x10 + h2.getReg .x30 = _
    exact congrArg₂ (· + ·) h2_a0 h2_t5
  refine ⟨h3, k2 + 4, by omega,
    Steps.of_eq (st12.trans st3)
      (by dsimp only [b_vm_disp.res])
      (by dsimp only [b_vm_disp.res]),
    h3_pc, h2_s0, h2_s1, ?_, h2_s4, h3_t2, h2_a0, h2_a1, h2_t6, h2_t5, fun a => h2_mem a⟩
  change h2.getReg .x18 + 4#64 = g.pc + 4#64; rw [h2_s2]

/-! ### Writeback (`PC_VM_WB`) & Branch-Taken (`PC_VM_BR_TAKEN`) -/

theorem step_vm_wb {h h0 g : MachineState} {rd : Reg} {val newpc : Word}
    (hm0 : HostMatches kgUops64 h0 g)
    (hpc : h.pc = PC_VM_WB)
    (hs0 : h.getReg .x8 = 0xfce000#64)
    (hs1 : h.getReg .x9 = VM_REGS)
    (hs2 : h.getReg .x18 = newpc)
    (hs4 : h.getReg .x21 = PC_DECODE_LINK)
    (ha0 : h.getReg .x10 = val)
    (ht6 : h.getReg .x31 = BitVec.ofNat 64 (8 * vmSlot rd))
    (hmem : ∀ a, h.getMem a = h0.getMem a) :
    ∃ h' k, k ≤ 4 ∧ Steps emuKeygenImage h k k h' ∧
      HostMatches kgUops64 h' ((g.setReg rd val).setPC newpc) := by
  have st1 := vmBlk b_wb_chk (by decide) h hpc trivial
  set h1 := b_wb_chk.res.toState h
  have h1_mem : ∀ a, h1.getMem a = h0.getMem a := hmem
  by_cases hrd0 : rd = .x0
  · subst hrd0
    have h1_pc : h1.pc = PC_VM_FETCH := by
      simp only [h1, Result.toState_pc, b_wb_chk.res, E.eval, CmpOp.eval, ht6]; decide
    refine ⟨h1, 1, by decide, st1, ?_⟩
    exact {
      pcH := h1_pc, s0H := hs0, s1H := hs1, s2H := hs2, s4H := hs4
      uopsH := fun idx hi => (h1_mem _).trans (hm0.uopsH idx hi)
      regsH := fun r => by
        rw [h1_mem, hm0.regsH r, MachineState.getReg_setPC]
        simp [MachineState.setReg]
      memH := fun a ha => (h1_mem a).trans (hm0.memH a ha) }
  · have hne0 : BitVec.ofNat 64 (8 * vmSlot rd) ≠ 0#64 := by
      have hrlt : vmSlot rd < 32 := vmSlot_lt rd
      have hrpos : vmSlot rd ≠ 0 := by intro h0; apply hrd0; cases rd <;> simp_all [vmSlot]
      intro h; have ht := congrArg BitVec.toNat h; simp at ht; omega
    have h1_pc : h1.pc = PV 95 := by
      simp only [h1, Result.toState_pc, b_wb_chk.res, E.eval, CmpOp.eval, ht6,
        beq_iff_eq, hne0, ↓reduceIte]; decide
    have h1_s1 : h1.getReg .x9 = VM_REGS := hs1
    have h1_t6 : h1.getReg .x31 = BitVec.ofNat 64 (8 * vmSlot rd) := ht6
    have h1_a0 : h1.getReg .x10 = val := ha0
    have hobl2 : b_wb_st.res.obligs h1 := by
      simp only [Result.obligs, b_wb_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        BinOp.eval, h1_s1, h1_t6, BitVec.add_zero]
      exact reg_ptr_valid rd
    have st2 := vmBlk b_wb_st (by decide) h1 h1_pc hobl2
    set h2 := b_wb_st.res.toState h1
    have h2_mem : ∀ a, h2.getMem a =
        if a = VM_REGS + BitVec.ofNat 64 (8 * vmSlot rd) then val else h0.getMem a := by
      intro a
      simp only [h2, Result.toState_getMem, b_wb_st.res, memEval, Addr.eval, E.eval,
        BinOp.eval, h1_s1, h1_t6, h1_a0, BitVec.add_zero, h1_mem]
    refine ⟨h2, 3, by decide,
      Steps.of_eq (st1.trans st2) (by dsimp only [b_wb_chk.res, b_wb_st.res])
        (by dsimp only [b_wb_chk.res, b_wb_st.res]), ?_⟩
    exact {
      pcH := rfl, s0H := hs0, s1H := hs1, s2H := hs2, s4H := hs4
      uopsH := fun idx hi => by
        have hi1485 : idx < 1485 := by have hlen : kgUops64.length = 1485 := (by decide +kernel); omega
        rw [h2_mem, if_neg (uop_align_ne_reg idx hi1485 rd)]; exact hm0.uopsH idx hi
      regsH := fun r => by
        rw [h2_mem, MachineState.getReg_setPC]
        by_cases hr : r = rd
        · subst hr; rw [if_pos rfl, MachineState.getReg_setReg_eq hrd0]
        · rw [if_neg (reg_align_ne_reg hr), hm0.regsH r, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
      memH := fun a ha => by
        rw [h2_mem, if_neg (reg_align_ne_safe a ha rd), setReg_setPC_getMem]
        exact hm0.memH a ha }

theorem step_vm_br_taken {h h0 g : MachineState} {imm : Word}
    (hm0 : HostMatches kgUops64 h0 g)
    (hpc : h.pc = PC_VM_BR_TAKEN)
    (hs0 : h.getReg .x8 = 0xfce000#64)
    (hs1 : h.getReg .x9 = VM_REGS)
    (hs2 : h.getReg .x18 = g.pc + 4#64)
    (hs4 : h.getReg .x21 = PC_DECODE_LINK)
    (ht6 : h.getReg .x31 = 0#64)
    (ht5 : h.getReg .x30 = imm)
    (hmem : ∀ a, h.getMem a = h0.getMem a) :
    ∃ h', Steps emuKeygenImage h 2 2 h' ∧
      HostMatches kgUops64 h' (g.setPC (g.pc + (imm + 4#64))) := by
  have st := vmBlk b_br_taken (by decide) h hpc trivial
  set h1 := b_br_taken.res.toState h
  have h1_mem : ∀ a, h1.getMem a = h0.getMem a := hmem
  have h1_pc : h1.pc = PC_VM_FETCH := by
    simp only [h1, Result.toState_pc, b_br_taken.res, E.eval, CmpOp.eval, ht6]; decide
  refine ⟨h1, st, ?_⟩
  exact {
    pcH := h1_pc, s0H := hs0, s1H := hs1
    s2H := by
      change h.getReg .x18 + h.getReg .x30 = g.pc + (imm + 4#64)
      rw [hs2, ht5]; bv_omega
    s4H := hs4
    uopsH := fun idx hi => (h1_mem _).trans (hm0.uopsH idx hi)
    regsH := fun r => (h1_mem _).trans (hm0.regsH r)
    memH := fun a ha => (h1_mem a).trans (hm0.memH a ha) }

/-! ### Unified 2-instruction handler dispatchers (ALU, Load, Store, Branch) -/

private theorem step_j_at {k : Nat} {w : BitVec 32} {tgt : Word} {off : BitVec 21} {h : MachineState}
    (hw : vmKgCode[k]? = some w) (hd : decodeInstruction w = some (.base (.JAL .x0 off)))
    (hpc : h.pc = PV k) (htgt : PV k + signExtend21 off = tgt) :
    Steps emuKeygenImage h 1 1 (h.setPC tgt) := by
  have hf : fetch emuKeygenImage h = some (.base (.JAL .x0 off)) := (vm_fetch_word k w hw h hpc).trans hd
  have hm : (Micro.jal .x0 (signExtend21 off)).exec h = some (h.setPC tgt) := by
    simp only [Micro.exec, hpc, htgt]; rfl
  exact Steps.of_micro hf rfl hm

def aluHandlerOk (k : Nat) (op : BinOp) (cyc : Nat) : Bool :=
  match vmKgCode[k]?, vmKgCode[k + 1]? with
  | some wa, some wj =>
    match decodeInstruction wa, decodeInstruction wj with
    | some ia, some (.base (.JAL .x0 off)) =>
      match classify ia with
      | some (.alu .x10 op' (.reg .x10) (.reg .x11)) =>
        op' == op && instructionCycles ia == cyc &&
          PV (k + 1) + signExtend21 off == PC_VM_WB
      | _ => false
    | _, _ => false
  | _, _ => false

theorem step_alu_op {k cyc : Nat} {op : BinOp} {h : MachineState}
    (hok : aluHandlerOk k op cyc = true) (hpc : h.pc = PV k) :
    Steps emuKeygenImage h 2 (cyc + 1)
      ((h.setReg .x10 (op.eval (h.getReg .x10) (h.getReg .x11))).setPC PC_VM_WB) := by
  unfold aluHandlerOk at hok
  split at hok; case h_2 => cases hok
  rename_i wa wj hwa hwj
  split at hok; case h_2 => cases hok
  rename_i ia off hda hdj
  split at hok; case h_2 => cases hok
  rename_i op' hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨rfl, hcyc⟩, htgt⟩ := hok
  have hf1 : fetch emuKeygenImage h = some ia := by rw [vm_fetch_word k wa hwa h hpc, hda]
  have st1 := Steps.of_micro hf1 hcl (show (Micro.alu .x10 op' (.reg .x10) (.reg .x11)).exec h = _ from rfl)
  rw [hcyc] at st1
  set h1 := (h.setReg .x10 (op'.eval (h.getReg .x10) (h.getReg .x11))).setPC (h.pc + 4#64)
  have h1_pc : h1.pc = PV (k + 1) := by
    change h.pc + 4#64 = PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact st1.trans (step_j_at hwj hdj h1_pc htgt)

def loadHandlerOk (k : Nat) (lk : LoadKind) (a : BinOp) : Bool :=
  match vmKgCode[k]? with
  | some wl =>
    match decodeInstruction wl with
    | some il =>
      match classify il with
      | some (.load lk' .x10 .x7 0#64) =>
        lk' == lk && instructionCycles il == 1 && aluHandlerOk (k + 1) a 1
      | _ => false
    | none => false
  | none => false

theorem step_load_op {k : Nat} {lk : LoadKind} {a : BinOp} {h : MachineState}
    (hok : loadHandlerOk k lk a = true) (hpc : h.pc = PV k)
    (h11 : h.getReg .x11 = 0#64) (ha0 : ∀ v : Word, a.eval v 0#64 = v)
    (hv : accessValid (h.getReg .x7) lk.width = true) :
    Steps emuKeygenImage h 3 3
      ((h.setReg .x10 (lk.read h (h.getReg .x7))).setPC PC_VM_WB) := by
  unfold loadHandlerOk at hok
  split at hok; case h_2 => cases hok
  rename_i wl hwl
  split at hok; case h_2 => cases hok
  rename_i il hdl
  split at hok; case h_2 => cases hok
  rename_i lk' hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨rfl, hcyc⟩, halu⟩ := hok
  have hf1 : fetch emuKeygenImage h = some il := by rw [vm_fetch_word k wl hwl h hpc, hdl]
  have hm1 : (Micro.load lk' .x10 .x7 0#64).exec h =
      some ((h.setReg .x10 (lk'.read h (h.getReg .x7 + 0#64))).setPC (h.pc + 4#64)) := by
    simp only [Micro.exec, BitVec.add_zero, hv, ↓reduceIte]; rfl
  have st1 := Steps.of_micro hf1 hcl hm1
  rw [hcyc] at st1
  set h1 := (h.setReg .x10 (lk'.read h (h.getReg .x7 + 0#64))).setPC (h.pc + 4#64)
  have h1_pc : h1.pc = PV (k + 1) := by
    change h.pc + 4#64 = PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have st2 := step_alu_op halu h1_pc
  have h1_10 : h1.getReg .x10 = lk'.read h (h.getReg .x7) := by
    change ((h.setReg .x10 (lk'.read h (h.getReg .x7 + 0#64))).setPC (h.pc + 4#64)).getReg .x10 = _
    rw [BitVec.add_zero]
    exact setReg_x10_setPC_getReg_eq _ _ _
  have h1_11 : h1.getReg .x11 = 0#64 :=
    (setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans h11
  have h2_eq : ((h1.setReg .x10 (a.eval (h1.getReg .x10) (h1.getReg .x11))).setPC PC_VM_WB) =
      ((h.setReg .x10 (lk'.read h (h.getReg .x7))).setPC PC_VM_WB) := by
    rw [h1_10, h1_11, ha0]
    apply MachineState.ext' <;> try rfl
    funext r
    cases r <;> rfl
  exact h2_eq ▸ (st1.trans st2)

def storeHandlerOk (k : Nat) (sk : StoreKind) : Bool :=
  match vmKgCode[k]?, vmKgCode[k + 1]? with
  | some w, some wj =>
    match decodeInstruction w, decodeInstruction wj with
    | some i, some (.base (.JAL .x0 off)) =>
      match classify i with
      | some (.store sk' .x7 .x11 0#64) =>
        sk' == sk && instructionCycles i == 1 &&
          PV (k + 1) + signExtend21 off == PC_VM_FETCH
      | _ => false
    | _, _ => false
  | _, _ => false

theorem step_store_op {k : Nat} {sk : StoreKind} {h : MachineState}
    (hok : storeHandlerOk k sk = true) (hpc : h.pc = PV k)
    (hv : accessValid (h.getReg .x7) sk.width = true) :
    ∃ h', Steps emuKeygenImage h 2 2 h' ∧
      h'.pc = PC_VM_FETCH ∧
      (∀ r : Reg, h'.getReg r = h.getReg r) ∧
      (∀ a : Word, h'.getMem a = (sk.write h (h.getReg .x7) (h.getReg .x11)).getMem a) := by
  unfold storeHandlerOk at hok
  split at hok; case h_2 => cases hok
  rename_i w wj hk0 hk1
  split at hok; case h_2 => cases hok
  rename_i i off hdec hdecj
  split at hok; case h_2 => cases hok
  rename_i sk' hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨rfl, hcyc⟩, hpcj⟩ := hok
  have hf1 : fetch emuKeygenImage h = some i := (vm_fetch_word k w hk0 h hpc).trans hdec
  have hm1 : (Micro.store sk' .x7 .x11 0#64).exec h =
      some ((sk'.write h (h.getReg .x7) (h.getReg .x11)).setPC (h.pc + 4#64)) := by
    simp only [Micro.exec, BitVec.add_zero, hv, ↓reduceIte]; rfl
  have st1 := Steps.of_eq (Steps.of_micro hf1 hcl hm1) rfl hcyc
  set h1 := (sk'.write h (h.getReg .x7) (h.getReg .x11)).setPC (h.pc + 4#64)
  have h1_pc : h1.pc = PV (k + 1) := by
    change h.pc + 4#64 = PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have st2 := step_j_at hk1 hdecj h1_pc hpcj
  have hreg_sw : ∀ (s : MachineState) (a v : Word) (r : Reg), (sk'.write s a v).getReg r = s.getReg r := by
    intro s a v r; cases sk' <;> simp [StoreKind.write, MachineState.setWord32, MachineState.setHalfword, MachineState.setByte, MachineState.setMem, MachineState.getReg]
  exact ⟨h1.setPC PC_VM_FETCH, st1.trans st2, rfl, fun r => hreg_sw h _ _ r, fun _ => rfl⟩

theorem alu_dispatch_ok :
    ∀ b < 256, ∀ op, uopBinOp b = some op →
      ∃ k cyc, cyc ≤ 5 ∧
        ((PC_HANDLERS_BASE + (BitVec.ofNat 8 b).signExtend 64) &&& ~~~1#64) = PV k ∧
        aluHandlerOk k op cyc = true := by
  intro b hb op hop
  have hb_cases : b = 4 ∨ b = 72 ∨ b = 16 ∨ b = 228 ∨ b = 252 ∨ b = 104 ∨ b = 88 ∨ b = 44 ∨
      b = 64 ∨ b = 236 ∨ b = 24 ∨ b = 32 := by
    unfold uopBinOp at hop; split at hop <;> simp_all
  rcases hb_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [uopBinOp, Option.some.injEq] at hop <;> subst hop
  · exact ⟨124, 1, by decide, by decide, by decide⟩
  · exact ⟨141, 1, by decide, by decide, by decide⟩
  · exact ⟨127, 1, by decide, by decide, by decide⟩
  · exact ⟨116, 1, by decide, by decide, by decide⟩
  · exact ⟨122, 1, by decide, by decide, by decide⟩
  · exact ⟨149, 1, by decide, by decide, by decide⟩
  · exact ⟨145, 1, by decide, by decide, by decide⟩
  · exact ⟨134, 1, by decide, by decide, by decide⟩
  · exact ⟨139, 4, by decide, by decide, by decide⟩
  · exact ⟨118, 4, by decide, by decide, by decide⟩
  · exact ⟨129, 4, by decide, by decide, by decide⟩
  · exact ⟨131, 4, by decide, by decide, by decide⟩

theorem load_dispatch_ok :
    ∀ b < 256, ∀ lk, uopLoadKind b = some lk →
      ∃ (k : Nat) (a : BinOp),
        ((PC_HANDLERS_BASE + (BitVec.ofNat 8 b).signExtend 64) &&& ~~~1#64) = PV k ∧
        loadHandlerOk k lk a = true ∧ (∀ v : Word, a.eval v 0#64 = v) := by
  intro b hb lk hlk
  have hb_cases : b = 12 ∨ b = 224 := by
    unfold uopLoadKind at hlk; split at hlk <;> simp_all
  rcases hb_cases with rfl | rfl <;>
    simp only [uopLoadKind, Option.some.injEq] at hlk <;> subst hlk
  · exact ⟨126, .sll, by decide, by decide, fun v => by simp [BinOp.eval]⟩
  · exact ⟨115, .srl, by decide, by decide, fun v => by simp [BinOp.eval]⟩

private theorem kg_merge_d (v : Word) :
    StoreKind.merge .w v 0 v = v := by
  unfold StoreKind.merge replaceWord32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat]

set_option maxHeartbeats 4000000 in
private theorem kg_merge_w (old v : Word) (b : Nat) (hb : b = 0 ∨ b = 4) :
    StoreKind.merge .b (StoreKind.merge .w old b v) b v = StoreKind.merge .w old b v := by
  unfold StoreKind.merge replaceWord32 replaceByte
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases hb with rfl | rfl <;> interval_cases i <;> simp [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat]
private theorem kg_d_then_w (s : MachineState) (a v : Word) (hv : accessValid a StoreKind.d.width = true) :
    accessValid a StoreKind.w.width = true ∧
    ∀ x, (StoreKind.w.write (StoreKind.d.write s a v) a v).getMem x = (StoreKind.d.write s a v).getMem x := by
  change accessValid a 8 = true at hv
  unfold accessValid rangeValid at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  have ha : alignToDword a = a := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat]; omega
  have hb : byteOffset a = 0 := by rw [byteOffset_eq]; omega
  constructor
  · change accessValid a 4 = true
    unfold accessValid rangeValid; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  intro x
  rw [StoreKind.write_sub _ _ _ _ (by decide), ha, hb]
  change ((s.setMem a v).setMem a _).getMem x = (s.setMem a v).getMem x
  rw [show StoreKind.d.write s a v = s.setMem a v from rfl, setMem_getMem_self, kg_merge_d]
  by_cases hx : x = a
  · subst hx; simp only [setMem_getMem_self]
  · exact setMem_getMem_ne _ _ hx

private theorem kg_w_then_b (s : MachineState) (a v : Word) (hv : accessValid a StoreKind.w.width = true) :
    accessValid a StoreKind.b.width = true ∧
    ∀ x, (StoreKind.b.write (StoreKind.w.write s a v) a v).getMem x = (StoreKind.w.write s a v).getMem x := by
  change accessValid a 4 = true at hv
  unfold accessValid rangeValid at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  have hb : byteOffset a = 0 ∨ byteOffset a = 4 := by rw [byteOffset_eq]; omega
  constructor
  · change accessValid a 1 = true
    unfold accessValid rangeValid; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  intro x
  rw [StoreKind.write_sub _ _ _ _ (by decide), StoreKind.write_sub _ _ _ _ (by decide)]
  rw [setMem_getMem_self, kg_merge_w _ _ _ hb]
  by_cases hx : x = alignToDword a
  · subst hx; simp only [setMem_getMem_self]
  · exact setMem_getMem_ne _ _ hx

def KgStoreRun (k : Nat) (sk : StoreKind) (cycles : Nat) : Prop :=
  ∀ (h : MachineState), h.pc = PV k → h.getReg .x31 = 0#64 → accessValid (h.getReg .x7) sk.width = true →
    ∃ h', Steps emuKeygenImage h cycles cycles h' ∧
      h'.pc = PC_VM_FETCH ∧
      (∀ r : Reg, r ≠ .x10 → h'.getReg r = h.getReg r) ∧
      (∀ a : Word, h'.getMem a = (sk.write h (h.getReg .x7) (h.getReg .x11)).getMem a)

def kgHasStore (k : Nat) (sk : StoreKind) : Bool :=
  match vmKgCode[k]? with
  | some w =>
    match decodeInstruction w with
    | some i =>
      match classify i with
      | some (.store sk' .x7 .x11 0#64) => sk' == sk && instructionCycles i == 1
      | _ => false
    | none => false
  | none => false

private theorem kg_prepend_store {k cyc : Nat} {sk sk' : StoreKind}
    (hok : kgHasStore k sk = true) (next : KgStoreRun (k + 1) sk' cyc)
    (collapse : ∀ s a v, accessValid a sk.width = true →
      accessValid a sk'.width = true ∧ ∀ x, (sk'.write (sk.write s a v) a v).getMem x = (sk.write s a v).getMem x) :
    KgStoreRun k sk (1 + cyc) := by
  intro h hpc h31 hv
  unfold kgHasStore at hok
  split at hok; case h_2 => cases hok
  rename_i w hw
  split at hok; case h_2 => cases hok
  rename_i i hdec
  split at hok; case h_2 => cases hok
  rename_i sk0 hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨rfl, hcyc⟩ := hok
  have hf1 : fetch emuKeygenImage h = some i := (vm_fetch_word k w hw h hpc).trans hdec
  have hm1 : (Micro.store sk0 .x7 .x11 0#64).exec h =
      some ((sk0.write h (h.getReg .x7) (h.getReg .x11)).setPC (h.pc + 4#64)) := by
    simp only [Micro.exec, BitVec.add_zero, hv, ↓reduceIte]; rfl
  have st1 := Steps.of_eq (Steps.of_micro hf1 hcl hm1) rfl hcyc
  set h1 := (sk0.write h (h.getReg .x7) (h.getReg .x11)).setPC (h.pc + 4#64)
  have h1_pc : h1.pc = PV (k + 1) := by
    change h.pc + 4#64 = PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hreg : ∀ r, h1.getReg r = h.getReg r := by
    intro r; unfold h1; cases sk0 <;> rfl
  obtain ⟨hv', collapse'⟩ := collapse h (h.getReg .x7) (h.getReg .x11) hv
  obtain ⟨h2, st2, h2pc, h2reg, h2mem⟩ := next h1 h1_pc (by rw [hreg]; exact h31) (by rw [hreg]; exact hv')
  refine ⟨h2, st1.trans st2, h2pc, fun r hr => (h2reg r hr).trans (hreg r), ?_⟩
  intro a
  rw [h2mem, hreg, hreg]
  exact Eq.trans (by unfold h1; cases sk' <;> rfl) (collapse' a)

private theorem kg_store_alu {k : Nat} {sk : StoreKind} {a : BinOp}
    (hok : kgHasStore k sk = true) (halu : aluHandlerOk (k + 1) a 1 = true) :
    KgStoreRun k sk 4 := by
  intro h hpc h31 hv
  unfold kgHasStore at hok
  split at hok; case h_2 => cases hok
  rename_i w hw
  split at hok; case h_2 => cases hok
  rename_i i hdec
  split at hok; case h_2 => cases hok
  rename_i sk0 hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨rfl, hcyc⟩ := hok
  have hf1 : fetch emuKeygenImage h = some i := (vm_fetch_word k w hw h hpc).trans hdec
  have hm1 : (Micro.store sk0 .x7 .x11 0#64).exec h =
      some ((sk0.write h (h.getReg .x7) (h.getReg .x11)).setPC (h.pc + 4#64)) := by
    simp only [Micro.exec, BitVec.add_zero, hv, ↓reduceIte]; rfl
  have st1 := Steps.of_eq (Steps.of_micro hf1 hcl hm1) rfl hcyc
  set h1 := (sk0.write h (h.getReg .x7) (h.getReg .x11)).setPC (h.pc + 4#64)
  have h1_pc : h1.pc = PV (k + 1) := by
    change h.pc + 4#64 = PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h1_reg : ∀ r, h1.getReg r = h.getReg r := by intro r; unfold h1; cases sk0 <;> rfl
  have st2 := step_alu_op halu h1_pc
  set h2 := (h1.setReg .x10 (a.eval (h1.getReg .x10) (h1.getReg .x11))).setPC PC_VM_WB
  have st3 := vmBlk b_wb_chk (by decide) h2 rfl trivial
  set h3 := b_wb_chk.res.toState h2
  have h3_pc : h3.pc = PC_VM_FETCH := by
    have h2_31 : h2.getReg .x31 = 0#64 := (setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans ((h1_reg .x31).trans h31)
    simp only [h3, Result.toState_pc, b_wb_chk.res, E.eval, CmpOp.eval, h2_31]; decide
  refine ⟨h3, Steps.of_eq ((st1.trans st2).trans st3) (by dsimp only [b_wb_chk.res]) (by dsimp only [b_wb_chk.res]),
    h3_pc, fun r hr => by
      have hr3 : h3.getReg r = h2.getReg r := by cases r <;> rfl
      exact hr3.trans ((setReg_x10_setPC_getReg_ne _ _ _ hr).trans (h1_reg r)), fun addr => ?_⟩
  change h2.getMem addr = _
  rw [setReg_setPC_getMem]
  rfl

theorem store_dispatch_ok :
    ∀ b < 256, ∀ sk : StoreKind, uopStoreKind b = some sk →
      ∃ k cyc, cyc ≤ 5 ∧
        ((PC_HANDLERS_BASE + (BitVec.ofNat 8 b).signExtend 64) &&& ~~~1#64) = PV k ∧
        KgStoreRun k sk cyc := by
  intro b hb sk hsk
  have hb_cases : b = 244 ∨ b = 248 := by
    unfold uopStoreKind at hsk; split at hsk <;> simp_all
  rcases hb_cases with rfl | rfl <;>
    simp only [uopStoreKind, Option.some.injEq] at hsk <;> subst hsk
  · exact ⟨120, 5, by decide, by decide, kg_prepend_store (by decide) (kg_store_alu (a := .or) (by decide) (by decide)) kg_d_then_w⟩
  · exact ⟨121, 4, by decide, by decide, kg_store_alu (a := .or) (by decide) (by decide)⟩

private def firstTest (k : Nat) (op : CmpOp) : Bool :=
  match vmKgCode[k]? with
  | some wb =>
    match decodeInstruction wb with
    | some ib =>
      match classify ib with
      | some (.branch op' .x10 .x11 off) =>
        op' == op && instructionCycles ib == 1 && PV k + off == PC_VM_BR_TAKEN
      | _ => false
    | _ => false
  | _ => false

/-- Misses fall through one ALU handler. The zero destination discards the result. -/
def BranchRun (k : Nat) (op : CmpOp) : Prop :=
  ∀ h : MachineState, h.pc = PV k →
    ∃ n v, n ≤ 4 ∧ Steps emuKeygenImage h n n
      (if op.eval (h.getReg .x10) (h.getReg .x11) then h.setPC PC_VM_BR_TAKEN
       else (h.setReg .x10 v).setPC PC_VM_WB)

private theorem branchFirst {k : Nat} {op : CmpOp} (first : firstTest k op = true)
    (miss : ∀ h : MachineState, h.pc = PV (k+1) → op.eval (h.getReg .x10) (h.getReg .x11) ≠ true →
      ∃ n v, n ≤ 3 ∧ Steps emuKeygenImage h n n ((h.setReg .x10 v).setPC PC_VM_WB)) :
    BranchRun k op := fun h hpc => by
  unfold firstTest at first
  split at first; case h_2 => cases first
  rename_i wb hwb
  split at first; case h_2 => cases first
  rename_i ib hdb
  split at first; case h_2 => cases first
  rename_i op' off hcb
  simp only [Bool.and_eq_true, beq_iff_eq] at first
  obtain ⟨⟨rfl, hcyc⟩, htgt⟩ := first
  have hfb : fetch emuKeygenImage h = some ib := by rw [vm_fetch_word k wb hwb h hpc, hdb]
  by_cases hcond : op'.eval (h.getReg .x10) (h.getReg .x11) = true
  · refine ⟨1, 0, by decide, ?_⟩
    rw [if_pos hcond]
    have hmb : (Micro.branch op' .x10 .x11 off).exec h = some (h.setPC PC_VM_BR_TAKEN) := by
      simp only [Micro.exec, hcond, ↓reduceIte, hpc, htgt]
    have st1 := Steps.of_micro hfb hcb hmb; rw [hcyc] at st1; exact st1
  · simp only [if_neg hcond]
    have hmb : (Micro.branch op' .x10 .x11 off).exec h = some (h.setPC (h.pc + 4#64)) := by
      simp only [Micro.exec, if_neg hcond]; rfl
    have st1 := Steps.of_micro hfb hcb hmb; rw [hcyc] at st1
    have h1_pc : (h.setPC (h.pc + 4#64)).pc = PV (k + 1) := by
      change h.pc + 4#64 = PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
      simp only [PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨n,v,hn,st⟩ := miss _ h1_pc hcond
    exact ⟨1+n,v,by omega,st1.trans st⟩

private theorem branchAlu {k : Nat} {op : CmpOp} {a : BinOp} (first : firstTest k op = true)
    (last : aluHandlerOk (k+1) a 1 = true) : BranchRun k op := by
  apply branchFirst first
  intro h hp _
  exact ⟨2,_,by decide,step_alu_op last hp⟩

private theorem branchPair {k : Nat} {op next : CmpOp} {a : BinOp} (first : firstTest k op = true)
    (second : firstTest (k+1) next = true) (last : aluHandlerOk (k+2) a 1 = true)
    (miss : ∀ a b : Word, op.eval a b ≠ true → next.eval a b ≠ true) : BranchRun k op := by
  apply branchFirst first
  intro h hpc hcond
  have hn := miss _ _ hcond
  unfold firstTest at second
  split at second; case h_2 => cases second
  rename_i wb hwb
  split at second; case h_2 => cases second
  rename_i ib hdb
  split at second; case h_2 => cases second
  rename_i op' off hcb
  simp only [Bool.and_eq_true, beq_iff_eq] at second
  obtain ⟨⟨rfl, hcyc⟩, _⟩ := second
  have hfb : fetch emuKeygenImage h = some ib := by rw [vm_fetch_word (k+1) wb hwb h hpc, hdb]
  have hmb : (Micro.branch op' .x10 .x11 off).exec h = some (h.setPC (h.pc + 4#64)) := by
    simp only [Micro.exec, if_neg hn]; rfl
  have st1 := Steps.of_micro hfb hcb hmb
  rw [hcyc] at st1
  have h1_pc : (h.setPC (h.pc + 4#64)).pc = PV (k + 2) := by
    change h.pc + 4#64 = PV (k + 2); rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact ⟨3,_,by decide,st1.trans (step_alu_op last h1_pc)⟩

theorem branch_dispatch_ok :
    ∀ b < 256, ∀ op, uopCmpOp b = some op →
      ∃ k, ((PC_HANDLERS_BASE + (BitVec.ofNat 8 b).signExtend 64) &&& ~~~1#64) = PV k ∧
      BranchRun k op := by
  intro b hb op hop
  have hb_cases : b = 96 ∨ b = 100 ∨ b = 80 ∨ b = 84 := by
    unfold uopCmpOp at hop; split at hop <;> simp_all
  rcases hb_cases with rfl | rfl | rfl | rfl <;>
    simp only [uopCmpOp, Option.some.injEq] at hop <;> subst hop
  · refine ⟨147, by decide, ?_⟩
    apply branchPair (next := .eq) (a := .and) (by decide) (by decide) (by decide)
    intro a b h he; simp [CmpOp.eval] at he; subst b; simp [CmpOp.eval, BitVec.ult] at h
  · exact ⟨148, by decide, branchAlu (a := .and) (by decide) (by decide)⟩
  · refine ⟨143, by decide, ?_⟩
    apply branchPair (next := .ltu) (a := .xor) (by decide) (by decide) (by decide)
    intro a b h; simp [CmpOp.eval] at h; subst b; simp [CmpOp.eval, BitVec.ult]
  · exact ⟨144, by decide, branchAlu (a := .xor) (by decide) (by decide)⟩

theorem emu_ordinary_step {h g g' : MachineState} {i : Instruction}
    (hm : HostMatches kgUops64 h g)
    (hlive : LivePC g.pc)
    (hf : fetch kgGuestImage g = some i)
    (hs : ordinaryStep g i = some g')
    (hsafe : SafeInstr g i) :
    ∃ h' k c, k ≤ 30 ∧ c ≤ 30 ∧ Steps emuKeygenImage h k c h' ∧
      HostMatches kgUops64 h' g' := by
  unfold fetch at hf
  by_cases hgpc : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0
  case neg => simp [hgpc] at hf
  simp only [hgpc, and_self, ↓reduceIte] at hf
  set idx := (g.pc.toNat - 0x1000) / 4
  cases hget : kgGuestImage.code[idx]? with
  | none => rw [hget] at hf; cases hf
  | some w =>
    rw [hget] at hf
    have hidx_c : idx < kgGuestCode.length := (List.getElem?_eq_some_iff.mp hget).1
    have hidx : idx < N_UOPS := isLiveIdx_lt hlive.2.2
    have hw_eq : kgGuestCode[idx]'hidx_c = w := (List.getElem?_eq_some_iff.mp hget).2
    have hok := kgUops_ok_get idx hidx hlive.2.2
    rw [hw_eq] at hok
    set u := kgUops64[idx]'(by rw [kgUops_len]; exact hidx)
    have hu_at : u = kgUops64[idx]'(by rw [kgUops_len]; exact hidx) := rfl
    have hne_ecall : i ≠ .base .ECALL := ordinaryStep_ne_ecall hs
    dsimp only at hf
    unfold uopOk at hok
    rw [hf] at hok
    cases hcl : classify i with
    | none =>
      cases i with
      | base j =>
        cases j <;> first | exact absurd rfl hne_ecall | (simp [hcl] at hok)
      | word _ _ _ _ => simp [hcl] at hok
      | sraiw _ _ _ => simp [hcl] at hok
    | some m =>
      have hm_match : uopMatchesMicro idx u m = true := by
        cases i with
        | base j =>
          cases j <;> first | exact absurd rfl hne_ecall | (simpa [hcl] using hok)
        | word _ _ _ _ => simpa [hcl] using hok
        | sraiw _ _ _ => simpa [hcl] using hok
      have hm_exec : m.exec g = some g' := (classify_sound hcl g).symm.trans hs
      cases m with
      | alu rd op a b =>
        simp only [Micro.exec, Option.some.injEq] at hm_exec; subst hm_exec
        cases a <;> cases b <;> simp [uopMatchesMicro] at hm_match
        case reg.reg rs1 rs2 =>
          obtain ⟨⟨⟨hbop, hnu⟩, hrd⟩, hpair⟩ := hm_match
          obtain ⟨a, b, hrs1, hrs2, hval⟩ :
              ∃ a b : Reg, uopRs1_8 u = 8 * vmSlot a ∧ uopRs2_8 u = 8 * vmSlot b ∧
                op.eval (g.getReg a) (g.getReg b) = op.eval (g.getReg rs1) (g.getReg rs2) := by
            rcases hpair with ⟨h1, h2⟩ | ⟨⟨hc, h1⟩, h2⟩
            · exact ⟨rs1, rs2, h1, h2, rfl⟩
            · exact ⟨rs2, rs1, h1, h2, uopCommutative_sound hc _ _⟩
          have hb256 : uopBase u < 256 := by
            unfold uopBinOp at hbop; split at hbop <;> simp_all
          obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                  _, hd_a0, hd_a1, hd_t6, _, hd_mem⟩ :=
            step_fetch_disp hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
          rw [hnu] at hd_a1; simp only [Bool.false_eq_true, ↓reduceIte] at hd_a1
          obtain ⟨k_alu, cyc, hcyc, hpc_alu, halu⟩ := alu_dispatch_ok (uopBase u) hb256 op hbop
          rw [hpc_alu] at hd_pc
          have sta := step_alu_op halu hd_pc; rw [hd_a0, hd_a1, hval] at sta
          set ha := (hd.setReg .x10 (op.eval (g.getReg rs1) (g.getReg rs2))).setPC PC_VM_WB
          obtain ⟨hf', kw, hkw, stw, hmf⟩ :=
            step_vm_wb (h := ha) hm rfl
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s0)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s1)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s2)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s4)
              (setReg_x10_setPC_getReg_eq _ _ _)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t6) hd_mem
          exact ⟨hf', kd + 2 + kw, kd + (cyc + 1) + kw, by omega, by omega, (std.trans sta).trans stw, hmf⟩
        case reg.imm rs1 v =>
          obtain ⟨⟨⟨⟨⟨hbop, hu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
          have hb256 : uopBase u < 256 := by
            unfold uopBinOp at hbop; split at hbop <;> simp_all
          obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                  _, hd_a0, hd_a1, hd_t6, _, hd_mem⟩ :=
            step_fetch_disp (rs2 := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
          rw [hu, himm] at hd_a1; simp only [↓reduceIte] at hd_a1
          obtain ⟨k_alu, cyc, hcyc, hpc_alu, halu⟩ := alu_dispatch_ok (uopBase u) hb256 op hbop
          rw [hpc_alu] at hd_pc
          have sta := step_alu_op halu hd_pc; rw [hd_a0, hd_a1] at sta
          set ha := (hd.setReg .x10 (op.eval (g.getReg rs1) v)).setPC PC_VM_WB
          obtain ⟨hf', kw, hkw, stw, hmf⟩ :=
            step_vm_wb (h := ha) hm rfl
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s0)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s1)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s2)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s4)
              (setReg_x10_setPC_getReg_eq _ _ _)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t6) hd_mem
          exact ⟨hf', kd + 2 + kw, kd + (cyc + 1) + kw, by omega, by omega, (std.trans sta).trans stw, hmf⟩
        case imm.imm v v0 =>
          cases op <;> simp at hm_match
          obtain ⟨⟨⟨⟨⟨⟨hv0, hb0⟩, hu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
          subst hv0
          obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                  _, hd_a0, hd_a1, hd_t6, _, hd_mem⟩ :=
            step_fetch_disp (rs1 := .x0) (rs2 := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
          rw [hu, himm] at hd_a1; simp only [↓reduceIte] at hd_a1
          rw [getReg_x0_eq_zero] at hd_a0
          rw [hb0] at hd_pc
          have hd_pc' : hd.pc = PV 124 := hd_pc.trans (by decide)
          have sta := step_alu_op (op := .add) (cyc := 1) (by decide) hd_pc'
          rw [hd_a0, hd_a1] at sta
          have hv_eq : BinOp.eval .add 0#64 v = BinOp.eval .add v 0#64 := by
            simp only [BinOp.eval, BitVec.zero_add, BitVec.add_zero]
          rw [hv_eq] at sta
          set ha := (hd.setReg .x10 (BinOp.eval .add v 0#64)).setPC PC_VM_WB
          obtain ⟨hf', kw, hkw, stw, hmf⟩ :=
            step_vm_wb (h := ha) hm rfl
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s0)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s1)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s2)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s4)
              (setReg_x10_setPC_getReg_eq _ _ _)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t6) hd_mem
          exact ⟨hf', kd + 2 + kw, kd + 2 + kw, by omega, by omega, (std.trans sta).trans stw, hmf⟩
      | load lk rd rs off =>
        simp only [uopMatchesMicro, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm_match
        obtain ⟨⟨⟨⟨⟨hblk, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
        simp only [Micro.exec] at hm_exec
        split at hm_exec; case isFalse => cases hm_exec
        rename_i hv
        simp only [Option.some.injEq] at hm_exec; subst hm_exec
        have hsafe_a : SafeWord (g.getReg rs + off) := by
          cases i with
          | base j =>
            cases j <;> simp only [classify, Option.some.injEq, reduceCtorEq] at hcl
            all_goals
              (injection hcl with h1 h2 h3 h4
               cases h1; subst h2 h3 h4; simpa [SafeInstr, memAccess] using hsafe)
          | word _ _ _ _ => simp [classify] at hcl
          | sraiw _ _ _ => simp [classify] at hcl
        have hb256 : uopBase u < 256 := by
          unfold uopLoadKind at hblk; split at hblk <;> simp_all
        obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                hd_t2, _, hd_a1, hd_t6, _, hd_mem⟩ :=
          step_fetch_disp (rs2 := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
        rw [hnu] at hd_a1; simp only [Bool.false_eq_true, ↓reduceIte, getReg_x0_eq_zero] at hd_a1
        obtain ⟨k_ld, a_ld, hpc_ld, hldok, ha0⟩ := load_dispatch_ok (uopBase u) hb256 lk hblk
        rw [hpc_ld] at hd_pc
        rw [himm] at hd_t2
        have hv_hd : accessValid (hd.getReg .x7) lk.width = true := by rw [hd_t2]; exact hv
        have stl := step_load_op hldok hd_pc hd_a1 ha0 hv_hd
        have hread_eq : lk.read hd (hd.getReg .x7) = lk.read g (g.getReg rs + off) := by
          rw [hd_t2]
          have heq1 : lk.read hd (g.getReg rs + off) = lk.read h (g.getReg rs + off) := by
            cases lk <;> simp only [LoadKind.read, MachineState.getWord32, MachineState.getHalfword, MachineState.getByte, hd_mem]
          exact heq1.trans (hm.read_eq lk hsafe_a)
        rw [hread_eq] at stl
        set hl := (hd.setReg .x10 (lk.read g (g.getReg rs + off))).setPC PC_VM_WB
        obtain ⟨hf', kw, hkw, stw, hmf⟩ :=
          step_vm_wb (h := hl) hm rfl
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s0)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s1)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s2)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s4)
            (setReg_x10_setPC_getReg_eq _ _ _)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t6) hd_mem
        exact ⟨hf', kd + 3 + kw, kd + 3 + kw, by omega, by omega, (std.trans stl).trans stw, hmf⟩
      | store sk rs1 rs2 off =>
        simp only [uopMatchesMicro, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm_match
        obtain ⟨⟨⟨⟨⟨hbsk, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
        simp only [Micro.exec] at hm_exec
        split at hm_exec; case isFalse => cases hm_exec
        rename_i hv
        simp only [Option.some.injEq] at hm_exec; subst hm_exec
        have hsafe_a : SafeWord (g.getReg rs1 + off) := by
          cases i with
          | base j =>
            cases j <;> simp only [classify, Option.some.injEq, reduceCtorEq] at hcl
            all_goals
              (injection hcl with h1 h2 h3 h4
               cases h1; subst h2 h3 h4; simpa [SafeInstr, memAccess] using hsafe)
          | word _ _ _ _ => simp [classify] at hcl
          | sraiw _ _ _ => simp [classify] at hcl
        have hb256 : uopBase u < 256 := by
          unfold uopStoreKind at hbsk; split at hbsk <;> simp_all
        obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                hd_t2, _, hd_a1, hd_t6, _, hd_mem⟩ :=
          step_fetch_disp (rd := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
        rw [hnu] at hd_a1; simp only [Bool.false_eq_true, ↓reduceIte] at hd_a1
        rw [himm] at hd_t2
        obtain ⟨k_st, ks, hks, hdisp, hst_ok⟩ := store_dispatch_ok (uopBase u) hb256 sk hbsk
        have hd_pc' : hd.pc = PV k_st := hd_pc.trans hdisp
        have hv_hd : accessValid (hd.getReg .x7) sk.width = true := by rw [hd_t2]; exact hv
        obtain ⟨hf', st_s, hf_pc, hf_reg, hf_mem⟩ := hst_ok hd hd_pc' hd_t6 hv_hd
        have hmem_write : ∀ a : Word, hf'.getMem a = (sk.write hd (g.getReg rs1 + off) (g.getReg rs2)).getMem a := fun a => by
          rw [hf_mem a, hd_t2, hd_a1]
        have halign_d : sk = .d → alignToDword (g.getReg rs1 + off) = g.getReg rs1 + off := by
          intro hskd; subst hskd
          have hv8 : accessValid (g.getReg rs1 + off) 8 = true := hv
          unfold accessValid at hv8; simp only [Bool.and_eq_true] at hv8
          have hm8 : (g.getReg rs1 + off).toNat % 8 = 0 := by
            have := hv8.2; simp only [decide_eq_true_eq] at this; exact this
          apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat]; omega
        have hwrite_ne' : ∀ a : Word, a ≠ alignToDword (g.getReg rs1 + off) →
            hf'.getMem a = hd.getMem a := fun a hne => by
          rw [hmem_write a]
          cases sk with
          | d =>
            simp only [StoreKind.write]
            have hne' : a ≠ g.getReg rs1 + off := by rw [← halign_d rfl]; exact hne
            exact setMem_getMem_ne hd _ hne'
          | w => simp only [StoreKind.write, MachineState.setWord32]; exact setMem_getMem_ne hd _ hne
          | h => simp only [StoreKind.write, MachineState.setHalfword]; exact setMem_getMem_ne hd _ hne
          | b => simp only [StoreKind.write, MachineState.setByte]; exact setMem_getMem_ne hd _ hne
        have hwrite_eq : ∀ a : Word, SafeWord a →
            hf'.getMem a = (sk.write g (g.getReg rs1 + off) (g.getReg rs2)).getMem a := fun a hsa => by
          rw [hmem_write a]
          have haddr_mem : hd.getMem (alignToDword (g.getReg rs1 + off)) = g.getMem (alignToDword (g.getReg rs1 + off)) := by
            rw [hd_mem]; exact hm.memH _ (safeWord_alignToDword hsafe_a)
          have ha_mem : hd.getMem a = g.getMem a := by rw [hd_mem]; exact hm.memH a hsa
          cases sk with
          | d =>
            simp only [StoreKind.write]
            by_cases he : a = g.getReg rs1 + off
            · subst he; simp only [setMem_getMem_self]
            · rw [setMem_getMem_ne _ _ he, setMem_getMem_ne _ _ he, ha_mem]
          | w =>
            simp only [StoreKind.write, MachineState.setWord32]
            by_cases he : a = alignToDword (g.getReg rs1 + off)
            · subst he; simp only [setMem_getMem_self, haddr_mem]
            · rw [setMem_getMem_ne _ _ he, setMem_getMem_ne _ _ he, ha_mem]
          | h =>
            simp only [StoreKind.write, MachineState.setHalfword]
            by_cases he : a = alignToDword (g.getReg rs1 + off)
            · subst he; simp only [setMem_getMem_self, haddr_mem]
            · rw [setMem_getMem_ne _ _ he, setMem_getMem_ne _ _ he, ha_mem]
          | b =>
            simp only [StoreKind.write, MachineState.setByte]
            by_cases he : a = alignToDword (g.getReg rs1 + off)
            · subst he; simp only [setMem_getMem_self, haddr_mem]
            · rw [setMem_getMem_ne _ _ he, setMem_getMem_ne _ _ he, ha_mem]
        have hg_reg_sk : ∀ r : Reg, (sk.write g (g.getReg rs1 + off) (g.getReg rs2)).getReg r = g.getReg r := by
          intro r; cases sk <;> simp [StoreKind.write, MachineState.setWord32, MachineState.setHalfword, MachineState.setByte, MachineState.setMem, MachineState.getReg]
        refine ⟨hf', kd + ks, kd + ks, by omega, by omega, std.trans st_s, ?_⟩
        exact {
          pcH := hf_pc
          s0H := (hf_reg .x8 (by decide)).trans hd_s0
          s1H := (hf_reg .x9 (by decide)).trans hd_s1
          s2H := (hf_reg .x18 (by decide)).trans hd_s2
          s4H := (hf_reg .x21 (by decide)).trans hd_s4
          uopsH := fun idx' hi' => by
            have hi1485 : idx' < 1485 := by have hlen : kgUops64.length = 1485 := (by decide +kernel); omega
            rw [hwrite_ne' _ (safe_align_ne_uop _ hsafe_a idx' hi1485), hd_mem]; exact hm.uopsH idx' hi'
          regsH := fun r => by
            rw [hwrite_ne' _ (reg_align_ne_safe _ (safeWord_alignToDword hsafe_a) r).symm,
              hd_mem, MachineState.getReg_setPC, hg_reg_sk]; exact hm.regsH r
          memH := fun a ha => (hwrite_eq a ha).trans (MachineState.getMem_setPC).symm }
      | branch op rs1 rs2 off =>
        simp only [uopMatchesMicro, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm_match
        obtain ⟨⟨⟨⟨⟨hbop, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
        simp only [Micro.exec, Option.some.injEq] at hm_exec; subst hm_exec
        have hb256 : uopBase u < 256 := by
          unfold uopCmpOp at hbop; split at hbop <;> simp_all
        obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                _, hd_a0, hd_a1, hd_t6, hd_t5, hd_mem⟩ :=
          step_fetch_disp (rd := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
        rw [hnu] at hd_a1; simp only [Bool.false_eq_true, ↓reduceIte] at hd_a1
        obtain ⟨k_br, hpc_br, hbrok⟩ := branch_dispatch_ok (uopBase u) hb256 op hbop
        rw [hpc_br] at hd_pc
        obtain ⟨nb, tmp, hnb, stb⟩ := hbrok hd hd_pc
        rw [hd_a0, hd_a1] at stb
        by_cases hcond : op.eval (g.getReg rs1) (g.getReg rs2) = true
        · rw [if_pos hcond] at stb ⊢
          obtain ⟨hf', stt, hmf⟩ :=
            step_vm_br_taken (h := hd.setPC PC_VM_BR_TAKEN) hm rfl
              hd_s0 hd_s1 hd_s2 hd_s4 hd_t6 hd_t5 hd_mem
          rw [himm] at hmf
          exact ⟨hf', kd + nb + 2, kd + nb + 2, by omega, by omega, (std.trans stb).trans stt, hmf⟩
        · rw [if_neg hcond] at stb ⊢
          set ha := (hd.setReg .x10 tmp).setPC PC_VM_WB
          obtain ⟨hf', kw, hkw, stw, hmf⟩ :=
            step_vm_wb (rd := .x0) (h := ha) hm rfl
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s0)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s1)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s2)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s4)
              (setReg_x10_setPC_getReg_eq _ _ _)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t6) hd_mem
          exact ⟨hf', kd + nb + kw, kd + nb + kw, by omega, by omega, (std.trans stb).trans stw, hmf⟩
      | jal rd off =>
        simp only [uopMatchesMicro, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm_match
        simp only [Micro.exec, Option.some.injEq] at hm_exec; subst hm_exec
        rcases hm_match with ⟨⟨⟨⟨⟨hb48, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ | ⟨⟨⟨⟨⟨⟨hr0, hbeq⟩, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩
        · obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                  _, _, _, hd_t6, hd_t5, hd_mem⟩ :=
            step_fetch_disp (rs1 := .x0) (rs2 := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
          rw [hb48] at hd_pc
          have hd_pc' : hd.pc = PV 91 := hd_pc.trans (by decide)
          have stj := vmBlk b_h_jal (by decide) hd hd_pc' trivial
          set hj := b_h_jal.res.toState hd
          have hj_s2 : hj.getReg .x18 = g.pc + off := by
            have hidxpc : guestPC idx = g.pc := by
              unfold guestPC
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := g.pc.isLt; unfold idx; omega)]
              unfold idx
              omega
            change hd.getReg .x21 + 1644#64 + hd.getReg .x30 = g.pc + off
            rw [hd_s4, hd_t5, show PC_DECODE_LINK + 1644#64 = jumpOrigin from rfl, himm, hidxpc]
          obtain ⟨hf', kw, hkw, stw, hmf⟩ :=
            step_vm_wb (h := hj) hm rfl hd_s0 hd_s1 hj_s2 hd_s4 hd_s2 hd_t6 hd_mem
          exact ⟨hf', kd + 3 + kw, kd + 3 + kw, by omega, by omega, (std.trans stj).trans stw, hmf⟩
        · subst hr0
          obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                  _, hd_a0, hd_a1, hd_t6, hd_t5, hd_mem⟩ :=
            step_fetch_disp (rd := .x0) (rs1 := .x0) (rs2 := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
          rw [hnu] at hd_a1; simp only [Bool.false_eq_true, ↓reduceIte] at hd_a1
          obtain ⟨k_br, hpc_br, hbrok⟩ := branch_dispatch_ok (uopBase u) (by omega) .eq (by rw [hbeq]; rfl)
          rw [hpc_br] at hd_pc
          obtain ⟨nb, _, hnb, stb⟩ := hbrok hd hd_pc
          rw [hd_a0, hd_a1] at stb
          have hcond : CmpOp.eval .eq (g.getReg .x0) (g.getReg .x0) = true := by simp [CmpOp.eval]
          rw [if_pos hcond] at stb
          obtain ⟨hf', stt, hmf⟩ :=
            step_vm_br_taken (h := hd.setPC PC_VM_BR_TAKEN) hm rfl
              hd_s0 hd_s1 hd_s2 hd_s4 hd_t6 hd_t5 hd_mem
          rw [himm] at hmf
          have hg0 : (g.setReg .x0 (g.pc + 4)).setPC (g.pc + off) = g.setPC (g.pc + off) := by
            simp [MachineState.setReg]
          rw [hg0]
          exact ⟨hf', kd + nb + 2, kd + nb + 2, by omega, by omega, (std.trans stb).trans stt, hmf⟩
      | jalr rd rs off =>
        simp only [uopMatchesMicro, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm_match
        obtain ⟨⟨⟨⟨⟨⟨hr0, hb51⟩, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
        subst rd
        simp only [Micro.exec, Option.some.injEq] at hm_exec; subst hm_exec
        obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                hd_t2, _, _, hd_t6, _, hd_mem⟩ :=
          step_fetch_disp (rs2 := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
        rw [hb51] at hd_pc
        have hd_pc' : hd.pc = PV 133 := hd_pc.trans (by decide)
        have stj := vmBlk b_h_jalr (by decide) hd hd_pc' trivial
        set hj := b_h_jalr.res.toState hd
        have hj_s2 : hj.getReg .x18 = (g.getReg rs + off) &&& ~~~1#64 := by
          change hd.getReg .x7 &&& 0xfffffffffffffffe#64 = _
          rw [hd_t2, himm]; rfl
        obtain ⟨hf', kw, hkw, stw, hmf⟩ :=
          step_vm_wb (rd := .x0) (h := hj) hm rfl hd_s0 hd_s1 hj_s2 hd_s4 rfl hd_t6 hd_mem
        exact ⟨hf', kd + 3 + kw, kd + 3 + kw, by omega, by omega, (std.trans stj).trans stw, hmf⟩

/-- Reaching the host `ecall` instruction from `PC_VM_FETCH` when the cold guest is at `ECALL`. -/
theorem emu_ecall_pre {h g : MachineState}
    (hm : HostMatches kgUops64 h g)
    (hlive : LivePC g.pc)
    (hf : fetch kgGuestImage g = some (.base .ECALL)) :
    ∃ h' k, k ≤ 24 ∧ Steps emuKeygenImage h k k h' ∧
      fetch emuKeygenImage h' = some (.base .ECALL) ∧
      h'.pc = PV 138 ∧
      h'.getReg .x8  = 0xfce000#64 ∧
      h'.getReg .x9  = VM_REGS ∧
      h'.getReg .x18 = g.pc + 4#64 ∧
      h'.getReg .x21 = PC_DECODE_LINK ∧
      h'.getReg .x5  = g.getReg .x5 ∧
      h'.getReg .x10 = g.getReg .x10 ∧
      h'.getReg .x11 = g.getReg .x11 ∧
      h'.getReg .x12 = g.getReg .x12 ∧
      h'.getReg .x31 = 0#64 ∧
      (∀ a, h'.getMem a = h.getMem a) := by
  unfold fetch at hf
  by_cases hgpc : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0
  case neg => simp [hgpc] at hf
  simp only [hgpc, and_self, ↓reduceIte] at hf
  set idx := (g.pc.toNat - 0x1000) / 4
  cases hget : kgGuestImage.code[idx]? with
  | none => rw [hget] at hf; cases hf
  | some w =>
    rw [hget] at hf
    have hidx_c : idx < kgGuestCode.length := (List.getElem?_eq_some_iff.mp hget).1
    have hidx : idx < N_UOPS := isLiveIdx_lt hlive.2.2
    have hw_eq : kgGuestCode[idx]'hidx_c = w := (List.getElem?_eq_some_iff.mp hget).2
    have hok := kgUops_ok_get idx hidx hlive.2.2
    rw [hw_eq] at hok
    set u := kgUops64[idx]'(by rw [kgUops_len]; exact hidx)
    have hu_at : u = kgUops64[idx]'(by rw [kgUops_len]; exact hidx) := rfl
    dsimp only at hf
    unfold uopOk at hok
    rw [hf] at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨hop, hrd⟩, hrs1⟩, hrs2⟩, _⟩ := hok
    have hbase : uopBase u = 52 := by unfold uopBase; rw [hop]
    obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
            _, hd_a0, hd_a1, hd_t6, _, hd_mem⟩ :=
      step_fetch_disp (rd := .x0) (rs1 := .x10) (rs2 := .x11) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
    have him : uopUseImm u = false := by unfold uopUseImm; rw [hop]; decide
    rw [him] at hd_a1
    simp only [Bool.false_eq_true, ↓reduceIte] at hd_a1
    rw [hbase] at hd_pc
    have hd_pc' : hd.pc = PV 136 := hd_pc.trans (by decide)
    have hobl : b_h_ecall_ld.res.obligs hd := by
      simp only [Result.obligs, b_h_ecall_ld.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hd_s1]
      exact ⟨reg_ptr_valid .x12, reg_ptr_valid .x5⟩
    have ste := vmBlk b_h_ecall_ld (by decide) hd hd_pc' hobl
    set he := b_h_ecall_ld.res.toState hd
    have hfe : fetch emuKeygenImage he = some (.base .ECALL) := by
      rw [vm_fetch_word 138 0x00000073#32 (by decide) he rfl]; rfl
    refine ⟨he, kd + 2, by omega, std.trans ste, hfe, rfl,
      hd_s0, hd_s1, hd_s2, hd_s4, ?_, ?_, ?_, ?_, hd_t6, hd_mem⟩
    · change hd.getMem (hd.getReg .x9 + 144#64) = _; rw [hd_s1, hd_mem]; exact hm.regsH .x5
    · exact hd_a0
    · exact hd_a1
    · change hd.getMem (hd.getReg .x9 + 208#64) = _; rw [hd_s1, hd_mem]; exact hm.regsH .x12

/-- Complete `HASH` ecall simulation across `writeHash` + `mul` fall-through + `j wb`. -/
theorem emu_hash_post {h h0 g : MachineState} (ans : BitVec 256)
    (hm : HostMatches kgUops64 h0 g)
    (hpc : h.pc = PV 138)
    (hs0 : h.getReg .x8  = 0xfce000#64)
    (hs1 : h.getReg .x9  = VM_REGS)
    (hs2 : h.getReg .x18 = g.pc + 4#64)
    (hs4 : h.getReg .x21 = PC_DECODE_LINK)
    (h12 : h.getReg .x12 = g.getReg .x12)
    (h31 : h.getReg .x31 = 0#64)
    (hmem : ∀ a, h.getMem a = h0.getMem a)
    (hv : hashArgumentsValid g = true)
    (hsafe : SafeHash g) :
    ∃ h', Steps emuKeygenImage (writeHash h ans) 3 6 h' ∧
      HostMatches kgUops64 h' (writeHash g ans) := by
  have hpc' : (writeHash h ans).pc = PV 139 := by
    change h.pc + 4#64 = PV 139; rw [hpc]; decide
  have stj1 := vmBlk b_h_ecall_j (by decide) (writeHash h ans) hpc' trivial
  set h1 := b_h_ecall_j.res.toState (writeHash h ans)
  have stj2 := vmBlk b_wb_chk (by decide) h1 rfl trivial
  set h' := b_wb_chk.res.toState h1
  have stj : Steps emuKeygenImage (writeHash h ans) 3 6 h' :=
    Steps.of_eq (stj1.trans stj2) (by dsimp only [b_h_ecall_j.res, b_wb_chk.res]) (by dsimp only [b_h_ecall_j.res, b_wb_chk.res])
  have h'_pc : h'.pc = PC_VM_FETCH := by
    have h1_31 : h1.getReg .x31 = 0#64 := (writeHash_getReg h ans .x31).trans h31
    simp only [h', Result.toState_pc, b_wb_chk.res, E.eval, CmpOp.eval, h1_31]; decide
  have hdst_rng : (g.getReg .x12).toNat + 32 ≤ MEMORY_BYTES := by
    unfold hashArgumentsValid rangeValid at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.2
  have hdst_safe : ∀ j < 4, SafeWord (g.getReg .x12 + BitVec.ofNat 64 (8 * j)) := by
    intro j hj
    unfold SafeWord
    have hadd : (g.getReg .x12 + BitVec.ofNat 64 (8 * j)).toNat = (g.getReg .x12).toNat + 8 * j := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      simp only [MEMORY_BYTES] at hdst_rng; omega
    rw [hadd]
    rcases hsafe.2 with hlo | hhi
    · left; omega
    · right; omega
  have hwrite_ne : ∀ a : Word, (∀ j < 4, a ≠ g.getReg .x12 + BitVec.ofNat 64 (8 * j)) →
      (writeHash h ans).getMem a = h0.getMem a := by
    intro a hne
    unfold writeHash
    rw [MachineState.getMem_setPC, h12]
    have hstep : ∀ (s : MachineState) (base : Word) (ws : List Word),
        (∀ j < ws.length, a ≠ base + BitVec.ofNat 64 (8 * j)) →
        (s.writeWords base ws).getMem a = s.getMem a := by
      intro s base ws
      induction ws generalizing s base with
      | nil => intro _; rfl
      | cons w ws ih =>
        intro hne'
        simp only [MachineState.writeWords]
        rw [ih _ _ (fun j hj => by
          have := hne' (j + 1) (by simp; omega)
          have heq : base + 8 + BitVec.ofNat 64 (8 * j) = base + BitVec.ofNat 64 (8 * (j + 1)) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [heq]; exact this)]
        exact setMem_getMem_ne _ _ (by simpa using hne' 0 (by simp))
    rw [hstep h (g.getReg .x12) _ (by simpa using hne), hmem a]
  have hwrite_eq : ∀ a : Word, SafeWord a → (writeHash h ans).getMem a = (writeHash g ans).getMem a := by
    intro a ha
    unfold writeHash
    rw [MachineState.getMem_setPC, MachineState.getMem_setPC, h12]
    have hgo : ∀ (s1 s2 : MachineState) (base : Word) (ws : List Word),
        s1.getMem a = s2.getMem a →
        (s1.writeWords base ws).getMem a = (s2.writeWords base ws).getMem a := by
      intro s1 s2 base ws
      induction ws generalizing s1 s2 base with
      | nil => intro heq; exact heq
      | cons w ws ih =>
        intro heq
        simp only [MachineState.writeWords]
        apply ih
        by_cases hhit : a = base
        · subst hhit; simp [MachineState.setMem, MachineState.getMem]
        · rw [setMem_getMem_ne _ _ hhit, setMem_getMem_ne _ _ hhit, heq]
    exact hgo h g (g.getReg .x12) _ ((hmem a).trans (hm.memH a ha))
  have h'_mem : ∀ a, h'.getMem a = (writeHash h ans).getMem a := fun _ => rfl
  refine ⟨h', stj, ?_⟩
  exact {
    pcH := h'_pc, s0H := hs0, s1H := hs1, s2H := hs2, s4H := hs4
    uopsH := fun idx hi => by
      have hi1485 : idx < 1485 := by have hlen : kgUops64.length = 1485 := (by decide +kernel); omega
      rw [h'_mem, hwrite_ne _ (fun j hj heq =>
        safe_align_ne_uop _ (hdst_safe j hj) idx hi1485 (by rw [← uop_ptr_align idx hi1485]; exact congrArg alignToDword heq))]
      exact hm.uopsH idx hi
    regsH := fun r => by
      rw [h'_mem, hwrite_ne _ (fun j hj heq =>
        reg_align_ne_safe _ (hdst_safe j hj) r heq.symm), writeHash_getReg]
      exact hm.regsH r
    memH := fun a ha => (h'_mem a).trans (hwrite_eq a ha) }

theorem emu_hash_input_eq {h h0 g : MachineState}
    (hm : HostMatches kgUops64 h0 g)
    (h10 : h.getReg .x10 = g.getReg .x10)
    (h11 : h.getReg .x11 = g.getReg .x11)
    (h12 : h.getReg .x12 = g.getReg .x12)
    (hmem : ∀ a, h.getMem a = h0.getMem a)
    (hv : hashArgumentsValid g = true)
    (hsafe : SafeHash g) :
    hashArgumentsValid h = true ∧ hashInput h = hashInput g := by
  have hv_h : hashArgumentsValid h = true := by
    unfold hashArgumentsValid at hv ⊢; rw [h10, h11, h12]; exact hv
  refine ⟨hv_h, ?_⟩
  have hrng : (g.getReg .x10).toNat + (g.getReg .x11).toNat ≤ MEMORY_BYTES := by
    unfold hashArgumentsValid rangeValid at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.1.1.2
  have hdiv : 64 * ((g.getReg .x11).toNat / 64 - 1 + 1) = (g.getReg .x11).toNat := by
    unfold hashArgumentsValid at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    omega
  have hrb : readBuffer h (g.getReg .x10).toNat (64 * ((g.getReg .x11).toNat / 64 - 1 + 1)) =
      readBuffer g (g.getReg .x10).toNat (64 * ((g.getReg .x11).toNat / 64 - 1 + 1)) := by
    have h1 : readBuffer h (g.getReg .x10).toNat (64 * ((g.getReg .x11).toNat / 64 - 1 + 1)) =
        readBuffer h0 (g.getReg .x10).toNat (64 * ((g.getReg .x11).toNat / 64 - 1 + 1)) := by
      unfold readBuffer; congr 1; apply Finset.sum_congr rfl
      intro i _; simp only [MachineState.getByte, hmem]
    rw [h1]
    apply hm.readBuffer_eq
    rw [hdiv]
    rcases hsafe.1 with h1 | h2
    · exact .inl h1
    · exact .inr ⟨h2, by simp only [MEMORY_BYTES] at hrng; omega⟩
  unfold hashInput; dsimp only
  have h10n : (h.getReg .x10).toNat = (g.getReg .x10).toNat := congrArg BitVec.toNat h10
  have h11n : (h.getReg .x11).toNat = (g.getReg .x11).toNat := congrArg BitVec.toNat h11
  generalize (h.getReg .x10).toNat = a10 at h10n ⊢
  generalize (h.getReg .x11).toNat = a11 at h11n ⊢
  subst h10n h11n
  exact congrArg (fun b => (⟨(g.getReg .x11).toNat / 64 - 1, b⟩ : Query)) hrb

end ShrincsGolfCandidate.S2769.Machine.KgVm

end -- VmExec
