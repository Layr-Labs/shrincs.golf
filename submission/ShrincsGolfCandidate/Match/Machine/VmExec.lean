import ShrincsGolfCandidate.Match.Machine.VmSpec

/-!
# RV64IM Bytecode VM v2.4 Execution Verification (`VmExec.lean`)

Verifies `emuKeygenImage`'s 200w VM v2.4 interpreter loop (`PV 114 .. PV 198`):
- 7-bit direct handler word offsets (no JTAB table or `x19` register);
- `emu_ordinary_step`: any cold guest instruction in `keygenImage` is simulated
  in `≤ 30` host steps and `≤ 30` host cycles;
- `emu_ecall_pre`, `emu_hash_post`, `emu_hash_input_eq`: cold guest `ECALL` (`HASH`/`HALT`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.Vm

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

/-! ### VM memory layout & `HostMatches kgUops64` invariant -/

abbrev VM_UOPS : Word := 0xe00000#64
abbrev VM_REGS : Word := 0xe08000#64

/-- Guest / VM-host correspondence invariant at `PC_VM_FETCH`. -/
structure HostMatches (uops : List (BitVec 64))
    (h g : MachineState) : Prop where
  pcH   : h.pc = PC_VM_FETCH
  s0H   : h.getReg .x8 = 0xdfe000#64
  s1H   : h.getReg .x9 = VM_REGS
  s2H   : h.getReg .x18 = g.pc
  s4H   : h.getReg .x20 = PC_HANDLERS_BASE
  uopsH : ∀ (idx : Nat) (hi : idx < uops.length),
    h.getMem (VM_UOPS + BitVec.ofNat 64 (8 * idx)) = uops[idx]'hi
  regsH : ∀ r : Reg, h.getMem (VM_REGS + BitVec.ofNat 64 (8 * r.toNat)) = g.getReg r
  memH  : ∀ a : Word, SafeWord a → h.getMem a = g.getMem a

private theorem safeWord_alignToDword {a : Word} (h : SafeWord a) : SafeWord (alignToDword a) := by
  have hal := alignToDword_toNat a
  rcases h with hlt | hge
  · left; omega
  · right; unfold VM_HI at *; omega

private theorem alignToDword_idemp (a : Word) : alignToDword (alignToDword a) = alignToDword a := by
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat, alignToDword_toNat]; omega

private theorem setMem_getMem_ne (s : MachineState) {a b : Word} (v : Word) (hne : b ≠ a) :
    (s.setMem a v).getMem b = s.getMem b := by
  simp [MachineState.setMem, MachineState.getMem, hne]

private theorem setMem_getMem_self (s : MachineState) (a v : Word) : (s.setMem a v).getMem a = v := by
  simp [MachineState.setMem, MachineState.getMem]

private theorem reg_toNat_lt (r : Reg) : r.toNat < 32 := by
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
    (h : k + len ≤ 181)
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

shrincs_block b_fetch_head := symRun {} ((vmKgCode.drop 102).take 12) (PV 102) 20
shrincs_block b_fetch_rs2  := symRun {} ((vmKgCode.drop 114).take 2)  (PV 114) 10
shrincs_block b_vm_disp    := symRun {} ((vmKgCode.drop 116).take 4)  (PV 116) 10
shrincs_block b_h_jal      := symRun {} ((vmKgCode.drop 120).take 2)  (PV 120) 10
shrincs_block b_br_taken   := symRun {} ((vmKgCode.drop 121).take 2)  (PV 121) 10
shrincs_block b_wb_chk     := symRun {} ((vmKgCode.drop 122).take 1)  (PV 122) 10
shrincs_block b_wb_st      := symRun {} ((vmKgCode.drop 123).take 3)  (PV 123) 10
shrincs_block b_h_jalr     := symRun {} ((vmKgCode.drop 172).take 3)  (PV 172) 10
shrincs_block b_h_ecall_ld := symRun {} ((vmKgCode.drop 175).take 4)  (PV 175) 10
shrincs_block b_h_ecall_j  := symRun {} ((vmKgCode.drop 180).take 1)  (PV 180) 10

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
    (_hlt : (gpc.toNat - 0x1000) / 4 < 942) :
    0xdfe000#64 + (gpc <<< ((1#64 : Word).toNat % 64)) =
      VM_UOPS + BitVec.ofNat 64 (8 * ((gpc.toNat - 0x1000) / 4)) := by
  have hsh : ((1#64 : Word).toNat % 64) = 1 := by decide
  rw [hsh]
  apply BitVec.eq_of_toNat_eq
  simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  omega

theorem uop_ptr_valid (idx : Nat) (hi : idx < 942) :
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx)) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 1#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 2#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 3#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 4#64) 4 = true ∧
    (VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat % 8 = 0 := by
  have hto : (VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat = 0xe00000 + 8 * idx := by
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
    accessValid (VM_REGS + BitVec.ofNat 64 (8 * r.toNat)) 8 = true := by
  have hr : r.toNat < 32 := reg_toNat_lt r
  apply accessValid_of_nat _ 8
    (by simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES]; omega)
    (by simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

theorem reg_ptr_align (r : Reg) :
    alignToDword (VM_REGS + BitVec.ofNat 64 (8 * r.toNat)) =
      VM_REGS + BitVec.ofNat 64 (8 * r.toNat) := by
  have hr : r.toNat < 32 := reg_toNat_lt r
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat]
  simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem uop_ptr_align (idx : Nat) (_hi : idx < 942) :
    alignToDword (VM_UOPS + BitVec.ofNat 64 (8 * idx)) =
      VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat]
  simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem uop_align_ne_reg (idx : Nat) (hi : idx < 942) (r : Reg) :
    VM_UOPS + BitVec.ofNat 64 (8 * idx) ≠ VM_REGS + BitVec.ofNat 64 (8 * r.toNat) := by
  have hr : r.toNat < 32 := reg_toNat_lt r
  intro h
  have ht := congrArg BitVec.toNat h
  simp only [VM_UOPS, VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at ht
  omega

theorem reg_align_ne_safe (a : Word) (ha : SafeWord a) (r : Reg) :
    a ≠ VM_REGS + BitVec.ofNat 64 (8 * r.toNat) := by
  have hr : r.toNat < 32 := reg_toNat_lt r
  intro h; rw [h] at ha
  rcases ha with hlo | hhi
  · simp only [VM_REGS, VM_LO, BitVec.toNat_add, BitVec.toNat_ofNat] at hlo; omega
  · simp only [VM_REGS, VM_HI, BitVec.toNat_add, BitVec.toNat_ofNat] at hhi; omega

theorem safe_align_ne_uop (a : Word) (ha : SafeWord a) (idx : Nat) (hi : idx < 942) :
    VM_UOPS + BitVec.ofNat 64 (8 * idx) ≠ alignToDword a := by
  intro h
  have hs := safeWord_alignToDword ha; rw [← h] at hs
  rcases hs with h1 | h1
  · simp only [VM_UOPS, VM_LO, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
  · simp only [VM_UOPS, VM_HI, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega

theorem reg_align_ne_reg {r r' : Reg} (hne : r' ≠ r) :
    VM_REGS + BitVec.ofNat 64 (8 * r'.toNat) ≠ VM_REGS + BitVec.ofNat 64 (8 * r.toNat) := by
  intro h
  have ht := congrArg BitVec.toNat h
  have hr1 : r'.toNat < 32 := reg_toNat_lt r'
  have hr2 : r.toNat < 32 := reg_toNat_lt r
  simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at ht
  apply hne
  have heq : r'.toNat = r.toNat := by omega
  cases r <;> cases r' <;> simp_all [Reg.toNat]

private theorem byte_and_1_ne_zero (n : Nat) (hn : n < 256) :
    ((BitVec.ofNat 64 n &&& 1#64) != 0#64) = decide (n % 2 = 1) := by
  have : n < 256 := hn
  interval_cases n <;> decide

private theorem pc_add_op_and_not1 (n : Nat) (hn : n < 256) :
    ((PC_HANDLERS_BASE + BitVec.ofNat 64 n) &&& 0xfffffffffffffffe#64) =
      ((PC_HANDLERS_BASE + BitVec.ofNat 64 (n - n % 2)) &&& ~~~1#64) := by
  have : n < 256 := hn
  interval_cases n <;> decide

private theorem zext_extractByte_eq (u : BitVec 64) (bo : Nat) :
    (extractByte u bo).zeroExtend 64 = BitVec.ofNat 64 (u.extractLsb' (8 * bo) 8).toNat := by
  rw [extractByte_eq_extractLsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]

/-! ### Fetch-Decode-Dispatch (`PV 114 .. PV 132` -> handler) -/

theorem step_fetch_disp {h g : MachineState} {idx : Nat} {u : Word} {rd rs1 rs2 : Reg}
    (hm : HostMatches kgUops64 h g)
    (hpc_idx : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0 ∧ (g.pc.toNat - 0x1000) / 4 = idx)
    (hidx : idx < keygenCode.length)
    (hu_at : u = kgUops64[idx]'(by rw [kgUops_len]; exact hidx))
    (hrd : uopRd8 u = 8 * rd.toNat)
    (hrs1 : uopRs1_8 u = 8 * rs1.toNat)
    (hrs2 : uopRs2_8 u = 8 * rs2.toNat) :
    ∃ hd k, k ≤ 18 ∧ Steps emuKeygenImage h k k hd ∧
      hd.pc = ((PC_HANDLERS_BASE + BitVec.ofNat 64 (uopBase u)) &&& ~~~1#64) ∧
      hd.getReg .x8  = 0xdfe000#64 ∧
      hd.getReg .x9  = VM_REGS ∧
      hd.getReg .x18 = g.pc + 4#64 ∧
      hd.getReg .x20 = PC_HANDLERS_BASE ∧
      hd.getReg .x7  = g.getReg rs1 + uopImm u ∧
      hd.getReg .x10 = g.getReg rs1 ∧
      hd.getReg .x11 = (if uopUseImm u then uopImm u else g.getReg rs2) ∧
      hd.getReg .x28 = BitVec.ofNat 64 (8 * rd.toNat) ∧
      hd.getReg .x31 = uopImm u ∧
      (∀ a, hd.getMem a = h.getMem a) := by
  have hptr : 0xdfe000#64 + (g.pc <<< ((1#64 : Word).toNat % 64)) =
      VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
    rw [← hpc_idx.2.2]
    exact uop_ptr_eq g.pc hpc_idx.1 hpc_idx.2.1 (by have hlen : keygenCode.length = 942 := (by decide +kernel); omega)
  have huop_mem : h.getMem (VM_UOPS + BitVec.ofNat 64 (8 * idx)) = u := by
    rw [hu_at]; exact hm.uopsH idx (by rw [kgUops_len]; exact hidx)
  have hv_uop := uop_ptr_valid idx (by have hlen : keygenCode.length = 942 := (by decide +kernel); omega)
  have hv_rs1 := reg_ptr_valid rs1
  have hv_rs2 := reg_ptr_valid rs2
  have h_b0 : (extractByte u 0).zeroExtend 64 = BitVec.ofNat 64 (uopOp u) :=
    zext_extractByte_eq u 0
  have h_b1 : (extractByte u 1).zeroExtend 64 = BitVec.ofNat 64 (8 * rd.toNat) := by
    rw [zext_extractByte_eq u 1]; exact congrArg (BitVec.ofNat 64) hrd
  have h_b2 : (extractByte u 2).zeroExtend 64 = BitVec.ofNat 64 (8 * rs1.toNat) := by
    rw [zext_extractByte_eq u 2]; exact congrArg (BitVec.ofNat 64) hrs1
  have h_b3 : (extractByte u 3).zeroExtend 64 = BitVec.ofNat 64 (8 * rs2.toNat) := by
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
  have h1_s0 : h1.getReg .x8  = 0xdfe000#64 := hm.s0H
  have h1_s1 : h1.getReg .x9  = VM_REGS := hm.s1H
  have h1_s2 : h1.getReg .x18 = g.pc := hm.s2H
  have h1_s4 : h1.getReg .x20 = PC_HANDLERS_BASE := hm.s4H
  have h1_mem : ∀ a, h1.getMem a = h.getMem a := fun _ => rfl
  have h1_t1 : h1.getReg .x6 = BitVec.ofNat 64 (uopOp u) := by
    change (extractByte (h.getMem (h.getReg .x8 + (h.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 0).zeroExtend 64 = _
    rw [hm.s0H, hm.s2H, hptr, huop_mem, h_b0]
  have h1_t3 : h1.getReg .x28 = BitVec.ofNat 64 (8 * rd.toNat) := by
    change (extractByte (h.getMem (h.getReg .x8 + (h.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 1).zeroExtend 64 = _
    rw [hm.s0H, hm.s2H, hptr, huop_mem, h_b1]
  have h1_t5 : h1.getReg .x30 = BitVec.ofNat 64 (8 * rs2.toNat) := by
    change (extractByte (h.getMem (h.getReg .x8 + (h.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 3).zeroExtend 64 = _
    rw [hm.s0H, hm.s2H, hptr, huop_mem, h_b3]
  have h1_t6 : h1.getReg .x31 = uopImm u := by
    change (extractWord32 (h.getMem (h.getReg .x8 + (h.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 1).signExtend 64 = _
    rw [hm.s0H, hm.s2H, hptr, huop_mem, h_w1]
  have h1_a0 : h1.getReg .x10 = g.getReg rs1 := by
    change h.getMem (h.getReg .x9 + (extractByte (h.getMem (h.getReg .x8 + (h.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 2).zeroExtend 64) = _
    rw [hm.s0H, hm.s1H, hm.s2H, hptr, huop_mem, h_b2, hm.regsH rs1]
  have h1_a1 : h1.getReg .x11 = uopImm u := h1_t6
  have h1_pc_eq : h1.pc = if uopUseImm u then PV 116 else PV 114 := by
    simp only [h1, Result.toState_pc, b_fetch_head.res, E.eval, BinOp.eval, CmpOp.eval,
      UnOp.eval, LoadKind.fromWord, Addr.eval, hm.s0H, hm.s2H, hptr, huop_mem, h_b0]
    rw [byte_and_1_ne_zero (uopOp u) (u.extractLsb' 0 8).isLt]
    unfold uopUseImm; split <;> decide
  have hreach_disp :
      ∃ h2 k2, k2 ≤ 14 ∧ Steps emuKeygenImage h k2 k2 h2 ∧
      h2.pc = PV 116 ∧
      h2.getReg .x8  = 0xdfe000#64 ∧
      h2.getReg .x9  = VM_REGS ∧
      h2.getReg .x18 = g.pc ∧
      h2.getReg .x20 = PC_HANDLERS_BASE ∧
      h2.getReg .x6  = BitVec.ofNat 64 (uopOp u) ∧
      h2.getReg .x10 = g.getReg rs1 ∧
      h2.getReg .x11 = (if uopUseImm u then uopImm u else g.getReg rs2) ∧
      h2.getReg .x28 = BitVec.ofNat 64 (8 * rd.toNat) ∧
      h2.getReg .x31 = uopImm u ∧
      (∀ a, h2.getMem a = h.getMem a) := by
    cases himm : uopUseImm u
    · rw [himm] at h1_pc_eq
      have hobl2 : b_fetch_rs2.res.obligs h1 := by
        simp only [Result.obligs, b_fetch_rs2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          BinOp.eval, h1_s1, h1_t5, BitVec.add_zero]
        exact hv_rs2
      have st2 := vmBlk b_fetch_rs2 (by decide) h1 h1_pc_eq hobl2
      refine ⟨b_fetch_rs2.res.toState h1, 14, le_rfl, st1.trans st2, rfl,
        h1_s0, h1_s1, h1_s2, h1_s4, h1_t1, h1_a0, ?_, h1_t3, h1_t6, fun _ => rfl⟩
      change h1.getMem (h1.getReg .x9 + h1.getReg .x30) = g.getReg rs2
      rw [h1_s1, h1_t5, h1_mem, hm.regsH rs2]
    · rw [himm] at h1_pc_eq
      exact ⟨h1, 12, by decide, st1, h1_pc_eq,
        h1_s0, h1_s1, h1_s2, h1_s4, h1_t1, h1_a0, h1_a1, h1_t3, h1_t6, h1_mem⟩
  obtain ⟨h2, k2, hk2, st12, h2_pc, h2_s0, h2_s1, h2_s2, h2_s4,
          h2_t1, h2_a0, h2_a1, h2_t3, h2_t6, h2_mem⟩ := hreach_disp
  have st3 := vmBlk b_vm_disp (by decide) h2 h2_pc trivial
  set h3 := b_vm_disp.res.toState h2
  have h3_pc : h3.pc = ((PC_HANDLERS_BASE + BitVec.ofNat 64 (uopBase u)) &&& ~~~1#64) := by
    change (h2.getReg .x20 + h2.getReg .x6) &&& 0xfffffffffffffffe#64 = _
    rw [h2_s4, h2_t1]
    exact pc_add_op_and_not1 (uopOp u) (u.extractLsb' 0 8).isLt
  have h3_t2 : h3.getReg .x7 = g.getReg rs1 + uopImm u := by
    change h2.getReg .x10 + h2.getReg .x31 = _
    exact congrArg₂ (· + ·) h2_a0 h2_t6
  refine ⟨h3, k2 + 4, by omega,
    Steps.of_eq (st12.trans st3)
      (by dsimp only [b_vm_disp.res])
      (by dsimp only [b_vm_disp.res]),
    h3_pc, h2_s0, h2_s1, ?_, h2_s4, h3_t2, h2_a0, h2_a1, h2_t3, h2_t6, fun a => h2_mem a⟩
  change h2.getReg .x18 + 4#64 = g.pc + 4#64; rw [h2_s2]

/-! ### Writeback (`PC_VM_WB`) & Branch-Taken (`PC_VM_BR_TAKEN`) -/

theorem step_vm_wb {h h0 g : MachineState} {rd : Reg} {val newpc : Word}
    (hm0 : HostMatches kgUops64 h0 g)
    (hpc : h.pc = PC_VM_WB)
    (hs0 : h.getReg .x8 = 0xdfe000#64)
    (hs1 : h.getReg .x9 = VM_REGS)
    (hs2 : h.getReg .x18 = newpc)
    (hs4 : h.getReg .x20 = PC_HANDLERS_BASE)
    (ha0 : h.getReg .x10 = val)
    (ht3 : h.getReg .x28 = BitVec.ofNat 64 (8 * rd.toNat))
    (hmem : ∀ a, h.getMem a = h0.getMem a) :
    ∃ h' k, k ≤ 4 ∧ Steps emuKeygenImage h k k h' ∧
      HostMatches kgUops64 h' ((g.setReg rd val).setPC newpc) := by
  have st1 := vmBlk b_wb_chk (by decide) h hpc trivial
  set h1 := b_wb_chk.res.toState h
  have h1_mem : ∀ a, h1.getMem a = h0.getMem a := hmem
  by_cases hrd0 : rd = .x0
  · subst hrd0
    have h1_pc : h1.pc = PC_VM_FETCH := by
      simp only [h1, Result.toState_pc, b_wb_chk.res, E.eval, CmpOp.eval, ht3]; decide
    refine ⟨h1, 1, by decide, st1, ?_⟩
    exact {
      pcH := h1_pc, s0H := hs0, s1H := hs1, s2H := hs2, s4H := hs4
      uopsH := fun idx hi => (h1_mem _).trans (hm0.uopsH idx hi)
      regsH := fun r => by
        rw [h1_mem, hm0.regsH r, MachineState.getReg_setPC]
        simp [MachineState.setReg]
      memH := fun a ha => (h1_mem a).trans (hm0.memH a ha) }
  · have hne0 : BitVec.ofNat 64 (8 * rd.toNat) ≠ 0#64 := by
      have hrlt : rd.toNat < 32 := reg_toNat_lt rd
      have hrpos : rd.toNat ≠ 0 := by intro h0; apply hrd0; cases rd <;> simp_all [Reg.toNat]
      intro h; have ht := congrArg BitVec.toNat h; simp at ht; omega
    have h1_pc : h1.pc = PV 123 := by
      simp only [h1, Result.toState_pc, b_wb_chk.res, E.eval, CmpOp.eval, ht3,
        beq_iff_eq, hne0, ↓reduceIte]; decide
    have h1_s1 : h1.getReg .x9 = VM_REGS := hs1
    have h1_t3 : h1.getReg .x28 = BitVec.ofNat 64 (8 * rd.toNat) := ht3
    have h1_a0 : h1.getReg .x10 = val := ha0
    have hobl2 : b_wb_st.res.obligs h1 := by
      simp only [Result.obligs, b_wb_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        BinOp.eval, h1_s1, h1_t3, BitVec.add_zero]
      exact reg_ptr_valid rd
    have st2 := vmBlk b_wb_st (by decide) h1 h1_pc hobl2
    set h2 := b_wb_st.res.toState h1
    have h2_mem : ∀ a, h2.getMem a =
        if a = VM_REGS + BitVec.ofNat 64 (8 * rd.toNat) then val else h0.getMem a := by
      intro a
      simp only [h2, Result.toState_getMem, b_wb_st.res, memEval, Addr.eval, E.eval,
        BinOp.eval, h1_s1, h1_t3, h1_a0, BitVec.add_zero, h1_mem]
    refine ⟨h2, 4, le_rfl,
      Steps.of_eq (st1.trans st2) (by dsimp only [b_wb_chk.res, b_wb_st.res])
        (by dsimp only [b_wb_chk.res, b_wb_st.res]), ?_⟩
    exact {
      pcH := rfl, s0H := hs0, s1H := hs1, s2H := hs2, s4H := hs4
      uopsH := fun idx hi => by
        have hi942 : idx < 942 := by have hlen : kgUops64.length = 942 := (by decide +kernel); omega
        rw [h2_mem, if_neg (uop_align_ne_reg idx hi942 rd)]; exact hm0.uopsH idx hi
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
    (hs0 : h.getReg .x8 = 0xdfe000#64)
    (hs1 : h.getReg .x9 = VM_REGS)
    (hs2 : h.getReg .x18 = g.pc + 4#64)
    (hs4 : h.getReg .x20 = PC_HANDLERS_BASE)
    (ht3 : h.getReg .x28 = 0#64)
    (ht6 : h.getReg .x31 = imm)
    (hmem : ∀ a, h.getMem a = h0.getMem a) :
    ∃ h', Steps emuKeygenImage h 2 2 h' ∧
      HostMatches kgUops64 h' (g.setPC (g.pc + (imm + 4#64))) := by
  have st := vmBlk b_br_taken (by decide) h hpc trivial
  set h1 := b_br_taken.res.toState h
  have h1_mem : ∀ a, h1.getMem a = h0.getMem a := hmem
  have h1_pc : h1.pc = PC_VM_FETCH := by
    simp only [h1, Result.toState_pc, b_br_taken.res, E.eval, CmpOp.eval, ht3]; decide
  refine ⟨h1, st, ?_⟩
  exact {
    pcH := h1_pc, s0H := hs0, s1H := hs1
    s2H := by
      change h.getReg .x18 + h.getReg .x31 = g.pc + (imm + 4#64)
      rw [hs2, ht6]; bv_omega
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

def loadHandlerOk (k : Nat) (lk : LoadKind) : Bool :=
  match vmKgCode[k]?, vmKgCode[k + 1]? with
  | some wl, some wj =>
    match decodeInstruction wl, decodeInstruction wj with
    | some il, some (.base (.JAL .x0 off)) =>
      match classify il with
      | some (.load lk' .x10 .x7 0#64) =>
        lk' == lk && instructionCycles il == 1 &&
          PV (k + 1) + signExtend21 off == PC_VM_WB
      | _ => false
    | _, _ => false
  | _, _ => false

theorem step_load_op {k : Nat} {lk : LoadKind} {h : MachineState}
    (hok : loadHandlerOk k lk = true) (hpc : h.pc = PV k)
    (hv : accessValid (h.getReg .x7) lk.width = true) :
    Steps emuKeygenImage h 2 2
      ((h.setReg .x10 (lk.read h (h.getReg .x7))).setPC PC_VM_WB) := by
  unfold loadHandlerOk at hok
  split at hok; case h_2 => cases hok
  rename_i wl wj hwl hwj
  split at hok; case h_2 => cases hok
  rename_i il off hdl hdj
  split at hok; case h_2 => cases hok
  rename_i lk' hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨rfl, hcyc⟩, htgt⟩ := hok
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
  have st2 := step_j_at hwj hdj h1_pc htgt
  have h1_eq : h1.setPC PC_VM_WB = (h.setReg .x10 (lk'.read h (h.getReg .x7))).setPC PC_VM_WB := by
    simp only [h1, BitVec.add_zero, MachineState.setPC]
  exact h1_eq ▸ (st1.trans st2)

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

def branchHandlerOk (k : Nat) (op : CmpOp) : Bool :=
  match vmKgCode[k]?, vmKgCode[k + 1]? with
  | some wb, some wj =>
    match decodeInstruction wb, decodeInstruction wj with
    | some ib, some (.base (.JAL .x0 offj)) =>
      match classify ib with
      | some (.branch op' .x10 .x11 off) =>
        op' == op && instructionCycles ib == 1 &&
          PV k + off == PC_VM_BR_TAKEN &&
          PV (k + 1) + signExtend21 offj == PC_VM_FETCH
      | _ => false
    | _, _ => false
  | _, _ => false

theorem step_branch_op {k : Nat} {op : CmpOp} {h : MachineState}
    (hok : branchHandlerOk k op = true) (hpc : h.pc = PV k) :
    ∃ n, n ≤ 2 ∧
      Steps emuKeygenImage h n n
        (h.setPC (if op.eval (h.getReg .x10) (h.getReg .x11) then PC_VM_BR_TAKEN else PC_VM_FETCH)) := by
  unfold branchHandlerOk at hok
  split at hok; case h_2 => cases hok
  rename_i wb wj hwb hwj
  split at hok; case h_2 => cases hok
  rename_i ib offj hdb hdj
  split at hok; case h_2 => cases hok
  rename_i op' off hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨rfl, hcyc⟩, htgtb⟩, htgtj⟩ := hok
  have hfb : fetch emuKeygenImage h = some ib := by rw [vm_fetch_word k wb hwb h hpc, hdb]
  by_cases hcond : op'.eval (h.getReg .x10) (h.getReg .x11) = true
  · refine ⟨1, by decide, ?_⟩
    rw [if_pos hcond]
    have hmb : (Micro.branch op' .x10 .x11 off).exec h = some (h.setPC PC_VM_BR_TAKEN) := by
      simp only [Micro.exec, hcond, ↓reduceIte, hpc, htgtb]
    have st1 := Steps.of_micro hfb hcl hmb; rw [hcyc] at st1; exact st1
  · refine ⟨2, le_rfl, ?_⟩
    rw [if_neg hcond]
    have hmb : (Micro.branch op' .x10 .x11 off).exec h = some (h.setPC (h.pc + 4#64)) := by
      simp only [Micro.exec, if_neg hcond]; rfl
    have st1 := Steps.of_micro hfb hcl hmb; rw [hcyc] at st1
    have h1_pc : (h.setPC (h.pc + 4#64)).pc = PV (k + 1) := by
      change h.pc + 4#64 = PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
      simp only [PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have st2 := step_j_at hwj hdj h1_pc htgtj
    have hset : (h.setPC (h.pc + 4#64)).setPC PC_VM_FETCH = h.setPC PC_VM_FETCH := by
      simp [MachineState.setPC]
    exact hset ▸ (st1.trans st2)

theorem alu_dispatch_ok :
    ∀ b < 120, ∀ op, uopBinOp b = some op →
      ((PC_HANDLERS_BASE + BitVec.ofNat 64 b) &&& ~~~1#64) = PV (120 + b / 4) ∧
      ∃ cyc ≤ 5, aluHandlerOk (120 + b / 4) op cyc = true := by
  intro b hb op hop
  have hb_cases : b = 24 ∨ b = 32 ∨ b = 40 ∨ b = 48 ∨ b = 56 ∨ b = 64 ∨ b = 72 ∨ b = 80 ∨
      b = 88 ∨ b = 96 ∨ b = 104 ∨ b = 112 := by
    unfold uopBinOp at hop; split at hop <;> simp_all
  rcases hb_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [uopBinOp, Option.some.injEq] at hop <;> subst hop <;> refine ⟨by decide, ?_⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩

theorem load_dispatch_ok :
    ∀ b, 120 ≤ b → b < 152 → ∀ lk, uopLoadKind b = some lk →
      ((PC_HANDLERS_BASE + BitVec.ofNat 64 b) &&& ~~~1#64) = PV (120 + b / 4) ∧
      loadHandlerOk (120 + b / 4) lk = true := by
  intro b hlo hhi lk hlk
  have hb_cases : b = 120 ∨ b = 128 ∨ b = 136 ∨ b = 144 := by
    unfold uopLoadKind at hlk; split at hlk <;> simp_all
  rcases hb_cases with rfl | rfl | rfl | rfl <;>
    simp only [uopLoadKind, Option.some.injEq] at hlk <;> subst hlk <;> decide

theorem store_dispatch_ok :
    ∀ b, 152 ≤ b → b < 176 → ∀ sk, uopStoreKind b = some sk →
      ((PC_HANDLERS_BASE + BitVec.ofNat 64 b) &&& ~~~1#64) = PV (120 + b / 4) ∧
      storeHandlerOk (120 + b / 4) sk = true := by
  intro b hlo hhi sk hsk
  have hb_cases : b = 152 ∨ b = 160 ∨ b = 168 := by
    unfold uopStoreKind at hsk; split at hsk <;> simp_all
  rcases hb_cases with rfl | rfl | rfl <;>
    simp only [uopStoreKind, Option.some.injEq] at hsk <;> subst hsk <;> decide

def BranchRun (k : Nat) (op : CmpOp) : Prop :=
  ∀ h : MachineState, h.pc = PV k →
    ∃ n, n ≤ 3 ∧ Steps emuKeygenImage h n n
      (if op.eval (h.getReg .x10) (h.getReg .x11) then h.setPC PC_VM_BR_TAKEN
       else h.setPC PC_VM_FETCH)

private theorem plain_branch {k : Nat} {op : CmpOp} (hok : branchHandlerOk k op = true) :
    BranchRun k op := fun h hpc => by
  obtain ⟨n, hn, st⟩ := step_branch_op hok hpc
  cases hc : op.eval (h.getReg .x10) (h.getReg .x11) <;> simp_all <;> exact ⟨n, by omega, st⟩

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

private theorem shared_branch {k : Nat} {op next : CmpOp} (first : firstTest k op = true)
    (second : branchHandlerOk (k + 1) next = true)
    (miss : ∀ a b : Word, op.eval a b ≠ true → next.eval a b ≠ true) :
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
  · refine ⟨1, by decide, ?_⟩
    rw [if_pos hcond]
    have hmb : (Micro.branch op' .x10 .x11 off).exec h = some (h.setPC PC_VM_BR_TAKEN) := by
      simp only [Micro.exec, hcond, ↓reduceIte, hpc, htgt]
    have st1 := Steps.of_micro hfb hcb hmb; rw [hcyc] at st1; exact st1
  · rw [if_neg hcond]
    have hmb : (Micro.branch op' .x10 .x11 off).exec h = some (h.setPC (h.pc + 4#64)) := by
      simp only [Micro.exec, if_neg hcond]; rfl
    have st1 := Steps.of_micro hfb hcb hmb; rw [hcyc] at st1
    have h1_pc : (h.setPC (h.pc + 4#64)).pc = PV (k + 1) := by
      change h.pc + 4#64 = PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
      simp only [PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨n2, hn2, st2⟩ := step_branch_op second h1_pc
    rw [if_neg (show next.eval ((h.setPC (h.pc + 4#64)).getReg .x10)
      ((h.setPC (h.pc + 4#64)).getReg .x11) ≠ true from miss _ _ hcond)] at st2
    have hset : (h.setPC (h.pc + 4#64)).setPC PC_VM_FETCH = h.setPC PC_VM_FETCH := by
      simp [MachineState.setPC]
    exact ⟨1 + n2, by omega, hset ▸ (st1.trans st2)⟩

theorem branch_dispatch_ok :
    ∀ b, 176 ≤ b → b < 208 → ∀ op, uopCmpOp b = some op →
      ((PC_HANDLERS_BASE + BitVec.ofNat 64 b) &&& ~~~1#64) = PV (120 + b / 4) ∧
      BranchRun (120 + b / 4) op := by
  intro b hlo hhi op hop
  have hb_cases : b = 176 ∨ b = 180 ∨ b = 188 ∨ b = 192 ∨ b = 200 := by
    unfold uopCmpOp at hop; split at hop <;> simp_all
  rcases hb_cases with rfl | rfl | rfl | rfl | rfl <;>
    simp only [uopCmpOp, Option.some.injEq] at hop <;> subst hop <;> refine ⟨by decide, ?_⟩
  · apply shared_branch (next := .eq) (by decide) (by decide)
    intro a b h he; simp [CmpOp.eval] at he; subst b; simp [CmpOp.eval, BitVec.ult] at h
  · exact plain_branch (by decide)
  · apply shared_branch (next := .ltu) (by decide) (by decide)
    intro a b h; simp [CmpOp.eval] at h; subst b; simp [CmpOp.eval, BitVec.ult]
  · exact plain_branch (by decide)
  · exact plain_branch (by decide)

theorem emu_ordinary_step {h g g' : MachineState} {i : Instruction}
    (hm : HostMatches kgUops64 h g)
    (hf : fetch keygenImage g = some i)
    (hs : ordinaryStep g i = some g')
    (hsafe : SafeInstr g i) :
    ∃ h' k c, k ≤ 30 ∧ c ≤ 30 ∧ Steps emuKeygenImage h k c h' ∧
      HostMatches kgUops64 h' g' := by
  unfold fetch at hf
  by_cases hgpc : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0
  case neg => simp [hgpc] at hf
  simp only [hgpc, and_self, ↓reduceIte] at hf
  set idx := (g.pc.toNat - 0x1000) / 4
  cases hget : keygenImage.code[idx]? with
  | none => rw [hget] at hf; cases hf
  | some w =>
    rw [hget] at hf
    have hidx : idx < keygenCode.length := (List.getElem?_eq_some_iff.mp hget).1
    have hw_eq : keygenCode[idx]'hidx = w := (List.getElem?_eq_some_iff.mp hget).2
    have hok := kgUops_ok_get idx hidx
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
      have hm_match : uopMatchesMicro u m = true := by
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
          obtain ⟨⟨⟨⟨hbop, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩ := hm_match
          have hb24 : uopBase u < 120 := by
            unfold uopBinOp at hbop; split at hbop <;> simp_all
          obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                  _, hd_a0, hd_a1, hd_t3, _, hd_mem⟩ :=
            step_fetch_disp hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
          rw [hnu] at hd_a1; simp only [Bool.false_eq_true, ↓reduceIte] at hd_a1
          obtain ⟨hpc_alu, cyc, hcyc, halu⟩ := alu_dispatch_ok (uopBase u) hb24 op hbop
          rw [hpc_alu] at hd_pc
          have sta := step_alu_op halu hd_pc; rw [hd_a0, hd_a1] at sta
          set ha := (hd.setReg .x10 (op.eval (g.getReg rs1) (g.getReg rs2))).setPC PC_VM_WB
          obtain ⟨hf', kw, hkw, stw, hmf⟩ :=
            step_vm_wb (h := ha) hm rfl
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s0)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s1)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s2)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s4)
              (setReg_x10_setPC_getReg_eq _ _ _)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t3) hd_mem
          exact ⟨hf', kd + 2 + kw, kd + (cyc + 1) + kw, by omega, by omega, (std.trans sta).trans stw, hmf⟩
        case reg.imm rs1 v =>
          obtain ⟨⟨⟨⟨⟨hbop, hu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
          have hb24 : uopBase u < 120 := by
            unfold uopBinOp at hbop; split at hbop <;> simp_all
          obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                  _, hd_a0, hd_a1, hd_t3, _, hd_mem⟩ :=
            step_fetch_disp (rs2 := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
          rw [hu, himm] at hd_a1; simp only [↓reduceIte] at hd_a1
          obtain ⟨hpc_alu, cyc, hcyc, halu⟩ := alu_dispatch_ok (uopBase u) hb24 op hbop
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
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t3) hd_mem
          exact ⟨hf', kd + 2 + kw, kd + (cyc + 1) + kw, by omega, by omega, (std.trans sta).trans stw, hmf⟩
        case imm.imm v v0 =>
          cases op <;> simp at hm_match
          obtain ⟨⟨⟨⟨⟨⟨hv0, hb0⟩, hu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
          subst hv0
          obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                  _, hd_a0, hd_a1, hd_t3, _, hd_mem⟩ :=
            step_fetch_disp (rs1 := .x0) (rs2 := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
          rw [hu, himm] at hd_a1; simp only [↓reduceIte] at hd_a1
          rw [getReg_x0_eq_zero] at hd_a0
          rw [hb0] at hd_pc
          have hd_pc' : hd.pc = PV 126 := hd_pc.trans (by decide)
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
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t3) hd_mem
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
        have hbrng : 120 ≤ uopBase u ∧ uopBase u < 152 := by
          unfold uopLoadKind at hblk; split at hblk <;> simp_all
        obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                hd_t2, _, _, hd_t3, _, hd_mem⟩ :=
          step_fetch_disp (rs2 := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
        obtain ⟨hpc_ld, hldok⟩ := load_dispatch_ok (uopBase u) hbrng.1 hbrng.2 lk hblk
        rw [hpc_ld] at hd_pc
        rw [himm] at hd_t2
        have hv_hd : accessValid (hd.getReg .x7) lk.width = true := by rw [hd_t2]; exact hv
        have stl := step_load_op hldok hd_pc hv_hd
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
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t3) hd_mem
        exact ⟨hf', kd + 2 + kw, kd + 2 + kw, by omega, by omega, (std.trans stl).trans stw, hmf⟩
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
        have hbrng : 152 ≤ uopBase u ∧ uopBase u < 176 := by
          unfold uopStoreKind at hbsk; split at hbsk <;> simp_all
        obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                hd_t2, _, hd_a1, _, _, hd_mem⟩ :=
          step_fetch_disp (rd := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
        rw [hnu] at hd_a1; simp only [Bool.false_eq_true, ↓reduceIte] at hd_a1
        rw [himm] at hd_t2
        obtain ⟨hdisp, hst_ok⟩ := store_dispatch_ok (uopBase u) hbrng.1 hbrng.2 sk hbsk
        have hd_pc' : hd.pc = PV (120 + uopBase u / 4) := hd_pc.trans hdisp
        have hv_hd : accessValid (hd.getReg .x7) sk.width = true := by rw [hd_t2]; exact hv
        obtain ⟨hf', st_s, hf_pc, hf_reg, hf_mem⟩ := step_store_op hst_ok hd_pc' hv_hd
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
        refine ⟨hf', kd + 2, kd + 2, by omega, by omega, std.trans st_s, ?_⟩
        exact {
          pcH := hf_pc
          s0H := (hf_reg .x8).trans hd_s0
          s1H := (hf_reg .x9).trans hd_s1
          s2H := (hf_reg .x18).trans hd_s2
          s4H := (hf_reg .x20).trans hd_s4
          uopsH := fun idx' hi' => by
            have hi942 : idx' < 942 := by have hlen : kgUops64.length = 942 := (by decide +kernel); omega
            rw [hwrite_ne' _ (safe_align_ne_uop _ hsafe_a idx' hi942), hd_mem]; exact hm.uopsH idx' hi'
          regsH := fun r => by
            rw [hwrite_ne' _ (reg_align_ne_safe _ (safeWord_alignToDword hsafe_a) r).symm,
              hd_mem, MachineState.getReg_setPC, hg_reg_sk]; exact hm.regsH r
          memH := fun a ha => (hwrite_eq a ha).trans (MachineState.getMem_setPC).symm }
      | branch op rs1 rs2 off =>
        simp only [uopMatchesMicro, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm_match
        obtain ⟨⟨⟨⟨⟨hbop, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
        simp only [Micro.exec, Option.some.injEq] at hm_exec; subst hm_exec
        have hbrng : 176 ≤ uopBase u ∧ uopBase u < 208 := by
          unfold uopCmpOp at hbop; split at hbop <;> simp_all
        obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                _, hd_a0, hd_a1, hd_t3, hd_t6, hd_mem⟩ :=
          step_fetch_disp (rd := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
        rw [hnu] at hd_a1; simp only [Bool.false_eq_true, ↓reduceIte] at hd_a1
        obtain ⟨hpc_br, hbrok⟩ := branch_dispatch_ok (uopBase u) hbrng.1 hbrng.2 op hbop
        rw [hpc_br] at hd_pc
        obtain ⟨nb, hnb, stb⟩ := hbrok hd hd_pc
        rw [hd_a0, hd_a1] at stb
        by_cases hcond : op.eval (g.getReg rs1) (g.getReg rs2) = true
        · rw [if_pos hcond] at stb ⊢
          obtain ⟨hf', stt, hmf⟩ :=
            step_vm_br_taken (h := hd.setPC PC_VM_BR_TAKEN) hm rfl
              hd_s0 hd_s1 hd_s2 hd_s4 hd_t3 hd_t6 hd_mem
          rw [himm] at hmf
          exact ⟨hf', kd + nb + 2, kd + nb + 2, by omega, by omega, (std.trans stb).trans stt, hmf⟩
        · rw [if_neg hcond] at stb ⊢
          refine ⟨hd.setPC PC_VM_FETCH, kd + nb, kd + nb, by omega, by omega, std.trans stb, ?_⟩
          exact {
            pcH := rfl, s0H := hd_s0, s1H := hd_s1, s2H := hd_s2, s4H := hd_s4
            uopsH := fun j hj => (hd_mem _).trans (hm.uopsH j hj)
            regsH := fun r => (hd_mem _).trans (hm.regsH r)
            memH := fun a ha => (hd_mem a).trans (hm.memH a ha) }
      | jal rd off =>
        simp only [uopMatchesMicro, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm_match
        obtain ⟨⟨⟨⟨⟨hb48, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
        simp only [Micro.exec, Option.some.injEq] at hm_exec; subst hm_exec
        obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                _, _, _, hd_t3, hd_t6, hd_mem⟩ :=
          step_fetch_disp (rs1 := .x0) (rs2 := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
        rw [hb48] at hd_pc
        have hd_pc' : hd.pc = PV 120 := hd_pc.trans (by decide)
        have stj := vmBlk b_h_jal (by decide) hd hd_pc' trivial
        set hj := b_h_jal.res.toState hd
        have hj_s2 : hj.getReg .x18 = g.pc + off := by
          change hd.getReg .x18 + hd.getReg .x31 = g.pc + off
          rw [hd_s2, hd_t6, ← himm]; bv_omega
        obtain ⟨hf', kw, hkw, stw, hmf⟩ :=
          step_vm_wb (h := hj) hm rfl hd_s0 hd_s1 hj_s2 hd_s4 hd_s2 hd_t3 hd_mem
        exact ⟨hf', kd + 2 + kw, kd + 2 + kw, by omega, by omega, (std.trans stj).trans stw, hmf⟩
      | jalr rd rs off =>
        simp only [uopMatchesMicro, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm_match
        obtain ⟨⟨⟨⟨⟨hb51, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
        simp only [Micro.exec, Option.some.injEq] at hm_exec; subst hm_exec
        obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                hd_t2, _, _, hd_t3, _, hd_mem⟩ :=
          step_fetch_disp (rs2 := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
        rw [hb51] at hd_pc
        have hd_pc' : hd.pc = PV 172 := hd_pc.trans (by decide)
        have stj := vmBlk b_h_jalr (by decide) hd hd_pc' trivial
        set hj := b_h_jalr.res.toState hd
        have hj_s2 : hj.getReg .x18 = (g.getReg rs + off) &&& ~~~1#64 := by
          change hd.getReg .x7 &&& 0xfffffffffffffffe#64 = _
          rw [hd_t2, himm]; rfl
        obtain ⟨hf', kw, hkw, stw, hmf⟩ :=
          step_vm_wb (h := hj) hm rfl hd_s0 hd_s1 hj_s2 hd_s4 hd_s2 hd_t3 hd_mem
        exact ⟨hf', kd + 3 + kw, kd + 3 + kw, by omega, by omega, (std.trans stj).trans stw, hmf⟩

/-- Reaching the host `ecall` instruction from `PC_VM_FETCH` when the cold guest is at `ECALL`. -/
theorem emu_ecall_pre {h g : MachineState}
    (hm : HostMatches kgUops64 h g)
    (hf : fetch keygenImage g = some (.base .ECALL)) :
    ∃ h' k, k ≤ 25 ∧ Steps emuKeygenImage h k k h' ∧
      fetch emuKeygenImage h' = some (.base .ECALL) ∧
      h'.pc = PV 179 ∧
      h'.getReg .x8  = 0xdfe000#64 ∧
      h'.getReg .x9  = VM_REGS ∧
      h'.getReg .x18 = g.pc + 4#64 ∧
      h'.getReg .x20 = PC_HANDLERS_BASE ∧
      h'.getReg .x5  = g.getReg .x5 ∧
      h'.getReg .x10 = g.getReg .x10 ∧
      h'.getReg .x11 = g.getReg .x11 ∧
      h'.getReg .x12 = g.getReg .x12 ∧
      (∀ a, h'.getMem a = h.getMem a) := by
  unfold fetch at hf
  by_cases hgpc : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0
  case neg => simp [hgpc] at hf
  simp only [hgpc, and_self, ↓reduceIte] at hf
  set idx := (g.pc.toNat - 0x1000) / 4
  cases hget : keygenImage.code[idx]? with
  | none => rw [hget] at hf; cases hf
  | some w =>
    rw [hget] at hf
    have hidx : idx < keygenCode.length := (List.getElem?_eq_some_iff.mp hget).1
    have hw_eq : keygenCode[idx]'hidx = w := (List.getElem?_eq_some_iff.mp hget).2
    have hok := kgUops_ok_get idx hidx
    rw [hw_eq] at hok
    set u := kgUops64[idx]'(by rw [kgUops_len]; exact hidx)
    have hu_at : u = kgUops64[idx]'(by rw [kgUops_len]; exact hidx) := rfl
    dsimp only at hf
    unfold uopOk at hok
    rw [hf] at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨hop, hrd⟩, hrs1⟩, hrs2⟩, _⟩ := hok
    have hbase : uopBase u = 220 := by unfold uopBase; rw [hop]
    obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
            _, _, _, _, _, hd_mem⟩ :=
      step_fetch_disp (rd := .x0) (rs1 := .x0) (rs2 := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
    rw [hbase] at hd_pc
    have hd_pc' : hd.pc = PV 175 := hd_pc.trans (by decide)
    have hobl : b_h_ecall_ld.res.obligs hd := by
      simp only [Result.obligs, b_h_ecall_ld.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hd_s1]
      exact ⟨reg_ptr_valid .x12, reg_ptr_valid .x11, reg_ptr_valid .x10, reg_ptr_valid .x5⟩
    have ste := vmBlk b_h_ecall_ld (by decide) hd hd_pc' hobl
    set he := b_h_ecall_ld.res.toState hd
    have hfe : fetch emuKeygenImage he = some (.base .ECALL) := by
      rw [vm_fetch_word 179 0x00000073#32 (by decide) he rfl]; rfl
    refine ⟨he, kd + 4, by omega, std.trans ste, hfe, rfl,
      hd_s0, hd_s1, hd_s2, hd_s4, ?_, ?_, ?_, ?_, hd_mem⟩
    · change hd.getMem (hd.getReg .x9 + 40#64) = _; rw [hd_s1, hd_mem]; exact hm.regsH .x5
    · change hd.getMem (hd.getReg .x9 + 80#64) = _; rw [hd_s1, hd_mem]; exact hm.regsH .x10
    · change hd.getMem (hd.getReg .x9 + 88#64) = _; rw [hd_s1, hd_mem]; exact hm.regsH .x11
    · change hd.getMem (hd.getReg .x9 + 96#64) = _; rw [hd_s1, hd_mem]; exact hm.regsH .x12

/-- Complete `HASH` ecall simulation across `writeHash` + `j vm_fetch`. -/
theorem emu_hash_post {h h0 g : MachineState} (ans : BitVec 256)
    (hm : HostMatches kgUops64 h0 g)
    (hpc : h.pc = PV 179)
    (hs0 : h.getReg .x8  = 0xdfe000#64)
    (hs1 : h.getReg .x9  = VM_REGS)
    (hs2 : h.getReg .x18 = g.pc + 4#64)
    (hs4 : h.getReg .x20 = PC_HANDLERS_BASE)
    (h12 : h.getReg .x12 = g.getReg .x12)
    (hmem : ∀ a, h.getMem a = h0.getMem a)
    (hv : hashArgumentsValid g = true)
    (hsafe : SafeHash g) :
    ∃ h', Steps emuKeygenImage (writeHash h ans) 1 1 h' ∧
      HostMatches kgUops64 h' (writeHash g ans) := by
  have hpc' : (writeHash h ans).pc = PV 180 := by
    change h.pc + 4#64 = PV 180; rw [hpc]; decide
  have stj := vmBlk b_h_ecall_j (by decide) (writeHash h ans) hpc' trivial
  set h' := b_h_ecall_j.res.toState (writeHash h ans)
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
    pcH := rfl, s0H := hs0, s1H := hs1, s2H := hs2, s4H := hs4
    uopsH := fun idx hi => by
      have hi942 : idx < 942 := by have hlen : kgUops64.length = 942 := (by decide +kernel); omega
      rw [h'_mem, hwrite_ne _ (fun j hj heq =>
        safe_align_ne_uop _ (hdst_safe j hj) idx hi942 (by rw [← uop_ptr_align idx hi942]; exact congrArg alignToDword heq))]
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

end ShrincsGolfCandidate.S2769.Machine.Vm
