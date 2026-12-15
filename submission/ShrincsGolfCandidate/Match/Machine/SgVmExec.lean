import ShrincsGolfCandidate.Match.Machine.SgVmSpec
import ShrincsGolfCandidate.Match.Machine.VmSafe

/-!
# Hybrid Bytecode VM v2.2 Execution & Native-Bridge Verification (`SgVmExec.lean`)

Verifies `emuSignImage`'s VM v2.2 interpreter loop (`SG_PV 112 .. SG_PV 216`), proving:
- `emu_sg_ordinary_step`: any cold guest instruction in `signImage` (at an unpacked non-`NAT` slot)
  is simulated in `≤ 29` host steps and `≤ 29` host cycles;
- `emu_sg_ecall_pre`, `emu_sg_hash_post`, `emu_sg_hash_input_eq`: cold guest `ECALL` (`HASH`/`HALT`);
- `emu_sg_nat_enter` + `emu_sg_nat_exit`: 1-way `NATIVE_CALL` bridge (`40 + 18 = 58` cycles total)
  entering any hot native routine at `1×` RV64IM speed and returning to `SG_PC_VM_FETCH`!
-/

namespace ShrincsGolfCandidate.S2769.Machine.SgVm

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false


theorem sg_Steps_of_lbu {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LBU rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LBU rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .bu rd rs1 (signExtend12 off)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  exact Steps.step hf hs (Steps.refl _)

/-! ### VM memory layout & `SgHostMatches` invariant -/

abbrev SG_PC_VM_BR_TAKEN : Word := SG_PV 108
abbrev SG_PC_VM_WB : Word := SG_PV 109
abbrev SG_PC_VM_DISP : Word := SG_PV 123
abbrev SG_PC_H_JALR : Word := SG_PV 164
abbrev SG_PC_H_ECALL_NAT : Word := SG_PV 168
abbrev SG_PC_H_NATIVE : Word := SG_PV 176
abbrev SG_PC_NAT_RET : Word := SG_PV 183

def sgGuestImage : Image := ⟨sgGuestCode, signImage.data⟩

theorem sgGuestCode_len : sgGuestCode.length = 4341 := by
  simp only [sgGuestCode, List.length_append, signCode_len, sgBootCode]; decide

theorem fetch_sgGuestImage_of_signImage {s : MachineState} {i : Instruction}
    (hf : fetch signImage s = some i) : fetch sgGuestImage s = some i := by
  unfold fetch at hf ⊢
  split at hf
  · rename_i hpc
    rw [if_pos hpc]
    cases hget : signImage.code[(s.pc.toNat - 0x1000) / 4]? with
    | none => rw [hget] at hf; cases hf
    | some w =>
      rw [hget] at hf
      have hlt : (s.pc.toNat - 0x1000) / 4 < signCode.length := (List.getElem?_eq_some_iff.mp hget).1
      have hget' : sgGuestImage.code[(s.pc.toNat - 0x1000) / 4]? = some w := by
        change (signCode ++ sgBootCode)[(s.pc.toNat - 0x1000) / 4]? = some w
        rw [List.getElem?_append_left hlt]; exact hget
      rw [hget']; exact hf
  · cases hf

def sgNotStub (idx : Nat) : Prop :=
  idx ≠ 0 ∧ idx ≠ 93 ∧ idx ≠ 94 ∧ idx ≠ 95 ∧ idx ≠ 3568

def validRegBase (rb : Word) : Prop := rb = SG_VM_REGS ∨ rb = SG_CB_REGS

/-- Host registers never touched by the VM interpreter loop or `NATIVE_CALL` entry. -/
def cbHostKeep : List Reg := [.x19, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

/-- Cold-guest / VM-host correspondence invariant at `SG_PC_VM_FETCH` for register bank `rb`. -/
structure SgHostMatchesAt (rb : Word) (h g : MachineState) : Prop where
  pcH     : h.pc = SG_PC_VM_FETCH
  s0H     : h.getReg .x8 = 0xfce000#64
  s1H     : h.getReg .x9 = rb
  s2H     : h.getReg .x18 = 0xfce000#64 + (g.pc <<< 1)
  s4H     : h.getReg .x20 = SG_PC_S4_BASE
  uopsH   : ∀ (idx : Nat) (u : Word), idx < 4341 →
    sgUopsOpt[idx]? = some (some u) →
    h.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)) = u
  regsH   : ∀ r : Reg, h.getMem (rb + BitVec.ofNat 64 (8 * sgSlot r)) = g.getReg r
  memH    : ∀ a : Word, SafeWord a → h.getMem a = g.getMem a
  cbZeroH : h.getMem SG_CB_REGS = 0#64

abbrev SgHostMatches (h g : MachineState) : Prop := SgHostMatchesAt SG_VM_REGS h g

private theorem safeWord_alignToDword {a : Word} (h : SafeWord a) : SafeWord (alignToDword a) := by
  have hal := alignToDword_toNat a
  rcases h with hlt | hge
  · left; omega
  · right; unfold VM_HI at *; omega

private theorem safeWord_of_alignToDword {a : Word} (h : SafeWord (alignToDword a)) : SafeWord a := by
  have hal := alignToDword_toNat a
  rcases h with hlt | hge
  · left; unfold VM_LO at *; omega
  · right; unfold VM_HI at *; omega

private theorem alignToDword_idemp (a : Word) : alignToDword (alignToDword a) = alignToDword a := by
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat, alignToDword_toNat]; omega

private theorem setMem_getMem_ne (s : MachineState) {a b : Word} (v : Word) (hne : b ≠ a) :
    (s.setMem a v).getMem b = s.getMem b := by
  simp [MachineState.setMem, MachineState.getMem, hne]

private theorem setMem_getMem_self (s : MachineState) (a v : Word) : (s.setMem a v).getMem a = v := by
  simp [MachineState.setMem, MachineState.getMem]

private theorem sgCommutative_comm {op : BinOp} (h : sgCommutative op = true) (a b : Word) :
    op.eval b a = op.eval a b := by
  cases op <;> simp [sgCommutative] at h
  · exact BitVec.add_comm b a
  · exact BitVec.and_comm b a
  · exact BitVec.or_comm b a
  · exact BitVec.xor_comm b a
  · exact BitVec.mul_comm b a
  · simp only [BinOp.eval, rv64_mulhu]; rw [BitVec.mul_comm]

private theorem getReg_x0_eq_zero (s : MachineState) : s.getReg .x0 = 0#64 := rfl

theorem SgHostMatchesAt.getByte_eq {rb h g} (hm : SgHostMatchesAt rb h g)
    {a : Word} (ha : SafeWord a) : h.getByte a = g.getByte a := by
  unfold MachineState.getByte
  rw [hm.memH (alignToDword a) (safeWord_alignToDword ha)]

theorem SgHostMatchesAt.read_eq {rb h g} (hm : SgHostMatchesAt rb h g)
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

theorem SgHostMatchesAt.readBuffer_eq {rb h g} (hm : SgHostMatchesAt rb h g)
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

/-! ### Extraction lemma for `sgUops_ok` -/

theorem sgCheckAll_get :
    ∀ (base : Nat) (ous : List (Option (BitVec 64))) (ws : List (BitVec 32)),
      sgCheckAll base ous ws = true →
      ∀ (i : Nat) (h1 : i < ous.length) (h2 : i < ws.length),
        sgSlotOk (base + i) (ous[i]'h1) (ws[i]'h2) = true
  | _, [], [], _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _, [], _ :: _, h, _, _, _ => by cases h
  | _, _ :: _, [], h, _, _, _ => by cases h
  | base, ou :: ous, w :: ws, h, 0, _, _ => by
    simp only [sgCheckAll, Bool.and_eq_true] at h; simpa using h.1
  | base, ou :: ous, w :: ws, h, i + 1, h1, h2 => by
    simp only [sgCheckAll, Bool.and_eq_true] at h
    have ih := sgCheckAll_get (base + 1) ous ws h.2 i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using ih

theorem sgSlotOk_at (idx : Nat) (h : idx < 4341) :
    sgSlotOk idx (sgUopsOpt[idx]'(by rw [sgUopsOpt_len]; exact h)) (sgGuestCode[idx]'(by rw [sgGuestCode_len]; exact h)) = true := by
  simpa using sgCheckAll_get 0 sgUopsOpt sgGuestCode sgUops_ok idx (by rw [sgUopsOpt_len]; exact h) (by rw [sgGuestCode_len]; exact h)

/-! ### Code slice & `shrincs_block` witnesses for `vmSgCode` -/

theorem sgVmBlk {cfg : Config} {k len fuel : Nat} {r : Result}
    (hrun : symRun cfg ((vmSgCode.drop k).take len) (SG_PV k) fuel = some r)
    (h : k + len ≤ 192)
    (s : MachineState) (hpc : s.pc = SG_PV k) (ho : r.obligs s) :
    Steps emuSignImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hrun (CodeAt.sub codeAt_vmSg k len h) s hpc ho

theorem sgVm_fetch_word (k : Nat) (w : BitVec 32) (hw : vmSgCode[k]? = some w)
    (s : MachineState) (hpc : s.pc = SG_PV k) :
    fetch emuSignImage s = decodeInstruction w :=
  CodeAt.fetch_at codeAt_vmSg k w hw s hpc

private theorem Steps.of_micro {image : Image} {s t : MachineState} {i : Instruction} {m : Micro}
    (hf : fetch image s = some i) (hc : classify i = some m) (he : m.exec s = some t) :
    Steps image s 1 (instructionCycles i) t :=
  Steps.step hf ((classify_sound hc s).trans he) (Steps.refl t)

shrincs_block b_sg_br_add         := symRun {} ((vmSgCode.drop 108).take 1)  (SG_PV 108) 5
shrincs_block b_sg_wb_chk         := symRun {} ((vmSgCode.drop 109).take 1)  (SG_PV 109) 5
shrincs_block b_sg_wb_st          := symRun {} ((vmSgCode.drop 110).take 2)  (SG_PV 110) 5
shrincs_block b_sg_fetch_head     := symRun {} ((vmSgCode.drop 112).take 8)  (SG_PV 112) 20
shrincs_block b_sg_fetch_rs2      := symRun {} ((vmSgCode.drop 120).take 3)  (SG_PV 120) 10
shrincs_block b_sg_fetch_imm      := symRun {} ((vmSgCode.drop 190).take 2)  (SG_PV 190) 10
shrincs_block b_sg_vm_disp        := symRun {} ((vmSgCode.drop 123).take 4)  (SG_PV 123) 10
shrincs_block b_sg_h_jal          := symRun {} ((vmSgCode.drop 105).take 3)  (SG_PV 105) 10
shrincs_block b_sg_h_jalr         := symRun {} ((vmSgCode.drop 164).take 4)  (SG_PV 164) 10
shrincs_block b_sg_h_ecall_head   := symRun {} ((vmSgCode.drop 168).take 5)  (SG_PV 168) 10
shrincs_block b_sg_h_ecall_t0     := symRun {} ((vmSgCode.drop 173).take 1)  (SG_PV 173) 10
shrincs_block b_sg_h_ecall_j      := symRun {} ((vmSgCode.drop 175).take 1)  (SG_PV 175) 10
shrincs_block b_sg_h_nat_ent      := symRun {} ((vmSgCode.drop 176).take 7)  (SG_PV 176) 20
shrincs_block b_sg_h_nat_ext      := symRun {} ((vmSgCode.drop 183).take 7)  (SG_PV 183) 15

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
    (hlt : (gpc.toNat - 0x1000) / 4 < 4341) :
    0xfce000#64 + (gpc <<< 1) =
      SG_VM_UOPS + BitVec.ofNat 64 (8 * ((gpc.toNat - 0x1000) / 4)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  omega

private theorem word_shl1 (x : Word) : x <<< 1 = x + x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq, Nat.pow_one]
  omega

private theorem uop_ptr_add4 (p : Word) :
    (0xfce000#64 + (p <<< 1)) + 8#64 = 0xfce000#64 + ((p + 4#64) <<< 1) := by
  rw [word_shl1, word_shl1, show (8#64 : Word) = 4#64 + 4#64 from rfl]
  ac_rfl

private theorem uop_ptr_add_off (p off : Word) :
    (0xfce000#64 + ((p + 4#64) <<< 1)) + ((off - 4#64) <<< 1) = 0xfce000#64 + ((p + off) <<< 1) := by
  rw [word_shl1, word_shl1, word_shl1]
  have h : (p + 4#64) + (off - 4#64) = p + off := by
    rw [BitVec.sub_eq_add_neg]
    calc (p + 4#64) + (off + -4#64) = (p + off) + (4#64 + -4#64) := by ac_rfl
      _ = p + off := by simp
  calc
    (0xfce000#64 + (p + 4#64 + (p + 4#64))) + (off - 4#64 + (off - 4#64))
        = 0xfce000#64 + (((p + 4#64) + (off - 4#64)) + ((p + 4#64) + (off - 4#64))) := by ac_rfl
    _ = 0xfce000#64 + ((p + off) + (p + off)) := by rw [h]

private theorem uop_ptr_sub_shr1 (p : Word) (hlt : p.toNat < 2 ^ 63) :
    ((0xfce000#64 + (p <<< 1)) - 0xfce000#64) >>> 1 = p := by
  have hsub : (0xfce000#64 + (p <<< 1)) - 0xfce000#64 = p <<< 1 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [hsub]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one,
      Nat.mod_eq_of_lt (by omega : p.toNat * 2 < 2 ^ 64)]
  omega

theorem sg_uop_ptr_valid (idx : Nat) (hi : idx < 4341) :
    accessValid (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)) 1 = true ∧
    accessValid (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) + 1#64) 1 = true ∧
    accessValid (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) + 2#64) 1 = true ∧
    accessValid (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) + 3#64) 1 = true ∧
    accessValid (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) + 4#64) 4 = true ∧
    (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat % 8 = 0 := by
  have hto : (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat = 0xfd0000 + 8 * idx := by
    simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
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

theorem sg_reg_ptr_valid_at {rb : Word} (hrb : validRegBase rb) (r : Reg) :
    accessValid (rb + BitVec.ofNat 64 (8 * sgSlot r)) 8 = true := by
  have hr : sgSlot r < 32 := sgSlot_lt r
  rcases hrb with rfl | rfl <;>
    apply accessValid_of_nat _ 8
      (by simp only [SG_VM_REGS, SG_CB_REGS, BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES]; omega)
      (by simp only [SG_VM_REGS, SG_CB_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

theorem sg_reg_ptr_valid (r : Reg) :
    accessValid (SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r)) 8 = true :=
  sg_reg_ptr_valid_at (Or.inl rfl) r

theorem sg_reg_ptr_align_at {rb : Word} (hrb : validRegBase rb) (r : Reg) :
    alignToDword (rb + BitVec.ofNat 64 (8 * sgSlot r)) =
      rb + BitVec.ofNat 64 (8 * sgSlot r) := by
  have hr : sgSlot r < 32 := sgSlot_lt r
  rcases hrb with rfl | rfl <;> (
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat]
    simp only [SG_VM_REGS, SG_CB_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)

theorem sg_reg_ptr_align (r : Reg) :
    alignToDword (SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r)) =
      SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r) :=
  sg_reg_ptr_align_at (Or.inl rfl) r

theorem sg_uop_ptr_align (idx : Nat) (hi : idx < 4341) :
    alignToDword (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)) =
      SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat]
  simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem sg_uop_align_ne_reg_at {rb : Word} (hrb : validRegBase rb) (idx : Nat) (hi : idx < 4341) (r : Reg) :
    SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) ≠ rb + BitVec.ofNat 64 (8 * sgSlot r) := by
  have hr : sgSlot r < 32 := sgSlot_lt r
  rcases hrb with rfl | rfl <;> (
    intro h
    have ht := congrArg BitVec.toNat h
    simp only [SG_VM_UOPS, SG_VM_REGS, SG_CB_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at ht
    omega)

theorem sg_uop_align_ne_reg (idx : Nat) (hi : idx < 4341) (r : Reg) :
    SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) ≠ SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r) :=
  sg_uop_align_ne_reg_at (Or.inl rfl) idx hi r

theorem sg_reg_align_ne_safe_at {rb : Word} (hrb : validRegBase rb) (a : Word) (ha : SafeWord a) (r : Reg) :
    a ≠ rb + BitVec.ofNat 64 (8 * sgSlot r) := by
  have hr : sgSlot r < 32 := sgSlot_lt r
  rcases hrb with rfl | rfl <;> (
    intro h; rw [h] at ha
    rcases ha with hlo | hhi
    · simp only [SG_VM_REGS, SG_CB_REGS, VM_LO, BitVec.toNat_add, BitVec.toNat_ofNat] at hlo; omega
    · simp only [SG_VM_REGS, SG_CB_REGS, VM_HI, BitVec.toNat_add, BitVec.toNat_ofNat] at hhi; omega)

theorem sg_reg_align_ne_safe (a : Word) (ha : SafeWord a) (r : Reg) :
    a ≠ SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r) :=
  sg_reg_align_ne_safe_at (Or.inl rfl) a ha r

theorem sg_safe_align_ne_uop (a : Word) (ha : SafeWord a) (idx : Nat) (hi : idx < 4341) :
    SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) ≠ alignToDword a := by
  intro h
  have hs := safeWord_alignToDword ha; rw [← h] at hs
  rcases hs with h1 | h1
  · simp only [SG_VM_UOPS, VM_LO, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
  · simp only [SG_VM_UOPS, VM_HI, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega

theorem sg_reg_align_ne_reg_at {rb : Word} (hrb : validRegBase rb) {r r' : Reg} (hne : r' ≠ r) :
    rb + BitVec.ofNat 64 (8 * sgSlot r') ≠ rb + BitVec.ofNat 64 (8 * sgSlot r) := by
  have hr1 : sgSlot r' < 32 := sgSlot_lt r'
  have hr2 : sgSlot r < 32 := sgSlot_lt r
  intro h
  have h1 : BitVec.ofNat 64 (8 * sgSlot r') = BitVec.ofNat 64 (8 * sgSlot r) := add_left_cancel h
  have h2 := congrArg BitVec.toNat h1
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  exact hne (sgSlot_inj (by omega))

theorem sg_reg_align_ne_reg {r r' : Reg} (hne : r' ≠ r) :
    SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r') ≠ SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r) :=
  sg_reg_align_ne_reg_at (Or.inl rfl) hne

theorem sg_reg_ne_cbZero_at {rb : Word} (hrb : validRegBase rb) {r : Reg} (hr : r ≠ .x0) :
    SG_CB_REGS ≠ rb + BitVec.ofNat 64 (8 * sgSlot r) := by
  have hrlt : sgSlot r < 32 := sgSlot_lt r
  have hrpos : 1 ≤ sgSlot r := by cases r <;> first | exact absurd rfl hr | decide
  rcases hrb with rfl | rfl <;> (
    intro h
    have ht := congrArg BitVec.toNat h
    simp only [SG_VM_REGS, SG_CB_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at ht
    omega)

theorem sg_safe_align_ne_cbZero (a : Word) (ha : SafeWord a) :
    SG_CB_REGS ≠ alignToDword a := by
  intro h
  have hs := safeWord_alignToDword ha; rw [← h] at hs
  rcases hs with h1 | h1
  · simp only [SG_CB_REGS, VM_LO, BitVec.toNat_ofNat] at h1; omega
  · simp only [SG_CB_REGS, VM_HI, BitVec.toNat_ofNat] at h1; omega

private theorem sg_byte_and_1_ne_zero (n : Nat) (hn : n < 256) :
    ((BitVec.ofNat 64 n &&& 1#64) != 0#64) = decide (n % 2 = 1) := by
  have : n < 256 := hn
  interval_cases n <;> decide

private theorem sg_pc_add_op_and_not1 (n : Nat) (hn : n < 256) :
    ((SG_PC_HANDLERS_BASE + BitVec.ofNat 64 n) &&& 0xfffffffffffffffe#64) =
      ((SG_PC_HANDLERS_BASE + BitVec.ofNat 64 (n &&& 254)) &&& ~~~1#64) := by
  have : n < 256 := hn
  interval_cases n <;> decide

private theorem zext_extractByte_eq (u : BitVec 64) (bo : Nat) :
    (extractByte u bo).zeroExtend 64 = BitVec.ofNat 64 (u.extractLsb' (8 * bo) 8).toNat := by
  rw [extractByte_eq_extractLsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]

/-! ### Fetch-Decode-Dispatch (`SG_PV 113 .. SG_PV 128` -> handler) -/

theorem sg_step_fetch_disp {rb : Word} {h g : MachineState} {idx : Nat} {u : Word} {rd rs1 rs2 : Reg}
    (hrb : validRegBase rb)
    (hm : SgHostMatchesAt rb h g)
    (hpc_idx : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0 ∧ (g.pc.toNat - 0x1000) / 4 = idx)
    (hidx : idx < 4341)
    (hu : sgUopsOpt[idx]? = some (some u))
    (hrd : sgUopRd8 u = 8 * sgSlot rd)
    (hrs1 : sgUopRs1_8 u = 8 * sgSlot rs1)
    (hrs2 : sgUopRs2_8 u = 8 * sgSlot rs2) :
    ∃ h' k, k ≤ 15 ∧ (sgUopUseImm u = true → k ≤ 14) ∧ Steps emuSignImage h k k h' ∧
      h'.pc = ((SG_PC_HANDLERS_BASE + BitVec.ofNat 64 (sgUopBase u)) &&& ~~~1#64) ∧
      h'.getReg .x8  = 0xfce000#64 ∧
      h'.getReg .x9  = rb ∧
      h'.getReg .x18 = 0xfce000#64 + ((g.pc + 4#64) <<< 1) ∧
      h'.getReg .x20 = SG_PC_S4_BASE ∧
      h'.getReg .x7  = g.getReg rs1 + sgUopImm u ∧
      h'.getReg .x10 = g.getReg rs1 ∧
      h'.getReg .x11 = (if sgUopUseImm u then sgUopImm u else g.getReg rs2) ∧
      h'.getReg .x28 = BitVec.ofNat 64 (8 * sgSlot rd) ∧
      h'.getReg .x31 = sgUopImm u ∧
      (∀ r ∈ cbHostKeep, h'.getReg r = h.getReg r) ∧
      (∀ a, h'.getMem a = h.getMem a) := by
  have hptr : 0xfce000#64 + (g.pc <<< 1) = SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
    have h1 := uop_ptr_eq g.pc hpc_idx.1 hpc_idx.2.1 (by omega)
    rw [hpc_idx.2.2] at h1; exact h1
  have huop_mem : h.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)) = u := hm.uopsH idx u hidx hu
  have hv_uop := sg_uop_ptr_valid idx hidx
  have hv_rs1 := sg_reg_ptr_valid_at hrb rs1
  have hv_rs2 := sg_reg_ptr_valid_at hrb rs2
  have h_b0 : (extractByte u 0).zeroExtend 64 = BitVec.ofNat 64 (sgUopOp u) :=
    zext_extractByte_eq u 0
  have h_b1 : (extractByte u 1).zeroExtend 64 = BitVec.ofNat 64 (8 * sgSlot rd) := by
    rw [zext_extractByte_eq u 1]; exact congrArg (BitVec.ofNat 64) hrd
  have h_b2 : (extractByte u 2).zeroExtend 64 = BitVec.ofNat 64 (8 * sgSlot rs1) := by
    rw [zext_extractByte_eq u 2]; exact congrArg (BitVec.ofNat 64) hrs1
  have h_b3 : (extractByte u 3).zeroExtend 64 = BitVec.ofNat 64 (8 * sgSlot rs2) := by
    rw [zext_extractByte_eq u 3]; exact congrArg (BitVec.ofNat 64) hrs2
  have h_w1 : (extractWord32 u 1).signExtend 64 = sgUopImm u := by
    rw [extractWord32_eq_extractLsb u 1]; rfl
  have hobl1 : b_sg_fetch_head.res.obligs h := by
    simp only [Result.obligs, b_sg_fetch_head.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BinOp.eval, UnOp.eval, LoadKind.fromWord, hm.s1H, hm.s2H, hptr, huop_mem,
      h_b2, BitVec.add_zero]
    exact ⟨hv_rs1, hv_uop.2.2.2.2.1, hv_uop.2.2.1, hv_uop.2.1, hv_uop.2.2.2.2.2, hv_uop.1⟩
  have st1 := sgVmBlk b_sg_fetch_head (by decide) h hm.pcH hobl1
  set h1 := b_sg_fetch_head.res.toState h
  have h1_s0 : h1.getReg .x8  = 0xfce000#64 := hm.s0H
  have h1_s1 : h1.getReg .x9  = rb := hm.s1H
  have h1_keep : ∀ r ∈ cbHostKeep, h1.getReg r = h.getReg r := fun r hr => by
    cases r <;> first | rfl | (simp [cbHostKeep] at hr)
  have h1_s2 : h1.getReg .x18 = 0xfce000#64 + (g.pc <<< 1) := hm.s2H
  have h1_s4 : h1.getReg .x20 = SG_PC_S4_BASE := hm.s4H
  have h1_mem : ∀ a, h1.getMem a = h.getMem a := fun _ => rfl
  have h1_t1 : h1.getReg .x6 = BitVec.ofNat 64 (sgUopOp u) := by
    change (extractByte (h.getMem (h.getReg .x18)) 0).zeroExtend 64 = _
    rw [hm.s2H, hptr, huop_mem, h_b0]
  have h1_t3 : h1.getReg .x28 = BitVec.ofNat 64 (8 * sgSlot rd) := by
    change (extractByte (h.getMem (h.getReg .x18)) 1).zeroExtend 64 = _
    rw [hm.s2H, hptr, huop_mem, h_b1]
  have h1_t6 : h1.getReg .x31 = sgUopImm u := by
    change (extractWord32 (h.getMem (h.getReg .x18)) 1).signExtend 64 = _
    rw [hm.s2H, hptr, huop_mem, h_w1]
  have h1_a0 : h1.getReg .x10 = g.getReg rs1 := by
    change h.getMem (h.getReg .x9 + (extractByte (h.getMem (h.getReg .x18)) 2).zeroExtend 64) = _
    rw [hm.s1H, hm.s2H, hptr, huop_mem, h_b2, hm.regsH rs1]
  have h1_pc_eq : h1.pc = if sgUopUseImm u then SG_PV 190 else SG_PV 120 := by
    simp only [h1, Result.toState_pc, b_sg_fetch_head.res, E.eval, BinOp.eval, CmpOp.eval,
      UnOp.eval, LoadKind.fromWord, Addr.eval, hm.s2H, hptr, huop_mem, h_b0, BitVec.add_zero]
    rw [sg_byte_and_1_ne_zero (sgUopOp u) (u.extractLsb' 0 8).isLt]
    unfold sgUopUseImm; split <;> decide
  have hreach_disp :
      ∃ h2 k2, k2 ≤ 11 ∧ (sgUopUseImm u = true → k2 ≤ 10) ∧ Steps emuSignImage h k2 k2 h2 ∧
      h2.pc = SG_PV 123 ∧
      h2.getReg .x8  = 0xfce000#64 ∧
      h2.getReg .x9  = rb ∧
      h2.getReg .x18 = 0xfce000#64 + (g.pc <<< 1) ∧
      h2.getReg .x20 = SG_PC_S4_BASE ∧
      h2.getReg .x6  = BitVec.ofNat 64 (sgUopOp u) ∧
      h2.getReg .x10 = g.getReg rs1 ∧
      h2.getReg .x11 = (if sgUopUseImm u then sgUopImm u else g.getReg rs2) ∧
      h2.getReg .x28 = BitVec.ofNat 64 (8 * sgSlot rd) ∧
      h2.getReg .x31 = sgUopImm u ∧
      (∀ r ∈ cbHostKeep, h2.getReg r = h.getReg r) ∧
      (∀ a, h2.getMem a = h.getMem a) := by
    cases himm : sgUopUseImm u
    · rw [himm] at h1_pc_eq
      have hobl2 : b_sg_fetch_rs2.res.obligs h1 := by
        simp only [Result.obligs, b_sg_fetch_rs2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          BinOp.eval, UnOp.eval, LoadKind.fromWord, h1_s1, h1_s2, h1_mem, hptr, huop_mem, h_b3, BitVec.add_zero]
        exact ⟨hv_rs2, hv_uop.2.2.2.2.2, hv_uop.2.2.2.1⟩
      have st2 := sgVmBlk b_sg_fetch_rs2 (by decide) h1 h1_pc_eq hobl2
      refine ⟨b_sg_fetch_rs2.res.toState h1, 11, le_rfl, (fun hc => by cases hc), st1.trans st2, rfl,
        h1_s0, h1_s1, h1_s2, h1_s4, h1_t1, h1_a0, ?_, h1_t3, h1_t6,
        fun r hr => (by cases r <;> first | rfl | (simp [cbHostKeep] at hr) : (b_sg_fetch_rs2.res.toState h1).getReg r = h1.getReg r).trans (h1_keep r hr),
        fun _ => rfl⟩
      change h1.getMem (h1.getReg .x9 + (extractByte (h1.getMem (h1.getReg .x18)) 3).zeroExtend 64) = g.getReg rs2
      rw [h1_s1, h1_s2, h1_mem, hptr, h1_mem, huop_mem, h_b3, hm.regsH rs2]
    · rw [himm] at h1_pc_eq
      have st2 := sgVmBlk b_sg_fetch_imm (by decide) h1 h1_pc_eq trivial
      refine ⟨b_sg_fetch_imm.res.toState h1, 10, by decide, fun _ => le_rfl, st1.trans st2, rfl,
        h1_s0, h1_s1, h1_s2, h1_s4, h1_t1, h1_a0, ?_, h1_t3, h1_t6,
        fun r hr => (by cases r <;> first | rfl | (simp [cbHostKeep] at hr) : (b_sg_fetch_imm.res.toState h1).getReg r = h1.getReg r).trans (h1_keep r hr),
        fun _ => rfl⟩
      change h1.getReg .x31 = sgUopImm u
      exact h1_t6
  obtain ⟨h2, k2, hk2, hk2i, st12, h2_pc, h2_s0, h2_s1, h2_s2, h2_s4,
          h2_t1, h2_a0, h2_a1, h2_t3, h2_t6, h2_keep, h2_mem⟩ := hreach_disp
  have st3 := sgVmBlk b_sg_vm_disp (by decide) h2 h2_pc trivial
  set h3 := b_sg_vm_disp.res.toState h2
  have h3_pc : h3.pc = ((SG_PC_HANDLERS_BASE + BitVec.ofNat 64 (sgUopBase u)) &&& ~~~1#64) := by
    change (h2.getReg .x20 + h2.getReg .x6) &&& 0xfffffffffffffffe#64 = _
    rw [h2_s4, h2_t1]
    exact sg_pc_add_op_and_not1 (sgUopOp u) (u.extractLsb' 0 8).isLt
  have h3_t2 : h3.getReg .x7 = g.getReg rs1 + sgUopImm u := by
    change h2.getReg .x10 + h2.getReg .x31 = _
    exact congrArg₂ (· + ·) h2_a0 h2_t6
  refine ⟨h3, k2 + 4, by omega, fun hi => by have := hk2i hi; omega,
    Steps.of_eq (st12.trans st3)
      (by dsimp only [b_sg_vm_disp.res])
      (by dsimp only [b_sg_vm_disp.res]),
    h3_pc, h2_s0, h2_s1, ?_, h2_s4, h3_t2, h2_a0, h2_a1, h2_t3, h2_t6,
    fun r hr => (by cases r <;> first | rfl | (simp [cbHostKeep] at hr) : h3.getReg r = h2.getReg r).trans (h2_keep r hr),
    fun a => h2_mem a⟩
  change h2.getReg .x18 + 8#64 = _; rw [h2_s2, uop_ptr_add4]

/-! ### Writeback (`SG_PC_VM_WB`) & Branch-Taken (`SG_PC_VM_BR_TAKEN`) -/

private theorem add_reg_x0 (rb : Word) : rb + BitVec.ofNat 64 (8 * sgSlot .x0) = rb := by
  simp [sgSlot]

theorem sg_step_vm_wb {rb : Word} {h h0 g : MachineState} {rd : Reg} {val newpc : Word}
    (hrb : validRegBase rb)
    (hm0 : SgHostMatchesAt rb h0 g)
    (hpc : h.pc = SG_PC_VM_WB)
    (hs0 : h.getReg .x8 = 0xfce000#64)
    (hs1 : h.getReg .x9 = rb)
    (hs2 : h.getReg .x18 = 0xfce000#64 + (newpc <<< 1))
    (hs4 : h.getReg .x20 = SG_PC_S4_BASE)
    (ha0 : h.getReg .x10 = val)
    (ht3 : h.getReg .x28 = BitVec.ofNat 64 (8 * sgSlot rd))
    (hmem : ∀ a, h.getMem a = h0.getMem a) :
    ∃ h' kw, kw ≤ 3 ∧ (rd = .x0 → kw = 1) ∧ Steps emuSignImage h kw kw h' ∧
      SgHostMatchesAt rb h' ((g.setReg rd val).setPC newpc) ∧
      (∀ r ∈ cbHostKeep, h'.getReg r = h.getReg r) ∧
      (∀ a : Word, (∀ r : Reg, a ≠ rb + BitVec.ofNat 64 (8 * sgSlot r)) → h'.getMem a = h0.getMem a) := by
  have st1 := sgVmBlk b_sg_wb_chk (by decide) h hpc trivial
  set h1 := b_sg_wb_chk.res.toState h
  by_cases hrd0 : rd = .x0
  · subst hrd0
    have h1_pc : h1.pc = SG_PC_VM_FETCH := by
      simp only [h1, Result.toState_pc, b_sg_wb_chk.res, E.eval, CmpOp.eval, ht3, sgSlot]; decide
    refine ⟨h1, 1, by decide, fun _ => rfl, st1, ?_,
      fun r hr => by cases r <;> first | rfl | (simp [cbHostKeep] at hr),
      fun a _ => hmem a⟩
    exact {
      pcH := h1_pc, s0H := hs0, s1H := hs1, s2H := hs2, s4H := hs4
      uopsH := fun idx u hi hu => (hmem _).trans (hm0.uopsH idx u hi hu)
      regsH := fun r => by
        change h.getMem (rb + BitVec.ofNat 64 (8 * sgSlot r)) = _
        simp [MachineState.setReg, MachineState.getReg_setPC, hmem]; exact hm0.regsH r
      memH := fun a ha => by
        change h.getMem a = _
        simp [MachineState.setReg, MachineState.getMem_setPC, hmem]; exact hm0.memH a ha
      cbZeroH := (hmem _).trans hm0.cbZeroH }
  · have ht3_ne : BitVec.ofNat 64 (8 * sgSlot rd) ≠ 0#64 := by
      intro heq
      have hlt := sgSlot_lt rd
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at ht
      have hs0' : sgSlot rd = sgSlot .x0 := by rw [sgSlot_x0]; omega
      exact hrd0 (sgSlot_inj hs0')
    have h1_pc : h1.pc = SG_PV 110 := by
      simp only [h1, Result.toState_pc, b_sg_wb_chk.res, E.eval, CmpOp.eval, ht3, beq_iff_eq]
      rw [if_neg ht3_ne]; decide
    have hobl2 : b_sg_wb_st.res.obligs h1 := by
      simp only [Result.obligs, b_sg_wb_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        BinOp.eval, h1, Result.toState_getReg, b_sg_wb_chk.res, RegFile.get, hs1, ht3, BitVec.add_zero]
      exact sg_reg_ptr_valid_at hrb rd
    have st2 := sgVmBlk b_sg_wb_st (by decide) h1 h1_pc hobl2
    set h2 := b_sg_wb_st.res.toState h1
    have h2_mem : ∀ a, h2.getMem a = if a = rb + BitVec.ofNat 64 (8 * sgSlot rd) then val else h0.getMem a := by
      intro a
      simp only [h2, h1, Result.toState_getMem, Result.toState_getReg, b_sg_wb_st.res, b_sg_wb_chk.res,
        memEval, Addr.eval, E.eval, BinOp.eval, RegFile.get, hs1, ht3, ha0, BitVec.add_zero, hmem]
    refine ⟨h2, 3, le_rfl, fun h => absurd h hrd0, st1.trans st2, ?_,
      fun r hr => by cases r <;> first | rfl | (simp [cbHostKeep] at hr),
      fun a ha => by rw [h2_mem, if_neg (ha rd)]⟩
    exact {
      pcH := rfl, s0H := hs0, s1H := hs1, s2H := hs2, s4H := hs4
      uopsH := fun idx u hi hu => by
        rw [h2_mem, if_neg (sg_uop_align_ne_reg_at hrb idx hi rd)]; exact hm0.uopsH idx u hi hu
      regsH := fun r => by
        rw [h2_mem, MachineState.getReg_setPC]
        by_cases hrr : r = rd
        · subst hrr; rw [if_pos rfl, MachineState.getReg_setReg_eq hrd0]
        · rw [if_neg (sg_reg_align_ne_reg_at hrb hrr), MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hrr)]
          exact hm0.regsH r
      memH := fun a ha => by
        rw [h2_mem, if_neg (sg_reg_align_ne_safe_at hrb a ha rd), MachineState.getMem_setPC, MachineState.getMem_setReg]
        exact hm0.memH a ha
      cbZeroH := by
        rw [h2_mem, if_neg (sg_reg_ne_cbZero_at hrb hrd0)]; exact hm0.cbZeroH }

theorem sg_step_vm_br_taken {rb : Word} {h h0 g : MachineState} {rd : Reg} {val off : Word}
    (hrb : validRegBase rb)
    (hm0 : SgHostMatchesAt rb h0 g)
    (hpc : h.pc = SG_PC_VM_BR_TAKEN)
    (hs0 : h.getReg .x8 = 0xfce000#64)
    (hs1 : h.getReg .x9 = rb)
    (hs2 : h.getReg .x18 = 0xfce000#64 + ((g.pc + 4#64) <<< 1))
    (hs4 : h.getReg .x20 = SG_PC_S4_BASE)
    (ha0 : h.getReg .x10 = val)
    (ht3 : h.getReg .x28 = BitVec.ofNat 64 (8 * sgSlot rd))
    (ht6 : h.getReg .x31 = (off - 4#64) <<< 1)
    (hmem : ∀ a, h.getMem a = h0.getMem a) :
    ∃ h' kw, kw ≤ 4 ∧ (rd = .x0 → kw = 2) ∧ Steps emuSignImage h kw kw h' ∧
      SgHostMatchesAt rb h' ((g.setReg rd val).setPC (g.pc + off)) ∧
      (∀ r ∈ cbHostKeep, h'.getReg r = h.getReg r) ∧
      (∀ a : Word, (∀ r : Reg, a ≠ rb + BitVec.ofNat 64 (8 * sgSlot r)) → h'.getMem a = h0.getMem a) := by
  have st1 := sgVmBlk b_sg_br_add (by decide) h hpc trivial
  set h1 := b_sg_br_add.res.toState h
  have h1_s2 : h1.getReg .x18 = 0xfce000#64 + ((g.pc + off) <<< 1) := by
    change h.getReg .x18 + h.getReg .x31 = _
    rw [hs2, ht6, uop_ptr_add_off]
  obtain ⟨h2, kw, hkw, hkw0, st2, hm2, hk2, hmem2⟩ :=
    sg_step_vm_wb hrb hm0 (h := h1) rfl hs0 hs1 h1_s2 hs4 ha0 ht3 hmem
  exact ⟨h2, 1 + kw, by omega, fun h0 => by have := hkw0 h0; omega, st1.trans st2, hm2,
    fun r hr => (hk2 r hr).trans (by cases r <;> first | rfl | (simp [cbHostKeep] at hr)), hmem2⟩

private theorem sg_step_j_at {k : Nat} {w : BitVec 32} {tgt : Word} {off : BitVec 21} {h : MachineState}
    (hw : vmSgCode[k]? = some w) (hd : decodeInstruction w = some (.base (.JAL .x0 off)))
    (hpc : h.pc = SG_PV k) (htgt : SG_PV k + signExtend21 off = tgt) :
    Steps emuSignImage h 1 1 (h.setPC tgt) := by
  have hf : fetch emuSignImage h = some (.base (.JAL .x0 off)) := (sgVm_fetch_word k w hw h hpc).trans hd
  have hm : (Micro.jal .x0 (signExtend21 off)).exec h = some (h.setPC tgt) := by
    simp only [Micro.exec, hpc, htgt]; rfl
  exact Steps.of_micro hf rfl hm

def sgAluHandlerOk (k : Nat) (op : BinOp) (cyc : Nat) : Bool :=
  match vmSgCode[k]?, vmSgCode[k + 1]? with
  | some wa, some wj =>
    match decodeInstruction wa, decodeInstruction wj with
    | some ia, some (.base (.JAL .x0 off)) =>
      match classify ia with
      | some (.alu .x10 op' (.reg .x10) (.reg .x11)) =>
        op' == op && instructionCycles ia == cyc &&
          SG_PV (k + 1) + signExtend21 off == SG_PC_VM_WB
      | _ => false
    | _, _ => false
  | _, _ => false

theorem sg_step_alu_op {k cyc : Nat} {op : BinOp} {h : MachineState}
    (hok : sgAluHandlerOk k op cyc = true) (hpc : h.pc = SG_PV k) :
    Steps emuSignImage h 2 (cyc + 1)
      ((h.setReg .x10 (op.eval (h.getReg .x10) (h.getReg .x11))).setPC SG_PC_VM_WB) := by
  unfold sgAluHandlerOk at hok
  split at hok; case h_2 => cases hok
  rename_i wa wj hwa hwj
  split at hok; case h_2 => cases hok
  rename_i ia off hda hdj
  split at hok; case h_2 => cases hok
  rename_i op' hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨rfl, hcyc⟩, htgt⟩ := hok
  have hf1 : fetch emuSignImage h = some ia := by rw [sgVm_fetch_word k wa hwa h hpc, hda]
  have st1 := Steps.of_micro hf1 hcl (show (Micro.alu .x10 op' (.reg .x10) (.reg .x11)).exec h = _ from rfl)
  rw [hcyc] at st1
  set h1 := (h.setReg .x10 (op'.eval (h.getReg .x10) (h.getReg .x11))).setPC (h.pc + 4#64)
  have h1_pc : h1.pc = SG_PV (k + 1) := by
    change h.pc + 4#64 = SG_PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [SG_PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact st1.trans (sg_step_j_at hwj hdj h1_pc htgt)

def sgLoadHandlerOk (k : Nat) (lk : LoadKind) : Bool :=
  match vmSgCode[k]?, vmSgCode[k + 1]? with
  | some wl, some wj =>
    match decodeInstruction wl, decodeInstruction wj with
    | some il, some (.base (.JAL .x0 off)) =>
      match classify il with
      | some (.load lk' .x10 .x7 0#64) =>
        lk' == lk && instructionCycles il == 1 &&
          SG_PV (k + 1) + signExtend21 off == SG_PC_VM_WB
      | _ => false
    | _, _ => false
  | _, _ => false

theorem sg_step_load_op {k : Nat} {lk : LoadKind} {h : MachineState}
    (hok : sgLoadHandlerOk k lk = true) (hpc : h.pc = SG_PV k)
    (hv : accessValid (h.getReg .x7) lk.width = true) :
    Steps emuSignImage h 2 2
      ((h.setReg .x10 (lk.read h (h.getReg .x7))).setPC SG_PC_VM_WB) := by
  unfold sgLoadHandlerOk at hok
  split at hok; case h_2 => cases hok
  rename_i wl wj hwl hwj
  split at hok; case h_2 => cases hok
  rename_i il off hdl hdj
  split at hok; case h_2 => cases hok
  rename_i lk' hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨rfl, hcyc⟩, htgt⟩ := hok
  have hf1 : fetch emuSignImage h = some il := by rw [sgVm_fetch_word k wl hwl h hpc, hdl]
  have hm1 : (Micro.load lk' .x10 .x7 0#64).exec h =
      some ((h.setReg .x10 (lk'.read h (h.getReg .x7 + 0#64))).setPC (h.pc + 4#64)) := by
    simp only [Micro.exec, BitVec.add_zero, hv, ↓reduceIte]; rfl
  have st1 := Steps.of_micro hf1 hcl hm1
  rw [hcyc] at st1
  set h1 := (h.setReg .x10 (lk'.read h (h.getReg .x7 + 0#64))).setPC (h.pc + 4#64)
  have h1_pc : h1.pc = SG_PV (k + 1) := by
    change h.pc + 4#64 = SG_PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [SG_PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have st2 := sg_step_j_at hwj hdj h1_pc htgt
  have h1_eq : h1.setPC SG_PC_VM_WB = (h.setReg .x10 (lk'.read h (h.getReg .x7))).setPC SG_PC_VM_WB := by
    simp only [h1, BitVec.add_zero, MachineState.setPC]
  exact h1_eq ▸ (st1.trans st2)

def sgStoreHandlerOk (k : Nat) (sk : StoreKind) : Bool :=
  match vmSgCode[k]?, vmSgCode[k + 1]? with
  | some w, some wj =>
    match decodeInstruction w, decodeInstruction wj with
    | some i, some (.base (.JAL .x0 off)) =>
      match classify i with
      | some (.store sk' .x7 .x11 0#64) =>
        sk' == sk && instructionCycles i == 1 &&
          SG_PV (k + 1) + signExtend21 off == SG_PC_VM_FETCH
      | _ => false
    | _, _ => false
  | _, _ => false

theorem sg_step_store_op {k : Nat} {sk : StoreKind} {h : MachineState}
    (hok : sgStoreHandlerOk k sk = true) (hpc : h.pc = SG_PV k)
    (hv : accessValid (h.getReg .x7) sk.width = true) :
    ∃ h', Steps emuSignImage h 2 2 h' ∧
      h'.pc = SG_PC_VM_FETCH ∧
      (∀ r : Reg, h'.getReg r = h.getReg r) ∧
      (∀ a : Word, h'.getMem a = (sk.write h (h.getReg .x7) (h.getReg .x11)).getMem a) := by
  unfold sgStoreHandlerOk at hok
  split at hok; case h_2 => cases hok
  rename_i w wj hk0 hk1
  split at hok; case h_2 => cases hok
  rename_i i off hdec hdecj
  split at hok; case h_2 => cases hok
  rename_i sk' hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨rfl, hcyc⟩, hpcj⟩ := hok
  have hf1 : fetch emuSignImage h = some i := (sgVm_fetch_word k w hk0 h hpc).trans hdec
  have hm1 : (Micro.store sk' .x7 .x11 0#64).exec h =
      some ((sk'.write h (h.getReg .x7) (h.getReg .x11)).setPC (h.pc + 4#64)) := by
    simp only [Micro.exec, BitVec.add_zero, hv, ↓reduceIte]; rfl
  have st1 := Steps.of_eq (Steps.of_micro hf1 hcl hm1) rfl hcyc
  set h1 := (sk'.write h (h.getReg .x7) (h.getReg .x11)).setPC (h.pc + 4#64)
  have h1_pc : h1.pc = SG_PV (k + 1) := by
    change h.pc + 4#64 = SG_PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [SG_PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have st2 := sg_step_j_at hk1 hdecj h1_pc hpcj
  have hreg_sw : ∀ (s : MachineState) (a v : Word) (r : Reg), (sk'.write s a v).getReg r = s.getReg r := by
    intro s a v r; cases sk' <;> simp [StoreKind.write, MachineState.setWord32, MachineState.setHalfword, MachineState.setByte, MachineState.setMem, MachineState.getReg]
  exact ⟨h1.setPC SG_PC_VM_FETCH, st1.trans st2, rfl, fun r => hreg_sw h _ _ r, fun _ => rfl⟩

def sgBranchHandlerOk (k : Nat) (op : CmpOp) : Bool :=
  match vmSgCode[k]?, vmSgCode[k + 1]? with
  | some wb, some wj =>
    match decodeInstruction wb, decodeInstruction wj with
    | some ib, some (.base (.JAL .x0 offj)) =>
      match classify ib with
      | some (.branch op' .x10 .x11 off) =>
        op' == op && instructionCycles ib == 1 &&
          SG_PV k + off == SG_PC_VM_BR_TAKEN &&
          SG_PV (k + 1) + signExtend21 offj == SG_PC_VM_FETCH
      | _ => false
    | _, _ => false
  | _, _ => false

theorem sg_step_branch_op {k : Nat} {op : CmpOp} {h : MachineState}
    (hok : sgBranchHandlerOk k op = true) (hpc : h.pc = SG_PV k) :
    ∃ n, n ≤ 2 ∧ (op.eval (h.getReg .x10) (h.getReg .x11) = true → n = 1) ∧
      Steps emuSignImage h n n
        (h.setPC (if op.eval (h.getReg .x10) (h.getReg .x11) then SG_PC_VM_BR_TAKEN else SG_PC_VM_FETCH)) := by
  unfold sgBranchHandlerOk at hok
  split at hok; case h_2 => cases hok
  rename_i wb wj hwb hwj
  split at hok; case h_2 => cases hok
  rename_i ib offj hdb hdj
  split at hok; case h_2 => cases hok
  rename_i op' off hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨rfl, hcyc⟩, htgtb⟩, htgtj⟩ := hok
  have hfb : fetch emuSignImage h = some ib := by rw [sgVm_fetch_word k wb hwb h hpc, hdb]
  by_cases hcond : op'.eval (h.getReg .x10) (h.getReg .x11) = true
  · refine ⟨1, by decide, fun _ => rfl, ?_⟩
    rw [if_pos hcond]
    have hmb : (Micro.branch op' .x10 .x11 off).exec h = some (h.setPC SG_PC_VM_BR_TAKEN) := by
      simp only [Micro.exec, hcond, ↓reduceIte, hpc, htgtb]
    have st1 := Steps.of_micro hfb hcl hmb; rw [hcyc] at st1; exact st1
  · refine ⟨2, le_rfl, fun h => absurd h hcond, ?_⟩
    rw [if_neg hcond]
    have hmb : (Micro.branch op' .x10 .x11 off).exec h = some (h.setPC (h.pc + 4#64)) := by
      simp only [Micro.exec, if_neg hcond]; rfl
    have st1 := Steps.of_micro hfb hcl hmb; rw [hcyc] at st1
    have h1_pc : (h.setPC (h.pc + 4#64)).pc = SG_PV (k + 1) := by
      change h.pc + 4#64 = SG_PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
      simp only [SG_PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have st2 := sg_step_j_at hwj hdj h1_pc htgtj
    have hset : (h.setPC (h.pc + 4#64)).setPC SG_PC_VM_FETCH = h.setPC SG_PC_VM_FETCH := by
      simp [MachineState.setPC]
    exact hset ▸ (st1.trans st2)

def sgBinOpCyc : BinOp → Nat
  | .mul | .mulhu | .divu | .remu => 4
  | _ => 1

private theorem sg_classify_alu_cyc {i : Instruction} {rd : Reg} {op : BinOp} {a b}
    (hcl : classify i = some (.alu rd op a b)) : sgBinOpCyc op ≤ instructionCycles i := by
  cases i with
  | base j =>
    cases j <;> simp only [classify, Option.some.injEq, reduceCtorEq] at hcl
    all_goals
      injection hcl with _ hop _ _
      subst hop
      simp [sgBinOpCyc, instructionCycles]
  | word wop _ _ _ =>
    simp only [classify, Option.some.injEq, Micro.alu.injEq] at hcl
    obtain ⟨_, rfl, _, _⟩ := hcl
    cases wop <;> simp [sgBinOpCyc, instructionCycles]
  | sraiw _ _ _ =>
    simp only [classify, Option.some.injEq, Micro.alu.injEq] at hcl
    obtain ⟨_, rfl, _, _⟩ := hcl
    simp [sgBinOpCyc, instructionCycles]

private theorem sg_instructionCycles_pos (i : Instruction) : 1 ≤ instructionCycles i := by
  cases i with
  | base j => cases j <;> simp [instructionCycles]
  | word wop _ _ _ => cases wop <;> simp [instructionCycles]
  | sraiw _ _ _ => simp [instructionCycles]

private theorem sg_instructionCycles_le4 (i : Instruction) : instructionCycles i ≤ 4 := by
  cases i with
  | base j => cases j <;> simp [instructionCycles]
  | word wop _ _ _ => cases wop <;> simp [instructionCycles]
  | sraiw _ _ _ => simp [instructionCycles]

theorem sg_alu_dispatch_ok :
    ∀ b, 96 ≤ b → b ≤ 228 → ∀ op, sgUopBinOp b = some op →
      ((SG_PC_HANDLERS_BASE + BitVec.ofNat 64 b) &&& ~~~1#64) = SG_PV (105 + b / 4) ∧
      sgAluHandlerOk (105 + b / 4) op (sgBinOpCyc op) = true := by
  intro b h1 h2 op hop
  interval_cases b <;> simp only [sgUopBinOp, Option.some.injEq, reduceCtorEq] at hop
  all_goals subst hop; exact ⟨by decide, by decide⟩

def sgHasLoad (k : Nat) (lk : LoadKind) : Bool :=
  match vmSgCode[k]? with
  | some wl =>
    match decodeInstruction wl with
    | some il =>
      match classify il with
      | some (.load lk' .x10 .x7 0#64) => lk' == lk && instructionCycles il == 1
      | _ => false
    | none => false
  | none => false

def SgLoadRun (k : Nat) (lk : LoadKind) (cyc : Nat) : Prop :=
  ∀ (h : MachineState), h.pc = SG_PV k → h.getReg .x11 = 0#64 → accessValid (h.getReg .x7) lk.width = true →
    Steps emuSignImage h cyc cyc
      ((h.setReg .x10 (lk.read h (h.getReg .x7))).setPC SG_PC_VM_WB)

private theorem sg_direct_load {k : Nat} {lk : LoadKind} (hok : sgLoadHandlerOk k lk = true) :
    SgLoadRun k lk 2 := fun h hpc _ hv => sg_step_load_op hok hpc hv

private theorem sg_fall_load {k : Nat} {lk : LoadKind} {op : BinOp}
    (hld : sgHasLoad k lk = true) (halu : sgAluHandlerOk (k + 1) op 1 = true)
    (hid : ∀ v : Word, op.eval v 0#64 = v) :
    SgLoadRun k lk 3 := fun h hpc ha1 hv => by
  unfold sgHasLoad at hld
  split at hld; case h_2 => cases hld
  rename_i wl hwl
  split at hld; case h_2 => cases hld
  rename_i il hdl
  split at hld; case h_2 => cases hld
  rename_i lk' hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at hld
  obtain ⟨rfl, hcyc⟩ := hld
  have hf1 : fetch emuSignImage h = some il := by rw [sgVm_fetch_word k wl hwl h hpc, hdl]
  have hm1 : (Micro.load lk' .x10 .x7 0#64).exec h =
      some ((h.setReg .x10 (lk'.read h (h.getReg .x7 + 0#64))).setPC (h.pc + 4#64)) := by
    simp only [Micro.exec, BitVec.add_zero, hv, ↓reduceIte]; rfl
  have st1 := Steps.of_micro hf1 hcl hm1
  rw [hcyc] at st1
  set h1 := (h.setReg .x10 (lk'.read h (h.getReg .x7 + 0#64))).setPC (h.pc + 4#64)
  have h1_pc : h1.pc = SG_PV (k + 1) := by
    change h.pc + 4#64 = SG_PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [SG_PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have st2 := sg_step_alu_op halu h1_pc
  have h1_a0 : h1.getReg .x10 = lk'.read h (h.getReg .x7) := by
    rw [show h1 = (h.setReg .x10 (lk'.read h (h.getReg .x7 + 0#64))).setPC (h.pc + 4#64) from rfl,
      setReg_x10_setPC_getReg_eq, BitVec.add_zero]
  have h1_a1 : h1.getReg .x11 = 0#64 :=
    (setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans ha1
  rw [h1_a0, h1_a1, hid] at st2
  have hset : (h1.setReg .x10 (lk'.read h (h.getReg .x7))).setPC SG_PC_VM_WB =
      (h.setReg .x10 (lk'.read h (h.getReg .x7))).setPC SG_PC_VM_WB := by
    apply MachineState.ext'
    · funext r; by_cases hr : r = .x10
      · subst hr; simp [MachineState.setReg, MachineState.setPC]
      · simp [MachineState.setReg, MachineState.setPC, h1, hr]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  exact hset ▸ (st1.trans st2)

theorem sg_load_dispatch_ok :
    ∀ b, 160 ≤ b → b ≤ 196 → ∀ lk, sgUopLoadKind b = some lk →
      ((SG_PC_HANDLERS_BASE + BitVec.ofNat 64 b) &&& ~~~1#64) = SG_PV (105 + b / 4) ∧
      ∃ lcyc ≤ 3, SgLoadRun (105 + b / 4) lk lcyc := by
  intro b h1 h2 lk hlk
  interval_cases b <;> simp only [sgUopLoadKind, Option.some.injEq, reduceCtorEq] at hlk <;> subst hlk
  · exact ⟨by decide, 3, le_rfl, sg_fall_load (op := .sll) (by decide) (by decide) (fun v => by simp [BinOp.eval])⟩
  · exact ⟨by decide, 3, le_rfl, sg_fall_load (op := .srl) (by decide) (by decide) (fun v => by simp [BinOp.eval])⟩
  · exact ⟨by decide, 3, le_rfl, sg_fall_load (op := .xor) (by decide) (by decide) (fun v => by simp [BinOp.eval])⟩
  · exact ⟨by decide, 2, by decide, sg_direct_load (by decide)⟩

private theorem sg_testBit_ff (k : Nat) : (0xff : Nat).testBit k = decide (k < 8) := by
  simpa using Nat.testBit_two_pow_sub_one (n := 8) (i := k)

private theorem sg_merge_db (v : Word) :
    StoreKind.merge .b v 0 v = v := by
  unfold StoreKind.merge replaceByte
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat,
    Nat.zero_mul, Nat.sub_zero, Nat.zero_le, decide_true, Bool.true_and, hi, sg_testBit_ff]
  by_cases h8 : i < 8 <;> simp [h8, hi]

private theorem sg_d_then_b (s : MachineState) (a v : Word) (hv : accessValid a StoreKind.d.width = true) :
    accessValid a StoreKind.b.width = true ∧
    ∀ x, (StoreKind.b.write (StoreKind.d.write s a v) a v).getMem x = (StoreKind.d.write s a v).getMem x := by
  change accessValid a 8 = true at hv
  unfold accessValid rangeValid at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  have ha : alignToDword a = a := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat]; omega
  have hb : byteOffset a = 0 := by rw [byteOffset_eq]; omega
  constructor
  · change accessValid a 1 = true
    unfold accessValid rangeValid; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  intro x
  rw [StoreKind.write_sub _ _ _ _ (by decide), ha, hb]
  change ((s.setMem a v).setMem a _).getMem x = (s.setMem a v).getMem x
  rw [show StoreKind.d.write s a v = s.setMem a v from rfl, setMem_getMem_self, sg_merge_db]
  by_cases hx : x = a
  · subst hx; simp only [setMem_getMem_self]
  · exact setMem_getMem_ne _ _ hx

private theorem sg_step_wb_skip (h : MachineState) (hpc : h.pc = SG_PC_VM_WB) (ht3 : h.getReg .x28 = 0#64) :
    Steps emuSignImage h 1 1 (h.setPC SG_PC_VM_FETCH) := by
  have st := sgVmBlk b_sg_wb_chk (by decide) h hpc trivial
  have hpc' : (b_sg_wb_chk.res.toState h).pc = SG_PC_VM_FETCH := by
    simp only [Result.toState_pc, b_sg_wb_chk.res, E.eval, CmpOp.eval, ht3]; decide
  have heq : b_sg_wb_chk.res.toState h = h.setPC SG_PC_VM_FETCH :=
    MachineState.ext' (by funext r; cases r <;> rfl) rfl rfl hpc' rfl rfl rfl rfl
  exact heq ▸ st

private theorem sg_step_alu_skip {k : Nat} {op : BinOp} {h : MachineState}
    (hok : sgAluHandlerOk k op 1 = true) (hpc : h.pc = SG_PV k) (ht3 : h.getReg .x28 = 0#64) :
    Steps emuSignImage h 3 3 ((h.setReg .x10 (op.eval (h.getReg .x10) (h.getReg .x11))).setPC SG_PC_VM_FETCH) := by
  have st1 := sg_step_alu_op hok hpc
  have st2 := sg_step_wb_skip ((h.setReg .x10 (op.eval (h.getReg .x10) (h.getReg .x11))).setPC SG_PC_VM_WB) rfl
    ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans ht3)
  have hset : ((h.setReg .x10 (op.eval (h.getReg .x10) (h.getReg .x11))).setPC SG_PC_VM_WB).setPC SG_PC_VM_FETCH =
      (h.setReg .x10 (op.eval (h.getReg .x10) (h.getReg .x11))).setPC SG_PC_VM_FETCH := by simp [MachineState.setPC]
  exact hset ▸ st1.trans st2

def SgStoreRun (k : Nat) (sk : StoreKind) (cycles : Nat) : Prop :=
  ∀ (h : MachineState), h.pc = SG_PV k → h.getReg .x28 = 0#64 → accessValid (h.getReg .x7) sk.width = true →
    ∃ h', Steps emuSignImage h cycles cycles h' ∧
      h'.pc = SG_PC_VM_FETCH ∧
      (∀ r : Reg, r ≠ .x10 → h'.getReg r = h.getReg r) ∧
      (∀ a : Word, h'.getMem a = (sk.write h (h.getReg .x7) (h.getReg .x11)).getMem a)

def sgHasStore (k : Nat) (sk : StoreKind) : Bool :=
  match vmSgCode[k]? with
  | some w =>
    match decodeInstruction w with
    | some i =>
      match classify i with
      | some (.store sk' .x7 .x11 0#64) => sk' == sk && instructionCycles i == 1
      | _ => false
    | none => false
  | none => false

private theorem sg_prepend_store {k cyc : Nat} {sk sk' : StoreKind}
    (hok : sgHasStore k sk = true) (next : SgStoreRun (k + 1) sk' cyc)
    (collapse : ∀ s a v, accessValid a sk.width = true →
      accessValid a sk'.width = true ∧ ∀ x, (sk'.write (sk.write s a v) a v).getMem x = (sk.write s a v).getMem x) :
    SgStoreRun k sk (1 + cyc) := by
  intro h hpc ht3 hv
  unfold sgHasStore at hok
  split at hok; case h_2 => cases hok
  rename_i w hw
  split at hok; case h_2 => cases hok
  rename_i i hdec
  split at hok; case h_2 => cases hok
  rename_i sk0 hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨rfl, hcyc⟩ := hok
  have hf1 : fetch emuSignImage h = some i := (sgVm_fetch_word k w hw h hpc).trans hdec
  have hm1 : (Micro.store sk0 .x7 .x11 0#64).exec h =
      some ((sk0.write h (h.getReg .x7) (h.getReg .x11)).setPC (h.pc + 4#64)) := by
    simp only [Micro.exec, BitVec.add_zero, hv, ↓reduceIte]; rfl
  have st1 := Steps.of_eq (Steps.of_micro hf1 hcl hm1) rfl hcyc
  set h1 := (sk0.write h (h.getReg .x7) (h.getReg .x11)).setPC (h.pc + 4#64)
  have h1_pc : h1.pc = SG_PV (k + 1) := by
    change h.pc + 4#64 = SG_PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [SG_PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hreg : ∀ r, h1.getReg r = h.getReg r := by
    intro r; unfold h1; cases sk0 <;> rfl
  obtain ⟨hv', collapse'⟩ := collapse h (h.getReg .x7) (h.getReg .x11) hv
  obtain ⟨h2, st2, h2pc, h2reg, h2mem⟩ := next h1 h1_pc ((hreg .x28).trans ht3) (by rw [hreg]; exact hv')
  refine ⟨h2, st1.trans st2, h2pc, fun r hr => (h2reg r hr).trans (hreg r), ?_⟩
  intro a
  rw [h2mem, hreg, hreg]
  exact Eq.trans (by unfold h1; cases sk' <;> rfl) (collapse' a)

private theorem sg_fall_store {k : Nat} {sk : StoreKind} {op : BinOp}
    (hst : sgHasStore k sk = true) (halu : sgAluHandlerOk (k + 1) op 1 = true) :
    SgStoreRun k sk 4 := by
  intro h hpc ht3 hv
  unfold sgHasStore at hst
  split at hst; case h_2 => cases hst
  rename_i w hw
  split at hst; case h_2 => cases hst
  rename_i i hdec
  split at hst; case h_2 => cases hst
  rename_i sk0 hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at hst
  obtain ⟨rfl, hcyc⟩ := hst
  have hf1 : fetch emuSignImage h = some i := (sgVm_fetch_word k w hw h hpc).trans hdec
  have hm1 : (Micro.store sk0 .x7 .x11 0#64).exec h =
      some ((sk0.write h (h.getReg .x7) (h.getReg .x11)).setPC (h.pc + 4#64)) := by
    simp only [Micro.exec, BitVec.add_zero, hv, ↓reduceIte]; rfl
  have st1 := Steps.of_eq (Steps.of_micro hf1 hcl hm1) rfl hcyc
  set h1 := (sk0.write h (h.getReg .x7) (h.getReg .x11)).setPC (h.pc + 4#64)
  have h1_pc : h1.pc = SG_PV (k + 1) := by
    change h.pc + 4#64 = SG_PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [SG_PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hreg : ∀ r, h1.getReg r = h.getReg r := by intro r; unfold h1; cases sk0 <;> rfl
  have st2 := sg_step_alu_skip halu h1_pc ((hreg .x28).trans ht3)
  refine ⟨_, st1.trans st2, rfl,
    fun r hr => (setReg_x10_setPC_getReg_ne _ _ _ hr).trans (hreg r),
    fun a => by rw [setReg_setPC_getMem]; rfl⟩

theorem sg_store_dispatch_ok :
    ∀ b, 88 ≤ b → b ≤ 92 → ∀ sk : StoreKind, sgUopStoreKind b = some sk →
      ((SG_PC_HANDLERS_BASE + BitVec.ofNat 64 b) &&& ~~~1#64) = SG_PV (105 + b / 4) ∧
      ∃ cyc ≤ 5, SgStoreRun (105 + b / 4) sk cyc := by
  intro b h1 h2 sk hsk
  have hb : SgStoreRun 128 .b 4 := sg_fall_store (op := .add) (by decide) (by decide)
  have hd : SgStoreRun 127 .d 5 := sg_prepend_store (by decide) hb sg_d_then_b
  interval_cases b <;> simp only [sgUopStoreKind, Option.some.injEq, reduceCtorEq] at hsk <;> subst hsk
  · exact ⟨by decide, 5, le_rfl, hd⟩
  · exact ⟨by decide, 4, by decide, hb⟩

def SgBranchRun (k : Nat) (op : CmpOp) : Prop :=
  ∀ h : MachineState, h.pc = SG_PV k → h.getReg .x28 = 0#64 →
    ∃ n h', n ≤ 5 ∧ (op.eval (h.getReg .x10) (h.getReg .x11) = true → n = 1 ∧ h' = h.setPC SG_PC_VM_BR_TAKEN) ∧
      (op.eval (h.getReg .x10) (h.getReg .x11) = false →
        h'.pc = SG_PC_VM_FETCH ∧ (∀ r : Reg, r ≠ .x10 → h'.getReg r = h.getReg r) ∧ (∀ a, h'.getMem a = h.getMem a)) ∧
      Steps emuSignImage h n n h'

private def sgFirstTest (k : Nat) (op : CmpOp) : Bool :=
  match vmSgCode[k]? with
  | some wb =>
    match decodeInstruction wb with
    | some ib =>
      match classify ib with
      | some (.branch op' .x10 .x11 off) =>
        op' == op && instructionCycles ib == 1 && SG_PV k + off == SG_PC_VM_BR_TAKEN
      | _ => false
    | _ => false
  | _ => false

private theorem sg_fall_branch_4 {k : Nat} {op : CmpOp} {aop : BinOp}
    (first : sgFirstTest k op = true) (halu : sgAluHandlerOk (k + 1) aop 1 = true) :
    ∀ (h : MachineState), h.pc = SG_PV k → h.getReg .x28 = 0#64 →
      ∃ n h', n ≤ 4 ∧
        (op.eval (h.getReg .x10) (h.getReg .x11) = true → n = 1 ∧ h' = h.setPC SG_PC_VM_BR_TAKEN) ∧
        (op.eval (h.getReg .x10) (h.getReg .x11) = false →
          h'.pc = SG_PC_VM_FETCH ∧ (∀ r, r ≠ .x10 → h'.getReg r = h.getReg r) ∧ (∀ a, h'.getMem a = h.getMem a)) ∧
        Steps emuSignImage h n n h' := fun h hpc ht3 => by
  unfold sgFirstTest at first
  split at first; case h_2 => cases first
  rename_i wb hwb
  split at first; case h_2 => cases first
  rename_i ib hdb
  split at first; case h_2 => cases first
  rename_i op' off hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at first
  obtain ⟨⟨rfl, hcyc⟩, htgt⟩ := first
  have hfb : fetch emuSignImage h = some ib := by rw [sgVm_fetch_word k wb hwb h hpc, hdb]
  by_cases hcond : op'.eval (h.getReg .x10) (h.getReg .x11) = true
  · have hmb : (Micro.branch op' .x10 .x11 off).exec h = some (h.setPC SG_PC_VM_BR_TAKEN) := by
      simp only [Micro.exec, hcond, ↓reduceIte, hpc, htgt]
    have st1 := Steps.of_micro hfb hcl hmb; rw [hcyc] at st1
    exact ⟨1, h.setPC SG_PC_VM_BR_TAKEN, by decide, fun _ => ⟨rfl, rfl⟩,
      (fun hf => by rw [hcond] at hf; cases hf), st1⟩
  · have hfalse : op'.eval (h.getReg .x10) (h.getReg .x11) = false := by cases h' : op'.eval _ _ <;> simp_all
    have hmb : (Micro.branch op' .x10 .x11 off).exec h = some (h.setPC (h.pc + 4#64)) := by
      simp only [Micro.exec, hfalse]; rfl
    have st1 := Steps.of_micro hfb hcl hmb; rw [hcyc] at st1
    have h1_pc : (h.setPC (h.pc + 4#64)).pc = SG_PV (k + 1) := by
      change h.pc + 4#64 = SG_PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
      simp only [SG_PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have st2 := sg_step_alu_skip halu h1_pc ht3
    exact ⟨4, _, by decide, fun ht => absurd ht hcond,
      fun _ => ⟨rfl, fun r hr => setReg_x10_setPC_getReg_ne _ _ _ hr, fun _ => rfl⟩, st1.trans st2⟩

private theorem sg_fall_branch {k : Nat} {op : CmpOp} {aop : BinOp}
    (first : sgFirstTest k op = true) (halu : sgAluHandlerOk (k + 1) aop 1 = true) :
    SgBranchRun k op := fun h hpc ht3 => by
  obtain ⟨n, h', hn, ht, hf, st⟩ := sg_fall_branch_4 first halu h hpc ht3
  exact ⟨n, h', by omega, ht, hf, st⟩

private theorem sg_shared_branch {k : Nat} {op next : CmpOp} {aop : BinOp}
    (first : sgFirstTest k op = true) (second : sgFirstTest (k + 1) next = true)
    (halu : sgAluHandlerOk (k + 2) aop 1 = true)
    (disjoint : ∀ a b, op.eval a b = false → next.eval a b = false) :
    SgBranchRun k op := fun h hpc ht3 => by
  unfold sgFirstTest at first
  split at first; case h_2 => cases first
  rename_i wb hwb
  split at first; case h_2 => cases first
  rename_i ib hdb
  split at first; case h_2 => cases first
  rename_i op' off hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at first
  obtain ⟨⟨rfl, hcyc⟩, htgt⟩ := first
  have hfb : fetch emuSignImage h = some ib := by rw [sgVm_fetch_word k wb hwb h hpc, hdb]
  by_cases hcond : op'.eval (h.getReg .x10) (h.getReg .x11) = true
  · have hmb : (Micro.branch op' .x10 .x11 off).exec h = some (h.setPC SG_PC_VM_BR_TAKEN) := by
      simp only [Micro.exec, hcond, ↓reduceIte, hpc, htgt]
    have st1 := Steps.of_micro hfb hcl hmb; rw [hcyc] at st1
    exact ⟨1, h.setPC SG_PC_VM_BR_TAKEN, by decide, fun _ => ⟨rfl, rfl⟩,
      (fun hf => by rw [hcond] at hf; cases hf), st1⟩
  · have hfalse : op'.eval (h.getReg .x10) (h.getReg .x11) = false := by cases h' : op'.eval _ _ <;> simp_all
    have hmb : (Micro.branch op' .x10 .x11 off).exec h = some (h.setPC (h.pc + 4#64)) := by
      simp only [Micro.exec, hfalse]; rfl
    have st1 := Steps.of_micro hfb hcl hmb; rw [hcyc] at st1
    have h1_pc : (h.setPC (h.pc + 4#64)).pc = SG_PV (k + 1) := by
      change h.pc + 4#64 = SG_PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
      simp only [SG_PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨n2, h2, hn2, _, h2f, st2⟩ := sg_fall_branch_4 second halu (h.setPC (h.pc + 4#64)) h1_pc ht3
    have hnext_f : next.eval ((h.setPC (h.pc + 4#64)).getReg .x10) ((h.setPC (h.pc + 4#64)).getReg .x11) = false :=
      disjoint _ _ hfalse
    obtain ⟨h2pc, h2r, h2m⟩ := h2f hnext_f
    exact ⟨1 + n2, h2, by omega, fun ht => absurd ht hcond, fun _ => ⟨h2pc, h2r, h2m⟩, st1.trans st2⟩

theorem sg_branch_dispatch_ok :
    ∀ b, 104 ≤ b → b ≤ 148 → ∀ op, sgUopCmpOp b = some op →
      ((SG_PC_HANDLERS_BASE + BitVec.ofNat 64 b) &&& ~~~1#64) = SG_PV (105 + b / 4) ∧
      SgBranchRun (105 + b / 4) op := by
  intro b h1 h2 op hop
  interval_cases b <;> simp only [sgUopCmpOp, Option.some.injEq, reduceCtorEq] at hop <;> subst hop
  · refine ⟨by decide, sg_shared_branch (next := .eq) (aop := .sub) (by decide) (by decide) (by decide) ?_⟩
    intro a b h; simp only [CmpOp.eval, beq_eq_false_iff_ne] at h ⊢; intro heq; subst heq; simp [BitVec.ult] at h
  · exact ⟨by decide, sg_fall_branch (aop := .sub) (by decide) (by decide)⟩
  · refine ⟨by decide, sg_shared_branch (next := .ltu) (aop := .and) (by decide) (by decide) (by decide) ?_⟩
    intro a b h; simp only [CmpOp.eval, BitVec.ult, bne_eq_false_iff_eq, decide_eq_false_iff_not] at h ⊢; subst h; omega
  · exact ⟨by decide, sg_fall_branch (aop := .and) (by decide) (by decide)⟩
  · exact ⟨by decide, sg_fall_branch (aop := .sltu) (by decide) (by decide)⟩
  · exact ⟨by decide, sg_fall_branch (aop := .or) (by decide) (by decide)⟩

/-! ### Main VM simulation theorems: cold ordinary step, `ECALL`, and `NATIVE_CALL` bridge -/

private theorem sgUopOk_classify_some {idx : Nat} {u : BitVec 64} {w : BitVec 32} {i : Instruction}
    (hf : decodeInstruction w = some i) (hne : i ≠ .base .ECALL) (hok : sgUopOk idx u w = true) :
    ∃ m, classify i = some m ∧ sgUopMatchesMicro idx u m = true := by
  unfold sgUopOk at hok
  rw [hf] at hok
  cases i with
  | base j =>
    cases j <;> first
      | exact absurd rfl hne
      | (cases hcl : classify _ with
         | none => simp [hcl] at hok
         | some m => exact ⟨m, rfl, by simpa [hcl] using hok⟩)
  | word _ _ _ _ =>
    cases hcl : classify _ with
    | none => simp [hcl] at hok
    | some m => exact ⟨m, rfl, by simpa [hcl] using hok⟩
  | sraiw _ _ _ =>
    cases hcl : classify _ with
    | none => simp [hcl] at hok
    | some m => exact ⟨m, rfl, by simpa [hcl] using hok⟩

private theorem sgUopBinOp_bounds {b : Nat} {op : BinOp} (h : sgUopBinOp b = some op) :
    96 ≤ b ∧ b ≤ 228 := by
  unfold sgUopBinOp at h
  split at h <;> simp at h <;> omega

private theorem sgUopLoadKind_bounds {b : Nat} {lk : LoadKind} (h : sgUopLoadKind b = some lk) :
    160 ≤ b ∧ b ≤ 196 := by
  unfold sgUopLoadKind at h
  split at h <;> simp at h <;> omega

private theorem sgUopStoreKind_bounds {b : Nat} {sk : StoreKind} (h : sgUopStoreKind b = some sk) :
    88 ≤ b ∧ b ≤ 92 := by
  unfold sgUopStoreKind at h
  split at h <;> simp at h <;> omega

private theorem sgUopCmpOp_bounds {b : Nat} {op : CmpOp} (h : sgUopCmpOp b = some op) :
    104 ≤ b ∧ b ≤ 148 := by
  unfold sgUopCmpOp at h
  split at h <;> simp at h <;> omega

private theorem cbHostKeep_ne_x10 {r : Reg} (hr : r ∈ cbHostKeep) : r ≠ .x10 := by
  rcases (by simpa [cbHostKeep] using hr :
      r = .x19 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem classify_load_safe {g : MachineState} {i : Instruction} {lk : LoadKind} {rd rs : Reg} {off : Word}
    (hcl : classify i = some (.load lk rd rs off)) (hsafe : SafeInstr g i) : SafeWord (g.getReg rs + off) := by
  cases i with
  | base j =>
    cases j <;> simp only [classify, Option.some.injEq, reduceCtorEq] at hcl
    all_goals (injection hcl with h1 h2 h3 h4; cases h1; subst h2 h3 h4; simpa [SafeInstr, memAccess] using hsafe)
  | word _ _ _ _ => simp [classify] at hcl
  | sraiw _ _ _ => simp [classify] at hcl

private theorem classify_store_safe {g : MachineState} {i : Instruction} {sk : StoreKind} {rs1 rs2 : Reg} {off : Word}
    (hcl : classify i = some (.store sk rs1 rs2 off)) (hsafe : SafeInstr g i) : SafeWord (g.getReg rs1 + off) := by
  cases i with
  | base j =>
    cases j <;> simp only [classify, Option.some.injEq, reduceCtorEq] at hcl
    all_goals (injection hcl with h1 h2 h3 h4; cases h1; subst h2 h3 h4; simpa [SafeInstr, memAccess] using hsafe)
  | word _ _ _ _ => simp [classify] at hcl
  | sraiw _ _ _ => simp [classify] at hcl

/-- Any unpacked non-hot slot (whether original guest instruction or patched stub word)
    simulates its decoded instruction `i` in `≤ 20 + instructionCycles i` cycles. -/
theorem emu_sg_word_step_at {rb : Word} {h g g' : MachineState} {idx : Nat} {i : Instruction}
    (hrb : validRegBase rb)
    (hm : SgHostMatchesAt rb h g)
    (hgpc : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0)
    (hidx_eq : (g.pc.toNat - 0x1000) / 4 = idx)
    (hidx : idx < 4341)
    (hf : decodeInstruction (sgStubWord idx (sgGuestCode[idx]'(by rw [sgGuestCode_len]; exact hidx))) = some i)
    (hs : ordinaryStep g i = some g')
    (hsafe : SafeInstr g i)
    (hcold : ∃ u, sgUopsOpt[idx]? = some (some u) ∧ sgHotTarget idx = none) :
    ∃ h' k c, k ≤ 21 ∧ c ≤ 20 + instructionCycles i ∧ Steps emuSignImage h k c h' ∧
      SgHostMatchesAt rb h' g' ∧
      (∀ r ∈ cbHostKeep, h'.getReg r = h.getReg r) ∧
      (∀ a : Word, ¬SafeWord a → (∀ r : Reg, a ≠ rb + BitVec.ofNat 64 (8 * sgSlot r)) →
        h'.getMem a = h.getMem a) := by
  have hicyc_pos := sg_instructionCycles_pos i
  obtain ⟨u, hu_at, hnot_hot⟩ := hcold
  have hok := sgSlotOk_at idx hidx
  have hu_eq : sgUopsOpt[idx]'(by rw [sgUopsOpt_len]; exact hidx) = some u :=
    (List.getElem?_eq_some_iff.mp hu_at).2
  rw [hu_eq] at hok
  unfold sgSlotOk at hok
  rw [hnot_hot] at hok
  have hne_ecall : i ≠ .base .ECALL := ordinaryStep_ne_ecall hs
  obtain ⟨m, hcl, hm_match⟩ := sgUopOk_classify_some hf hne_ecall hok
  have hpc_idx : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0 ∧ (g.pc.toNat - 0x1000) / 4 = idx :=
    ⟨hgpc.1, hgpc.2, hidx_eq⟩
  ·
    have hm_exec : m.exec g = some g' := (classify_sound hcl g).symm.trans hs
    cases m with
      | alu rd op a b =>
        simp only [Micro.exec, Option.some.injEq] at hm_exec; subst hm_exec
        cases a <;> cases b <;> simp [sgUopMatchesMicro] at hm_match
        case reg.reg rs1 rs2 =>
          have hcyc_le := sg_classify_alu_cyc hcl
          obtain ⟨⟨⟨hbop, hnu⟩, hrd⟩, hpair⟩ := hm_match
          have hb22 : 96 ≤ sgUopBase u ∧ sgUopBase u ≤ 228 := sgUopBinOp_bounds hbop
          have hpair' : (sgUopRs1_8 u = 8 * sgSlot rs1 ∧ sgUopRs2_8 u = 8 * sgSlot rs2) ∨
              (sgCommutative op = true ∧ sgUopRs1_8 u = 8 * sgSlot rs2 ∧ sgUopRs2_8 u = 8 * sgSlot rs1) := by
            rcases hpair with ⟨h1, h2⟩ | ⟨⟨hc, h1⟩, h2⟩
            · exact .inl ⟨h1, h2⟩
            · exact .inr ⟨hc, h1, h2⟩
          obtain ⟨hd, kd, hkd, _, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                  _, hd_eval, hd_t3, _, hd_keep, hd_mem⟩ :
              ∃ hd kd, kd ≤ 15 ∧ (sgUopUseImm u = true → kd ≤ 14) ∧ Steps emuSignImage h kd kd hd ∧
                hd.pc = ((SG_PC_HANDLERS_BASE + BitVec.ofNat 64 (sgUopBase u)) &&& ~~~1#64) ∧
                hd.getReg .x8 = 0xfce000#64 ∧ hd.getReg .x9 = rb ∧
                hd.getReg .x18 = 0xfce000#64 + ((g.pc + 4#64) <<< 1) ∧ hd.getReg .x20 = SG_PC_S4_BASE ∧
                True ∧ op.eval (hd.getReg .x10) (hd.getReg .x11) = op.eval (g.getReg rs1) (g.getReg rs2) ∧
                hd.getReg .x28 = BitVec.ofNat 64 (8 * sgSlot rd) ∧ True ∧
                (∀ r ∈ cbHostKeep, hd.getReg r = h.getReg r) ∧ (∀ a, hd.getMem a = h.getMem a) := by
            rcases hpair' with ⟨hrs1, hrs2⟩ | ⟨hcomm, hrs1, hrs2⟩
            · obtain ⟨hd, kd, hkd, hkdi, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                      _, hd_a0, hd_a1, hd_t3, _, hd_keep, hd_mem⟩ :=
                sg_step_fetch_disp hrb hm hpc_idx hidx hu_at hrd hrs1 hrs2
              rw [hnu] at hd_a1; simp only [Bool.false_eq_true, ↓reduceIte] at hd_a1
              exact ⟨hd, kd, hkd, hkdi, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4, trivial,
                by rw [hd_a0, hd_a1], hd_t3, trivial, hd_keep, hd_mem⟩
            · obtain ⟨hd, kd, hkd, hkdi, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                      _, hd_a0, hd_a1, hd_t3, _, hd_keep, hd_mem⟩ :=
                sg_step_fetch_disp hrb hm hpc_idx hidx hu_at hrd hrs1 hrs2
              rw [hnu] at hd_a1; simp only [Bool.false_eq_true, ↓reduceIte] at hd_a1
              exact ⟨hd, kd, hkd, hkdi, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4, trivial,
                by rw [hd_a0, hd_a1, sgCommutative_comm hcomm], hd_t3, trivial, hd_keep, hd_mem⟩
          obtain ⟨hpc_alu, halu⟩ := sg_alu_dispatch_ok (sgUopBase u) hb22.1 hb22.2 op hbop
          rw [hpc_alu] at hd_pc
          have sta := sg_step_alu_op halu hd_pc; rw [hd_eval] at sta
          set ha := (hd.setReg .x10 (op.eval (g.getReg rs1) (g.getReg rs2))).setPC SG_PC_VM_WB
          obtain ⟨hf', kw, hkw, _, stw, hmf, hfk, hfm⟩ :=
            sg_step_vm_wb hrb (h := ha) hm rfl
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s0)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s1)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s2)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s4)
              (setReg_x10_setPC_getReg_eq _ _ _)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t3) hd_mem
          exact ⟨hf', kd + 2 + kw, kd + (sgBinOpCyc op + 1) + kw, by omega, by omega, (std.trans sta).trans stw, hmf,
            fun r hr => (hfk r hr).trans ((setReg_x10_setPC_getReg_ne _ _ _ (cbHostKeep_ne_x10 hr)).trans (hd_keep r hr)),
            fun a _ hnr => hfm a hnr⟩
        case reg.imm rs1 v =>
          have hcyc_le := sg_classify_alu_cyc hcl
          obtain ⟨⟨⟨⟨⟨hbop, hu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
          have hb22 : 96 ≤ sgUopBase u ∧ sgUopBase u ≤ 228 := sgUopBinOp_bounds hbop
          obtain ⟨hd, kd, hkd, _, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                  _, hd_a0, hd_a1, hd_t3, _, hd_keep, hd_mem⟩ :=
            sg_step_fetch_disp hrb (rs2 := .x0) hm hpc_idx hidx hu_at hrd hrs1 hrs2
          rw [hu, himm] at hd_a1; simp only [↓reduceIte] at hd_a1
          obtain ⟨hpc_alu, halu⟩ := sg_alu_dispatch_ok (sgUopBase u) hb22.1 hb22.2 op hbop
          rw [hpc_alu] at hd_pc
          have sta := sg_step_alu_op halu hd_pc; rw [hd_a0, hd_a1] at sta
          set ha := (hd.setReg .x10 (op.eval (g.getReg rs1) v)).setPC SG_PC_VM_WB
          obtain ⟨hf', kw, hkw, _, stw, hmf, hfk, hfm⟩ :=
            sg_step_vm_wb hrb (h := ha) hm rfl
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s0)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s1)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s2)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s4)
              (setReg_x10_setPC_getReg_eq _ _ _)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t3) hd_mem
          exact ⟨hf', kd + 2 + kw, kd + (sgBinOpCyc op + 1) + kw, by omega, by omega, (std.trans sta).trans stw, hmf,
            fun r hr => (hfk r hr).trans ((setReg_x10_setPC_getReg_ne _ _ _ (cbHostKeep_ne_x10 hr)).trans (hd_keep r hr)),
            fun a _ hnr => hfm a hnr⟩
        case imm.imm v v0 =>
          cases op <;> simp at hm_match
          obtain ⟨⟨⟨⟨⟨⟨hv0, hb0⟩, hu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
          subst hv0
          obtain ⟨hd, kd, hkd, _, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                  _, hd_a0, hd_a1, hd_t3, _, hd_keep, hd_mem⟩ :=
            sg_step_fetch_disp hrb (rs1 := .x0) (rs2 := .x0) hm hpc_idx hidx hu_at hrd hrs1 hrs2
          rw [hu, himm] at hd_a1; simp only [↓reduceIte] at hd_a1
          rw [getReg_x0_eq_zero] at hd_a0
          rw [hb0] at hd_pc
          have hd_pc' : hd.pc = SG_PV 129 := hd_pc.trans (by decide)
          have sta := sg_step_alu_op (op := .add) (cyc := 1) (by decide) hd_pc'
          rw [hd_a0, hd_a1] at sta
          have hv_eq : BinOp.eval .add 0#64 v = BinOp.eval .add v 0#64 := by
            simp only [BinOp.eval, BitVec.zero_add, BitVec.add_zero]
          rw [hv_eq] at sta
          set ha := (hd.setReg .x10 (BinOp.eval .add v 0#64)).setPC SG_PC_VM_WB
          obtain ⟨hf', kw, hkw, _, stw, hmf, hfk, hfm⟩ :=
            sg_step_vm_wb hrb (h := ha) hm rfl
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s0)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s1)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s2)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s4)
              (setReg_x10_setPC_getReg_eq _ _ _)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t3) hd_mem
          exact ⟨hf', kd + 2 + kw, kd + 2 + kw, by omega, by omega, (std.trans sta).trans stw, hmf,
            fun r hr => (hfk r hr).trans ((setReg_x10_setPC_getReg_ne _ _ _ (cbHostKeep_ne_x10 hr)).trans (hd_keep r hr)),
            fun a _ hnr => hfm a hnr⟩
      | load lk rd rs off =>
        simp only [sgUopMatchesMicro, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm_match
        obtain ⟨⟨⟨⟨⟨hblk, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
        simp only [Micro.exec] at hm_exec
        split at hm_exec; case isFalse => cases hm_exec
        rename_i hv
        simp only [Option.some.injEq] at hm_exec; subst hm_exec
        have hsafe_a : SafeWord (g.getReg rs + off) := classify_load_safe hcl hsafe
        have hbrng : 160 ≤ sgUopBase u ∧ sgUopBase u ≤ 196 := sgUopLoadKind_bounds hblk
        obtain ⟨hd, kd, hkd, _, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                hd_t2, _, hd_a1, hd_t3, _, hd_keep, hd_mem⟩ :=
          sg_step_fetch_disp hrb (rs2 := .x0) hm hpc_idx hidx hu_at hrd hrs1 hrs2
        rw [hnu] at hd_a1; simp only [Bool.false_eq_true, ↓reduceIte, getReg_x0_eq_zero] at hd_a1
        obtain ⟨hpc_ld, lcyc, hlcyc, hldrun⟩ := sg_load_dispatch_ok (sgUopBase u) hbrng.1 hbrng.2 lk hblk
        rw [hpc_ld] at hd_pc
        rw [himm] at hd_t2
        have hv_hd : accessValid (hd.getReg .x7) lk.width = true := by rw [hd_t2]; exact hv
        have stl := hldrun hd hd_pc hd_a1 hv_hd
        have hread_eq : lk.read hd (hd.getReg .x7) = lk.read g (g.getReg rs + off) := by
          rw [hd_t2]
          have heq1 : lk.read hd (g.getReg rs + off) = lk.read h (g.getReg rs + off) := by
            cases lk <;> simp only [LoadKind.read, MachineState.getWord32, MachineState.getHalfword, MachineState.getByte, hd_mem]
          exact heq1.trans (hm.read_eq lk hsafe_a)
        rw [hread_eq] at stl
        set hl := (hd.setReg .x10 (lk.read g (g.getReg rs + off))).setPC SG_PC_VM_WB
        obtain ⟨hf', kw, hkw, _, stw, hmf, hfk, hfm⟩ :=
          sg_step_vm_wb hrb (h := hl) hm rfl
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s0)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s1)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s2)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s4)
            (setReg_x10_setPC_getReg_eq _ _ _)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t3) hd_mem
        exact ⟨hf', kd + lcyc + kw, kd + lcyc + kw, by omega, by omega, (std.trans stl).trans stw, hmf,
          fun r hr => (hfk r hr).trans ((setReg_x10_setPC_getReg_ne _ _ _ (cbHostKeep_ne_x10 hr)).trans (hd_keep r hr)),
          fun a _ hnr => hfm a hnr⟩
      | store sk rs1 rs2 off =>
        simp only [sgUopMatchesMicro, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm_match
        obtain ⟨⟨⟨⟨⟨hbsk, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
        simp only [Micro.exec] at hm_exec
        split at hm_exec; case isFalse => cases hm_exec
        rename_i hv
        simp only [Option.some.injEq] at hm_exec; subst hm_exec
        have hsafe_a : SafeWord (g.getReg rs1 + off) := classify_store_safe hcl hsafe
        have hblt : 88 ≤ sgUopBase u ∧ sgUopBase u ≤ 92 := sgUopStoreKind_bounds hbsk
        obtain ⟨hd, kd, hkd, _, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                hd_t2, _, hd_a1, hd_t3, _, hd_keep, hd_mem⟩ :=
          sg_step_fetch_disp hrb (rd := .x0) hm hpc_idx hidx hu_at hrd hrs1 hrs2
        rw [hnu] at hd_a1; simp only [Bool.false_eq_true, ↓reduceIte] at hd_a1
        rw [himm] at hd_t2
        obtain ⟨hdisp, scyc, hscyc, hst_run⟩ := sg_store_dispatch_ok (sgUopBase u) hblt.1 hblt.2 sk hbsk
        have hd_pc' : hd.pc = SG_PV (105 + sgUopBase u / 4) := hd_pc.trans hdisp
        have hv_hd : accessValid (hd.getReg .x7) sk.width = true := by rw [hd_t2]; exact hv
        obtain ⟨hf', st_s, hf_pc, hf_reg, hf_mem⟩ := hst_run hd hd_pc' (by simpa [sgSlot] using hd_t3) hv_hd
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
        refine ⟨hf', kd + scyc, kd + scyc, by omega, by omega, std.trans st_s, ?_,
          fun r hr => (hf_reg r (cbHostKeep_ne_x10 hr)).trans (hd_keep r hr),
          fun a hns _ => by
            have hne : a ≠ alignToDword (g.getReg rs1 + off) := fun h =>
              hns (h ▸ safeWord_alignToDword hsafe_a)
            rw [hwrite_ne' a hne, hd_mem]⟩
        exact {
          pcH := hf_pc
          s0H := (hf_reg .x8 (by decide)).trans hd_s0
          s1H := (hf_reg .x9 (by decide)).trans hd_s1
          s2H := (hf_reg .x18 (by decide)).trans hd_s2
          s4H := (hf_reg .x20 (by decide)).trans hd_s4
          uopsH := fun idx' u' hi' hu' => by
            rw [hwrite_ne' _ (sg_safe_align_ne_uop _ hsafe_a idx' hi'), hd_mem]; exact hm.uopsH idx' u' hi' hu'
          regsH := fun r => by
            rw [hwrite_ne' _ (sg_reg_align_ne_safe_at hrb _ (safeWord_alignToDword hsafe_a) r).symm,
              hd_mem, MachineState.getReg_setPC, hg_reg_sk]; exact hm.regsH r
          memH := fun a ha => (hwrite_eq a ha).trans (MachineState.getMem_setPC).symm
          cbZeroH := by
            rw [hwrite_ne' _ (sg_safe_align_ne_cbZero _ hsafe_a), hd_mem]; exact hm.cbZeroH }
      | branch op rs1 rs2 off =>
        simp only [sgUopMatchesMicro, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm_match
        obtain ⟨⟨⟨⟨⟨hbop, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
        simp only [Micro.exec, Option.some.injEq] at hm_exec; subst hm_exec
        have hbrng : 104 ≤ sgUopBase u ∧ sgUopBase u ≤ 148 := sgUopCmpOp_bounds hbop
        obtain ⟨hd, kd, hkd, _, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                _, hd_a0, hd_a1, hd_t3, hd_t6, hd_keep, hd_mem⟩ :=
          sg_step_fetch_disp hrb (rd := .x0) hm hpc_idx hidx hu_at hrd hrs1 hrs2
        rw [hnu] at hd_a1; simp only [Bool.false_eq_true, ↓reduceIte] at hd_a1
        obtain ⟨hpc_br, hbrok⟩ := sg_branch_dispatch_ok (sgUopBase u) hbrng.1 hbrng.2 op hbop
        rw [hpc_br] at hd_pc
        obtain ⟨nb, hb', hnb, hnb_t, hnb_f, stb⟩ := hbrok hd hd_pc (by simpa [sgSlot] using hd_t3)
        rw [hd_a0, hd_a1] at hnb_t hnb_f
        by_cases hcond : op.eval (g.getReg rs1) (g.getReg rs2) = true
        · obtain ⟨hnb1, hhb'⟩ := hnb_t hcond
          subst hhb'
          rw [if_pos hcond]
          rw [himm] at hd_t6
          obtain ⟨hf', kw, hkw, hkw0, stt, hmf, hfk, hfm⟩ :=
            sg_step_vm_br_taken hrb (h := hd.setPC SG_PC_VM_BR_TAKEN) (rd := .x0) (val := g.getReg rs1) hm rfl
              hd_s0 hd_s1 hd_s2 hd_s4 hd_a0 hd_t3 hd_t6 hd_mem
          have hkw2 := hkw0 rfl
          have hg_set0 : (g.setReg .x0 (g.getReg rs1)).setPC (g.pc + off) = g.setPC (g.pc + off) := by
            simp [MachineState.setReg]
          rw [hg_set0] at hmf
          exact ⟨hf', kd + nb + kw, kd + nb + kw, by omega, by omega, (std.trans stb).trans stt, hmf,
            fun r hr => (hfk r hr).trans (hd_keep r hr), fun a _ hnr => hfm a hnr⟩
        · have hfalse : op.eval (g.getReg rs1) (g.getReg rs2) = false := by cases h' : op.eval _ _ <;> simp_all
          obtain ⟨hb_pc, hb_reg, hb_mem⟩ := hnb_f hfalse
          rw [if_neg hcond]
          refine ⟨hb', kd + nb, kd + nb, by omega, by omega, std.trans stb, ?_,
            fun r hr => (hb_reg r (cbHostKeep_ne_x10 hr)).trans (hd_keep r hr),
            fun a _ _ => (hb_mem a).trans (hd_mem a)⟩
          exact {
            pcH := hb_pc
            s0H := (hb_reg .x8 (by decide)).trans hd_s0
            s1H := (hb_reg .x9 (by decide)).trans hd_s1
            s2H := (hb_reg .x18 (by decide)).trans hd_s2
            s4H := (hb_reg .x20 (by decide)).trans hd_s4
            uopsH := fun j u' hj hu' => (hb_mem _).trans ((hd_mem _).trans (hm.uopsH j u' hj hu'))
            regsH := fun r => (hb_mem _).trans ((hd_mem _).trans (hm.regsH r))
            memH := fun a ha => (hb_mem a).trans ((hd_mem a).trans (hm.memH a ha))
            cbZeroH := (hb_mem _).trans ((hd_mem _).trans hm.cbZeroH) }
      | jal rd off =>
        simp only [sgUopMatchesMicro, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm_match
        simp only [Micro.exec, Option.some.injEq] at hm_exec; subst hm_exec
        rcases hm_match with ⟨⟨⟨⟨⟨hb50, huse⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ | ⟨⟨⟨⟨⟨⟨hrd0, hb36⟩, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩
        · obtain ⟨hd, kd, hkd, hkdi, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                  _, _, _, hd_t3, hd_t6, hd_keep, hd_mem⟩ :=
            sg_step_fetch_disp hrb (rs1 := .x0) (rs2 := .x0) hm hpc_idx hidx hu_at hrd hrs1 hrs2
          have hkd14 : kd ≤ 14 := hkdi huse
          rw [hb50] at hd_pc
          have hd_pc' : hd.pc = SG_PV 105 := hd_pc.trans (by decide)
          have stj := sgVmBlk b_sg_h_jal (by decide) hd hd_pc' trivial
          set hj := b_sg_h_jal.res.toState hd
          have hgpc4_lt : (g.pc + 4#64).toNat < 2 ^ 63 := by
            have : g.pc.toNat < 0x1000 + 4 * 4341 := by omega
            rw [BitVec.toNat_add]; simp; omega
          have hj_a0 : hj.getReg .x10 = g.pc + 4#64 := by
            change ((hd.getReg .x18 - hd.getReg .x8) >>> ((1#64 : Word).toNat % 64)) = g.pc + 4#64
            rw [hd_s2, hd_s0, show ((1#64 : Word).toNat % 64) = 1 from rfl]
            exact uop_ptr_sub_shr1 (g.pc + 4#64) hgpc4_lt
          have hgpc_pv : SG_PV idx = g.pc := by
            apply BitVec.eq_of_toNat_eq
            simp only [SG_PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have st_add := sgVmBlk b_sg_br_add (by decide) hj rfl trivial
          set hja := b_sg_br_add.res.toState hj
          have hja_s2 : hja.getReg .x18 = 0xfce000#64 + ((g.pc + off) <<< 1) := by
            change 0xfd4000#64 + hd.getReg .x31 = _
            rw [hd_t6, himm, hgpc_pv]
            rw [BitVec.sub_eq_add_neg, BitVec.add_comm ((g.pc + off) <<< 1), ← BitVec.add_assoc]
            rw [show (0xfd4000#64 : Word) + -(0x6000#64 : Word) = 0xfce000#64 from by decide]
          obtain ⟨hf', kw, hkw, _, stw, hmf, hfk, hfm⟩ :=
            sg_step_vm_wb hrb (h := hja) hm rfl hd_s0 hd_s1 hja_s2 hd_s4 hj_a0 hd_t3 hd_mem
          exact ⟨hf', kd + 3 + 1 + kw, kd + 3 + 1 + kw, by omega, by omega, ((std.trans stj).trans st_add).trans stw, hmf,
            fun r hr => (hfk r hr).trans ((by cases r <;> first | rfl | (simp [cbHostKeep] at hr) : hja.getReg r = hd.getReg r).trans (hd_keep r hr)),
            fun a _ hnr => hfm a hnr⟩
        · subst hrd0
          obtain ⟨hd, kd, hkd, _, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                  _, hd_a0, hd_a1, hd_t3, hd_t6, hd_keep, hd_mem⟩ :=
            sg_step_fetch_disp hrb (rd := .x0) (rs1 := .x0) (rs2 := .x0) hm hpc_idx hidx hu_at hrd hrs1 hrs2
          rw [hnu] at hd_a1; simp only [Bool.false_eq_true, ↓reduceIte] at hd_a1
          rw [hb36] at hd_pc
          obtain ⟨hpc_br, hbrok⟩ := sg_branch_dispatch_ok 108 (by decide) (by decide) .eq rfl
          rw [hpc_br] at hd_pc
          obtain ⟨nb, hb', hnb, hnb_t, _, stb⟩ := hbrok hd hd_pc (by simpa [sgSlot] using hd_t3)
          have hcond : CmpOp.eval .eq (hd.getReg .x10) (hd.getReg .x11) = true := by
            rw [hd_a0, hd_a1]; simp [CmpOp.eval]
          obtain ⟨hnb1, hhb'⟩ := hnb_t hcond
          subst hhb'
          rw [himm] at hd_t6
          obtain ⟨hf', kw, hkw, hkw0, stt, hmf, hfk, hfm⟩ :=
            sg_step_vm_br_taken hrb (h := hd.setPC SG_PC_VM_BR_TAKEN) (rd := .x0) (val := g.getReg .x0) hm rfl
              hd_s0 hd_s1 hd_s2 hd_s4 hd_a0 hd_t3 hd_t6 hd_mem
          have hkw2 := hkw0 rfl
          have hg_set0 : (g.setReg .x0 (g.pc + 4#64)).setPC (g.pc + off) = (g.setReg .x0 (g.getReg .x0)).setPC (g.pc + off) := by
            simp [MachineState.setReg]
          rw [← hg_set0] at hmf
          exact ⟨hf', kd + nb + kw, kd + nb + kw, by omega, by omega, (std.trans stb).trans stt, hmf,
            fun r hr => (hfk r hr).trans (hd_keep r hr), fun a _ hnr => hfm a hnr⟩
      | jalr rd rs off =>
        simp only [sgUopMatchesMicro, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm_match
        obtain ⟨⟨⟨⟨⟨⟨hb53, hnu⟩, hrd0⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
        subst hrd0
        simp only [Micro.exec, Option.some.injEq] at hm_exec; subst hm_exec
        obtain ⟨hd, kd, hkd, _, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                hd_t2, _, _, _, _, hd_keep, hd_mem⟩ :=
          sg_step_fetch_disp hrb (rd := .x0) (rs2 := .x0) hm hpc_idx hidx hu_at hrd hrs1 hrs2
        rw [hb53] at hd_pc
        have hd_pc' : hd.pc = SG_PV 164 := hd_pc.trans (by decide)
        have stj := sgVmBlk b_sg_h_jalr (by decide) hd hd_pc' trivial
        set hj := b_sg_h_jalr.res.toState hd
        have hj_s2 : hj.getReg .x18 = 0xfce000#64 + (((g.getReg rs + off) &&& ~~~1#64) <<< 1) := by
          change hd.getReg .x8 + ((hd.getReg .x7 &&& 0xfffffffffffffffe#64) <<< ((1#64 : Word).toNat % 64)) = _
          rw [hd_s0, hd_t2, himm]; rfl
        have hg_set0 : (g.setReg .x0 (g.pc + 4)).setPC ((g.getReg rs + off) &&& ~~~1#64) =
            g.setPC ((g.getReg rs + off) &&& ~~~1#64) := by simp [MachineState.setReg]
        rw [hg_set0]
        refine ⟨hj, kd + 4, kd + 4, by omega, by omega, std.trans stj, ?_,
          fun r hr => (by cases r <;> first | rfl | (simp [cbHostKeep] at hr) : hj.getReg r = hd.getReg r).trans (hd_keep r hr),
          fun a _ _ => hd_mem a⟩
        exact {
          pcH := rfl, s0H := hd_s0, s1H := hd_s1, s2H := hj_s2, s4H := hd_s4
          uopsH := fun j u' hj' hu' => (hd_mem _).trans (hm.uopsH j u' hj' hu')
          regsH := fun r => (hd_mem _).trans (hm.regsH r)
          memH := fun a ha => (hd_mem a).trans (hm.memH a ha)
          cbZeroH := (hd_mem _).trans hm.cbZeroH }


theorem emu_sg_ordinary_step_at {rb : Word} {h g g' : MachineState} {i : Instruction}
    (hrb : validRegBase rb)
    (hm : SgHostMatchesAt rb h g)
    (hf : fetch sgGuestImage g = some i)
    (hs : ordinaryStep g i = some g')
    (hsafe : SafeInstr g i)
    (hcold : ∃ u, sgUopsOpt[(g.pc.toNat - 0x1000) / 4]? = some (some u) ∧
      sgHotTarget ((g.pc.toNat - 0x1000) / 4) = none)
    (hnostub : sgNotStub ((g.pc.toNat - 0x1000) / 4)) :
    ∃ h' k c, k ≤ 21 ∧ c ≤ 20 + instructionCycles i ∧ Steps emuSignImage h k c h' ∧
      SgHostMatchesAt rb h' g' ∧
      (∀ r ∈ cbHostKeep, h'.getReg r = h.getReg r) ∧
      (∀ a : Word, ¬SafeWord a → (∀ r : Reg, a ≠ rb + BitVec.ofNat 64 (8 * sgSlot r)) →
        h'.getMem a = h.getMem a) := by
  unfold fetch at hf
  by_cases hgpc : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0
  case neg => simp [hgpc] at hf
  simp only [hgpc, and_self, ↓reduceIte] at hf
  set idx := (g.pc.toNat - 0x1000) / 4
  cases hget : sgGuestImage.code[idx]? with
  | none => rw [hget] at hf; cases hf
  | some w =>
    rw [hget] at hf
    have hidx : idx < 4341 := by
      have hlt := (List.getElem?_eq_some_iff.mp hget).1
      simpa [sgGuestImage, sgGuestCode_len] using hlt
    have hw_eq : sgGuestCode[idx]'(by rw [sgGuestCode_len]; exact hidx) = w :=
      (List.getElem?_eq_some_iff.mp hget).2
    have hstub : sgStubWord idx w = w := by
      simp [sgStubWord, hnostub.1, hnostub.2.1, hnostub.2.2.1, hnostub.2.2.2.1, hnostub.2.2.2.2]
    refine emu_sg_word_step_at hrb hm hgpc rfl hidx ?_ hs hsafe hcold
    rw [hw_eq, hstub]; exact hf

theorem emu_sg_ordinary_step {h g g' : MachineState} {i : Instruction}
    (hm : SgHostMatches h g)
    (hf : fetch sgGuestImage g = some i)
    (hs : ordinaryStep g i = some g')
    (hsafe : SafeInstr g i)
    (hcold : ∃ u, sgUopsOpt[(g.pc.toNat - 0x1000) / 4]? = some (some u) ∧
      sgHotTarget ((g.pc.toNat - 0x1000) / 4) = none)
    (hnostub : sgNotStub ((g.pc.toNat - 0x1000) / 4)) :
    ∃ h' k c, k ≤ 21 ∧ c ≤ 24 ∧ Steps emuSignImage h k c h' ∧
      SgHostMatches h' g' := by
  obtain ⟨h', k, c, hk, hc, st, hm', _, _⟩ :=
    emu_sg_ordinary_step_at (Or.inl rfl) hm hf hs hsafe hcold hnostub
  have hcle := sg_instructionCycles_le4 i
  exact ⟨h', k, c, by omega, by omega, st, hm'⟩

/-- Reaching the host `ecall` instruction from `SG_PC_VM_FETCH` when the cold guest is at `ECALL` (at any `rb`). -/
theorem emu_sg_ecall_pre_at {rb : Word} {h g : MachineState}
    (hrb : validRegBase rb)
    (hm : SgHostMatchesAt rb h g)
    (hf : fetch sgGuestImage g = some (.base .ECALL))
    (hcold : ∃ u, sgUopsOpt[(g.pc.toNat - 0x1000) / 4]? = some (some u) ∧
      sgHotTarget ((g.pc.toNat - 0x1000) / 4) = none)
    (hnostub : sgNotStub ((g.pc.toNat - 0x1000) / 4)) :
    ∃ h' k, k ≤ 22 ∧ Steps emuSignImage h k k h' ∧
      fetch emuSignImage h' = some (.base .ECALL) ∧
      h'.pc = SG_PV 174 ∧
      h'.getReg .x8  = 0xfce000#64 ∧
      h'.getReg .x9  = rb ∧
      h'.getReg .x18 = 0xfce000#64 + ((g.pc + 4#64) <<< 1) ∧
      h'.getReg .x20 = SG_PC_S4_BASE ∧
      h'.getReg .x5  = g.getReg .x5 ∧
      h'.getReg .x10 = g.getReg .x10 ∧
      h'.getReg .x11 = g.getReg .x11 ∧
      h'.getReg .x12 = g.getReg .x12 ∧
      (∀ r ∈ cbHostKeep, h'.getReg r = h.getReg r) ∧
      (∀ a, h'.getMem a = h.getMem a) := by
  unfold fetch at hf
  by_cases hgpc : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0
  case neg => simp [hgpc] at hf
  simp only [hgpc, and_self, ↓reduceIte] at hf
  set idx := (g.pc.toNat - 0x1000) / 4
  cases hget : sgGuestImage.code[idx]? with
  | none => rw [hget] at hf; cases hf
  | some w =>
    rw [hget] at hf
    have hidx : idx < 4341 := by
      have hlt := (List.getElem?_eq_some_iff.mp hget).1
      simpa [sgGuestImage, sgGuestCode_len] using hlt
    have hw_eq : sgGuestCode[idx]'(by rw [sgGuestCode_len]; exact hidx) = w := (List.getElem?_eq_some_iff.mp hget).2
    obtain ⟨u, hu_at, hnot_hot⟩ := hcold
    have hok := sgSlotOk_at idx hidx
    have hu_eq : sgUopsOpt[idx]'(by rw [sgUopsOpt_len]; exact hidx) = some u := (List.getElem?_eq_some_iff.mp hu_at).2
    rw [hu_eq, hw_eq] at hok
    unfold sgSlotOk at hok; rw [hnot_hot] at hok
    have hstub : sgStubWord idx w = w := by
      simp [sgStubWord, hnostub.1, hnostub.2.1, hnostub.2.2.1, hnostub.2.2.2.1, hnostub.2.2.2.2]
    rw [hstub] at hok; dsimp only at hf; unfold sgUopOk at hok; rw [hf] at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨hop, hrd⟩, hrs1⟩, hrs2⟩, himm0⟩ := hok
    have hbase : sgUopBase u = 252 := by unfold sgUopBase; rw [hop]; decide
    obtain ⟨hd, kd, hkd, _, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
            _, _, _, _, hd_t6, hd_keep, hd_mem⟩ :=
      sg_step_fetch_disp hrb (rd := .x0) (rs1 := .x0) (rs2 := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
    rw [hbase] at hd_pc
    have hd_pc' : hd.pc = SG_PV 168 := hd_pc.trans (by decide)
    have hobl1 : b_sg_h_ecall_head.res.obligs hd := by
      simp only [Result.obligs, b_sg_h_ecall_head.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hd_s1]
      exact ⟨sg_reg_ptr_valid_at hrb .x12, sg_reg_ptr_valid_at hrb .x11, sg_reg_ptr_valid_at hrb .x10, sg_reg_ptr_valid_at hrb .x2⟩
    have ste1 := sgVmBlk b_sg_h_ecall_head (by decide) hd hd_pc' hobl1
    set he1 := b_sg_h_ecall_head.res.toState hd
    have he1_pc : he1.pc = SG_PV 173 := by
      simp only [he1, Result.toState_pc, b_sg_h_ecall_head.res, E.eval, CmpOp.eval, hd_t6, himm0]; decide
    have he1_s1 : he1.getReg .x9 = rb := hd_s1
    have hobl2 : b_sg_h_ecall_t0.res.obligs he1 := by
      simp only [Result.obligs, b_sg_h_ecall_t0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, he1_s1]
      exact sg_reg_ptr_valid_at hrb .x5
    have ste2 := sgVmBlk b_sg_h_ecall_t0 (by decide) he1 he1_pc hobl2
    set he := b_sg_h_ecall_t0.res.toState he1
    have hfe : fetch emuSignImage he = some (.base .ECALL) := by
      rw [sgVm_fetch_word 174 0x00000073#32 (by decide) he rfl]; rfl
    refine ⟨he, kd + 5 + 1, by omega, (std.trans ste1).trans ste2, hfe, rfl,
      hd_s0, hd_s1, hd_s2, hd_s4, ?_, ?_, ?_, ?_,
      fun r hr => (by cases r <;> first | rfl | (simp [cbHostKeep] at hr) : he.getReg r = hd.getReg r).trans (hd_keep r hr),
      hd_mem⟩
    · change hd.getMem (hd.getReg .x9 + 8#64) = _; rw [hd_s1, hd_mem]; exact hm.regsH .x5
    · change hd.getMem (hd.getReg .x9 + 32#64) = _; rw [hd_s1, hd_mem]; exact hm.regsH .x10
    · change hd.getMem (hd.getReg .x9 + 40#64) = _; rw [hd_s1, hd_mem]; exact hm.regsH .x11
    · change hd.getMem (hd.getReg .x9 + 48#64) = _; rw [hd_s1, hd_mem]; exact hm.regsH .x12

theorem emu_sg_ecall_pre {h g : MachineState}
    (hm : SgHostMatches h g)
    (hf : fetch sgGuestImage g = some (.base .ECALL))
    (hcold : ∃ u, sgUopsOpt[(g.pc.toNat - 0x1000) / 4]? = some (some u) ∧
      sgHotTarget ((g.pc.toNat - 0x1000) / 4) = none)
    (hnostub : sgNotStub ((g.pc.toNat - 0x1000) / 4)) :
    ∃ h' k, k ≤ 22 ∧ Steps emuSignImage h k k h' ∧
      fetch emuSignImage h' = some (.base .ECALL) ∧
      h'.pc = SG_PV 174 ∧
      h'.getReg .x8  = 0xfce000#64 ∧
      h'.getReg .x9  = SG_VM_REGS ∧
      h'.getReg .x18 = 0xfce000#64 + ((g.pc + 4#64) <<< 1) ∧
      h'.getReg .x20 = SG_PC_S4_BASE ∧
      h'.getReg .x5  = g.getReg .x5 ∧
      h'.getReg .x10 = g.getReg .x10 ∧
      h'.getReg .x11 = g.getReg .x11 ∧
      h'.getReg .x12 = g.getReg .x12 ∧
      (∀ a, h'.getMem a = h.getMem a) := by
  obtain ⟨h', k, hk, st, hfe, h1, h2, h3, h4, h5, h6, h7, h8, h9, _, hmem⟩ :=
    emu_sg_ecall_pre_at (Or.inl rfl) hm hf hcold hnostub
  exact ⟨h', k, hk, st, hfe, h1, h2, h3, h4, h5, h6, h7, h8, h9, hmem⟩

/-- Complete `HASH` ecall simulation across `writeHash` + `j vm_fetch` (at any `rb`). -/
theorem emu_sg_hash_post_at {rb : Word} {h h0 g : MachineState} (ans : BitVec 256)
    (hrb : validRegBase rb)
    (hm : SgHostMatchesAt rb h0 g)
    (hpc : h.pc = SG_PV 174)
    (hs0 : h.getReg .x8  = 0xfce000#64)
    (hs1 : h.getReg .x9  = rb)
    (hs2 : h.getReg .x18 = 0xfce000#64 + ((g.pc + 4#64) <<< 1))
    (hs4 : h.getReg .x20 = SG_PC_S4_BASE)
    (h12 : h.getReg .x12 = g.getReg .x12)
    (hkeep : ∀ r ∈ cbHostKeep, h.getReg r = h0.getReg r)
    (hmem : ∀ a, h.getMem a = h0.getMem a)
    (hv : hashArgumentsValid g = true)
    (hsafe : SafeHash g) :
    ∃ h', Steps emuSignImage (writeHash h ans) 1 1 h' ∧
      SgHostMatchesAt rb h' (writeHash g ans) ∧
      (∀ r ∈ cbHostKeep, h'.getReg r = h0.getReg r) ∧
      (∀ a : Word, ¬SafeWord a → h'.getMem a = h0.getMem a) := by
  have hpc' : (writeHash h ans).pc = SG_PV 175 := by
    change h.pc + 4#64 = SG_PV 175; rw [hpc]; decide
  have stj := sgVmBlk b_sg_h_ecall_j (by decide) (writeHash h ans) hpc' trivial
  set h' := b_sg_h_ecall_j.res.toState (writeHash h ans)
  have hdst_rng : (g.getReg .x12).toNat + 32 ≤ MEMORY_BYTES := by
    unfold hashArgumentsValid rangeValid at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.2
  have hdst_safe : ∀ j < 4, SafeWord (g.getReg .x12 + BitVec.ofNat 64 (8 * j)) := by
    intro j hj; unfold SafeWord
    have hadd : (g.getReg .x12 + BitVec.ofNat 64 (8 * j)).toNat = (g.getReg .x12).toNat + 8 * j := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      simp only [MEMORY_BYTES] at hdst_rng; omega
    rw [hadd]
    rcases hsafe.2 with hlo | hhi
    · left; omega
    · right; omega
  have hwrite_ne : ∀ a : Word, (∀ j < 4, a ≠ g.getReg .x12 + BitVec.ofNat 64 (8 * j)) →
      (writeHash h ans).getMem a = h0.getMem a := by
    intro a hne; unfold writeHash; rw [MachineState.getMem_setPC, h12]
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
    intro a ha; unfold writeHash; rw [MachineState.getMem_setPC, MachineState.getMem_setPC, h12]
    have hgo : ∀ (s1 s2 : MachineState) (base : Word) (ws : List Word),
        s1.getMem a = s2.getMem a →
        (s1.writeWords base ws).getMem a = (s2.writeWords base ws).getMem a := by
      intro s1 s2 base ws
      induction ws generalizing s1 s2 base with
      | nil => intro heq; exact heq
      | cons w ws ih =>
        intro heq; simp only [MachineState.writeWords]; apply ih
        by_cases hhit : a = base
        · subst hhit; simp [MachineState.setMem, MachineState.getMem]
        · rw [setMem_getMem_ne _ _ hhit, setMem_getMem_ne _ _ hhit, heq]
    exact hgo h g (g.getReg .x12) _ ((hmem a).trans (hm.memH a ha))
  have h'_mem : ∀ a, h'.getMem a = (writeHash h ans).getMem a := fun _ => rfl
  refine ⟨h', stj, ?_,
    fun r hr => (by simp only [h', Result.toState_getReg, b_sg_h_ecall_j.res, RegFile.get, writeHash_getReg]; cases r <;> rfl : h'.getReg r = h.getReg r).trans (hkeep r hr),
    fun a hns => (h'_mem a).trans (hwrite_ne a (fun j hj heq => hns (heq ▸ hdst_safe j hj)))⟩
  exact {
    pcH := rfl, s0H := hs0, s1H := hs1, s2H := hs2, s4H := hs4
    uopsH := fun idx u hi hu => by
      rw [h'_mem, hwrite_ne _ (fun j hj heq =>
        sg_safe_align_ne_uop _ (hdst_safe j hj) idx hi (by rw [← sg_uop_ptr_align idx hi]; exact congrArg alignToDword heq))]
      exact hm.uopsH idx u hi hu
    regsH := fun r => by
      rw [h'_mem, hwrite_ne _ (fun j hj heq =>
        sg_reg_align_ne_safe_at hrb _ (hdst_safe j hj) r heq.symm), writeHash_getReg]
      exact hm.regsH r
    memH := fun a ha => (h'_mem a).trans (hwrite_eq a ha)
    cbZeroH := by
      rw [h'_mem, hwrite_ne _ (fun j hj heq =>
        sg_safe_align_ne_cbZero _ (hdst_safe j hj) (by
          rw [show SG_CB_REGS = alignToDword SG_CB_REGS from by decide]
          exact congrArg alignToDword heq))]
      exact hm.cbZeroH }

theorem emu_sg_hash_post {h h0 g : MachineState} (ans : BitVec 256)
    (hm : SgHostMatches h0 g)
    (hpc : h.pc = SG_PV 174)
    (hs0 : h.getReg .x8  = 0xfce000#64)
    (hs1 : h.getReg .x9  = SG_VM_REGS)
    (hs2 : h.getReg .x18 = 0xfce000#64 + ((g.pc + 4#64) <<< 1))
    (hs4 : h.getReg .x20 = SG_PC_S4_BASE)
    (h12 : h.getReg .x12 = g.getReg .x12)
    (hmem : ∀ a, h.getMem a = h0.getMem a)
    (hv : hashArgumentsValid g = true)
    (hsafe : SafeHash g) :
    ∃ h', Steps emuSignImage (writeHash h ans) 1 1 h' ∧
      SgHostMatches h' (writeHash g ans) := by
  have hpc' : (writeHash h ans).pc = SG_PV 175 := by
    change h.pc + 4#64 = SG_PV 175; rw [hpc]; decide
  have stj := sgVmBlk b_sg_h_ecall_j (by decide) (writeHash h ans) hpc' trivial
  set h' := b_sg_h_ecall_j.res.toState (writeHash h ans)
  have hdst_rng : (g.getReg .x12).toNat + 32 ≤ MEMORY_BYTES := by
    unfold hashArgumentsValid rangeValid at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.2
  have hdst_safe : ∀ j < 4, SafeWord (g.getReg .x12 + BitVec.ofNat 64 (8 * j)) := by
    intro j hj; unfold SafeWord
    have hadd : (g.getReg .x12 + BitVec.ofNat 64 (8 * j)).toNat = (g.getReg .x12).toNat + 8 * j := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      simp only [MEMORY_BYTES] at hdst_rng; omega
    rw [hadd]
    rcases hsafe.2 with hlo | hhi
    · left; omega
    · right; omega
  have hwrite_ne : ∀ a : Word, (∀ j < 4, a ≠ g.getReg .x12 + BitVec.ofNat 64 (8 * j)) →
      (writeHash h ans).getMem a = h0.getMem a := by
    intro a hne; unfold writeHash; rw [MachineState.getMem_setPC, h12]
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
    intro a ha; unfold writeHash; rw [MachineState.getMem_setPC, MachineState.getMem_setPC, h12]
    have hgo : ∀ (s1 s2 : MachineState) (base : Word) (ws : List Word),
        s1.getMem a = s2.getMem a →
        (s1.writeWords base ws).getMem a = (s2.writeWords base ws).getMem a := by
      intro s1 s2 base ws
      induction ws generalizing s1 s2 base with
      | nil => intro heq; exact heq
      | cons w ws ih =>
        intro heq; simp only [MachineState.writeWords]; apply ih
        by_cases hhit : a = base
        · subst hhit; simp [MachineState.setMem, MachineState.getMem]
        · rw [setMem_getMem_ne _ _ hhit, setMem_getMem_ne _ _ hhit, heq]
    exact hgo h g (g.getReg .x12) _ ((hmem a).trans (hm.memH a ha))
  have h'_mem : ∀ a, h'.getMem a = (writeHash h ans).getMem a := fun _ => rfl
  refine ⟨h', stj, ?_⟩
  exact {
    pcH := rfl, s0H := hs0, s1H := hs1, s2H := hs2, s4H := hs4
    uopsH := fun idx u hi hu => by
      rw [h'_mem, hwrite_ne _ (fun j hj heq =>
        sg_safe_align_ne_uop _ (hdst_safe j hj) idx hi (by rw [← sg_uop_ptr_align idx hi]; exact congrArg alignToDword heq))]
      exact hm.uopsH idx u hi hu
    regsH := fun r => by
      rw [h'_mem, hwrite_ne _ (fun j hj heq =>
        sg_reg_align_ne_safe _ (hdst_safe j hj) r heq.symm), writeHash_getReg]
      exact hm.regsH r
    memH := fun a ha => (h'_mem a).trans (hwrite_eq a ha)
    cbZeroH := by
      rw [h'_mem, hwrite_ne _ (fun j hj heq =>
        sg_safe_align_ne_cbZero _ (hdst_safe j hj) (by
          rw [show SG_CB_REGS = alignToDword SG_CB_REGS from by decide]
          exact congrArg alignToDword heq))]
      exact hm.cbZeroH }

theorem emu_sg_hash_input_eq_at {rb : Word} {h h0 g : MachineState}
    (hm : SgHostMatchesAt rb h0 g)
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
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.1.1.2
  have hdiv : 64 * ((g.getReg .x11).toNat / 64 - 1 + 1) = (g.getReg .x11).toNat := by
    unfold hashArgumentsValid at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv; omega
  have hrb : readBuffer h (g.getReg .x10).toNat (64 * ((g.getReg .x11).toNat / 64 - 1 + 1)) =
      readBuffer g (g.getReg .x10).toNat (64 * ((g.getReg .x11).toNat / 64 - 1 + 1)) := by
    have h1 : readBuffer h (g.getReg .x10).toNat (64 * ((g.getReg .x11).toNat / 64 - 1 + 1)) =
        readBuffer h0 (g.getReg .x10).toNat (64 * ((g.getReg .x11).toNat / 64 - 1 + 1)) := by
      unfold readBuffer; congr 1; apply Finset.sum_congr rfl
      intro i _; simp only [MachineState.getByte, hmem]
    rw [h1]; apply hm.readBuffer_eq; rw [hdiv]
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

theorem emu_sg_hash_input_eq {h h0 g : MachineState}
    (hm : SgHostMatches h0 g)
    (h10 : h.getReg .x10 = g.getReg .x10)
    (h11 : h.getReg .x11 = g.getReg .x11)
    (h12 : h.getReg .x12 = g.getReg .x12)
    (hmem : ∀ a, h.getMem a = h0.getMem a)
    (hv : hashArgumentsValid g = true)
    (hsafe : SafeHash g) :
    hashArgumentsValid h = true ∧ hashInput h = hashInput g :=
  emu_sg_hash_input_eq_at hm h10 h11 h12 hmem hv hsafe

/-! ### 1-Way Native-Call Bridge (`SG_PV 195 .. SG_PV 216`) -/

/-- Registers loaded into hardware on entry to a native hot routine. -/
def natEntryRegs : List Reg :=
  [.x2, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

/-- Registers written back from hardware to guest `SG_VM_REGS` on return from a native hot routine. -/
def natExitClob : List Reg :=
  [.x10, .x11, .x12, .x13, .x17]

/-- Entering a native hot routine from `SG_PC_VM_FETCH` for register bank `rb ∈ {SG_VM_REGS, SG_CB_REGS}`. -/
theorem emu_sg_nat_enter_at {rb : Word} {h g : MachineState} {idx : Nat} {npc : Word}
    (hrb : validRegBase rb)
    (hm : SgHostMatchesAt rb h g)
    (hpc_idx : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0 ∧ (g.pc.toNat - 0x1000) / 4 = idx)
    (hidx : idx < 4341)
    (hhot : sgHotTarget idx = some npc)
    (hnpc_al : npc &&& ~~~1#64 = npc) :
    ∃ h_nat k, k ≤ 31 ∧ Steps emuSignImage h k k h_nat ∧
      h_nat.pc = npc ∧
      h_nat.getReg .x1  = SG_PC_NAT_RET ∧
      h_nat.getReg .x8  = 0xfce000#64 ∧
      h_nat.getReg .x9  = rb ∧
      h_nat.getReg .x18 = 0xfce000#64 + ((g.pc + 4#64) <<< 1) ∧
      h_nat.getReg .x20 = SG_PC_S4_BASE ∧
      (∀ r ∈ natEntryRegs, h_nat.getReg r = g.getReg r) ∧
      (∀ r ∈ cbHostKeep, h_nat.getReg r = h.getReg r) ∧
      (∀ a, h_nat.getMem a = h.getMem a) := by
  have hok := sgSlotOk_at idx hidx
  cases hu_at : sgUopsOpt[idx]? with
  | none =>
    have := List.getElem?_eq_none_iff.mp hu_at
    rw [sgUopsOpt_len] at this; omega
  | some ou =>
    have hu_eq : sgUopsOpt[idx]'(by rw [sgUopsOpt_len]; exact hidx) = ou := (List.getElem?_eq_some_iff.mp hu_at).2
    rw [hu_eq] at hok
    unfold sgSlotOk at hok; rw [hhot] at hok
    cases ou with
    | none => simp at hok
    | some u =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hok
      obtain ⟨⟨⟨⟨⟨hop, hrd⟩, hrs1⟩, hrs2⟩, hnpc⟩, himm_ne⟩ := hok
      have hbase : sgUopBase u = 252 := by unfold sgUopBase; rw [hop]; decide
      obtain ⟨hd, kd, hkd, _, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
              _, _, _, _, hd_t6, hd_keep, hd_mem⟩ :=
        sg_step_fetch_disp hrb (rd := .x0) (rs1 := .x0) (rs2 := .x0) hm hpc_idx hidx hu_at hrd hrs1 hrs2
      rw [hbase] at hd_pc
      have hd_pc' : hd.pc = SG_PV 168 := hd_pc.trans (by decide)
      have hobl1 : b_sg_h_ecall_head.res.obligs hd := by
        simp only [Result.obligs, b_sg_h_ecall_head.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hd_s1]
        exact ⟨sg_reg_ptr_valid_at hrb .x12, sg_reg_ptr_valid_at hrb .x11, sg_reg_ptr_valid_at hrb .x10, sg_reg_ptr_valid_at hrb .x2⟩
      have stj := sgVmBlk b_sg_h_ecall_head (by decide) hd hd_pc' hobl1
      set hj := b_sg_h_ecall_head.res.toState hd
      have hj_pc : hj.pc = SG_PV 176 := by
        simp only [hj, Result.toState_pc, b_sg_h_ecall_head.res, E.eval, CmpOp.eval, hd_t6,
          bne_iff_ne]
        rw [if_pos himm_ne]; decide
      have hobl : b_sg_h_nat_ent.res.obligs hj := by
        simp only [Result.obligs, b_sg_h_nat_ent.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hj,
          Result.toState_getReg, b_sg_h_ecall_head.res, RegFile.get, hd_s1]
        exact ⟨sg_reg_ptr_valid_at hrb .x17, sg_reg_ptr_valid_at hrb .x16, sg_reg_ptr_valid_at hrb .x15,
          sg_reg_ptr_valid_at hrb .x14, sg_reg_ptr_valid_at hrb .x13⟩
      have ste := sgVmBlk b_sg_h_nat_ent (by decide) hj hj_pc hobl
      set hn := b_sg_h_nat_ent.res.toState hj
      have hnpc_eval : hn.pc = npc := by
        simp only [hn, hj, Result.toState_pc, Result.toState_getReg, b_sg_h_nat_ent.res, b_sg_h_ecall_head.res,
          RegFile.get, E.eval, BinOp.eval, hd_s4, hd_t6]
        change (SG_PC_HANDLERS_BASE + sgUopImm u) &&& 0xfffffffffffffffe#64 = npc
        rw [hnpc]
        exact hnpc_al
      refine ⟨hn, kd + 5 + 7, by omega, (std.trans stj).trans ste, hnpc_eval,
        rfl, hd_s0, hd_s1, hd_s2, hd_s4, ?_,
        fun r hr => (by cases r <;> first | rfl | (simp [cbHostKeep] at hr) : hn.getReg r = hd.getReg r).trans (hd_keep r hr),
        hd_mem⟩
      intro r hr
      have hreg := hm.regsH r
      simp only [natEntryRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [hn, hj, Result.toState_getReg, Result.toState_getMem, b_sg_h_nat_ent.res,
          b_sg_h_ecall_head.res, RegFile.get, memEval, E.eval, BinOp.eval, Addr.eval, hd_s1, hd_mem]; exact hreg)

theorem emu_sg_nat_enter {h g : MachineState} {idx : Nat} {npc : Word}
    (hm : SgHostMatches h g)
    (hpc_idx : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0 ∧ (g.pc.toNat - 0x1000) / 4 = idx)
    (hidx : idx < 4341)
    (hhot : sgHotTarget idx = some npc)
    (hnpc_al : npc &&& ~~~1#64 = npc) :
    ∃ h_nat k, k ≤ 31 ∧ Steps emuSignImage h k k h_nat ∧
      h_nat.pc = npc ∧
      h_nat.getReg .x1  = SG_PC_NAT_RET ∧
      h_nat.getReg .x8  = 0xfce000#64 ∧
      h_nat.getReg .x9  = SG_VM_REGS ∧
      h_nat.getReg .x18 = 0xfce000#64 + ((g.pc + 4#64) <<< 1) ∧
      h_nat.getReg .x20 = SG_PC_S4_BASE ∧
      (∀ r ∈ natEntryRegs, h_nat.getReg r = g.getReg r) ∧
      (∀ a, h_nat.getMem a = h.getMem a) := by
  obtain ⟨h_nat, k, hk, st, h1, h2, h3, h4, h5, h6, h7, _, h8⟩ :=
    emu_sg_nat_enter_at (Or.inl rfl) hm hpc_idx hidx hhot hnpc_al
  exact ⟨h_nat, k, hk, st, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Returning from a native hot routine at `SG_PC_NAT_RET` back to `SG_PC_VM_FETCH` at any `rb ∈ {SG_VM_REGS, SG_CB_REGS}`: takes `11` cycles! -/
theorem emu_sg_nat_exit_at {rb : Word} {h_ret h0 g g' : MachineState}
    (hrb : validRegBase rb)
    (_hm0 : SgHostMatchesAt rb h0 g)
    (hpc : h_ret.pc = SG_PC_NAT_RET)
    (hs0 : h_ret.getReg .x8  = 0xfce000#64)
    (hs1 : h_ret.getReg .x9  = rb)
    (hs4 : h_ret.getReg .x20 = SG_PC_S4_BASE)
    (huops : ∀ (idx : Nat) (u : Word), idx < 4341 → sgUopsOpt[idx]? = some (some u) →
      h_ret.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)) = u)
    (hregs_keep : ∀ r : Reg, r ∉ natExitClob →
      h_ret.getMem (rb + BitVec.ofNat 64 (8 * sgSlot r)) = g'.getReg r)
    (hregs_clob : ∀ r ∈ natExitClob, h_ret.getReg r = g'.getReg r)
    (hgpc' : g'.pc = (g'.getReg .x1) &&& ~~~1#64)
    (hmem_safe : ∀ a : Word, SafeWord a → h_ret.getMem a = g'.getMem a)
    (hcb0 : h_ret.getMem SG_CB_REGS = 0#64) :
    ∃ h', Steps emuSignImage h_ret 11 11 h' ∧ SgHostMatchesAt rb h' g' ∧
      (∀ r ∈ cbHostKeep, h'.getReg r = h_ret.getReg r) ∧
      (∀ a : Word, (∀ r ∈ natExitClob, a ≠ rb + BitVec.ofNat 64 (8 * sgSlot r)) →
        h'.getMem a = h_ret.getMem a) := by
  have hobl : b_sg_h_nat_ext.res.obligs h_ret := by
    simp only [Result.obligs, b_sg_h_nat_ext.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1]
    exact ⟨sg_reg_ptr_valid_at hrb .x1, sg_reg_ptr_valid_at hrb .x17, sg_reg_ptr_valid_at hrb .x13, sg_reg_ptr_valid_at hrb .x12,
      sg_reg_ptr_valid_at hrb .x11, sg_reg_ptr_valid_at hrb .x10⟩
  have st1 := sgVmBlk b_sg_h_nat_ext (by decide) h_ret hpc hobl
  set h1 := b_sg_h_nat_ext.res.toState h_ret
  have h1_pc : h1.pc = SG_PV 164 := rfl
  have st2 := sgVmBlk b_sg_h_jalr (by decide) h1 h1_pc trivial
  set h' := b_sg_h_jalr.res.toState h1
  have hwr_mem : ∀ a : Word, h'.getMem a =
      if a = rb + 88#64 then h_ret.getReg .x17
      else if a = rb + 56#64 then h_ret.getReg .x13
      else if a = rb + 48#64 then h_ret.getReg .x12
      else if a = rb + 40#64 then h_ret.getReg .x11
      else if a = rb + 32#64 then h_ret.getReg .x10
      else h_ret.getMem a := by
    intro a
    simp only [h', h1, Result.toState_getMem, b_sg_h_jalr.res, b_sg_h_nat_ext.res, memEval, Addr.eval, E.eval, hs1]
  have hne_uop_c : ∀ idx (hi : idx < 4341) (k : Nat), k < 32 →
      SG_VM_UOPS + BitVec.ofNat 64 (8 * idx) ≠ rb + BitVec.ofNat 64 (8 * k) := by
    intro idx hi k hk heq
    have ht := congrArg BitVec.toNat heq
    rcases hrb with rfl | rfl <;>
      (simp only [SG_VM_UOPS, SG_VM_REGS, SG_CB_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega)
  have hne_safe_c : ∀ (a : Word) (ha : SafeWord a) (j : Nat), j < 32 →
      a ≠ rb + BitVec.ofNat 64 (8 * j) := by
    intro a ha j hj heq; rw [heq] at ha
    rcases hrb with rfl | rfl <;> rcases ha with h1 | h1 <;>
      (simp only [SG_VM_REGS, SG_CB_REGS, VM_LO, VM_HI, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega)
  have hne_cb0 : ∀ (k : Nat), 0 < k → k < 32 → SG_CB_REGS ≠ rb + BitVec.ofNat 64 (8 * k) := by
    intro k hk0 hk heq
    have ht := congrArg BitVec.toNat heq
    rcases hrb with rfl | rfl <;>
      (simp only [SG_VM_REGS, SG_CB_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega)
  have hne_ra : ∀ (k : Nat), k ≠ 13 → k < 32 → rb + 104#64 ≠ rb + BitVec.ofNat 64 (8 * k) := by
    intro k hne hk heq
    have ht := congrArg BitVec.toNat heq
    rcases hrb with rfl | rfl <;>
      (simp only [SG_VM_REGS, SG_CB_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega)
  refine ⟨h', st1.trans st2, ?_,
    fun r hr => by cases r <;> first | rfl | (simp [cbHostKeep] at hr),
    fun a hne => by
      rw [hwr_mem]
      have h17 := hne .x17 (by decide); have h13 := hne .x13 (by decide)
      have h12 := hne .x12 (by decide); have h11 := hne .x11 (by decide)
      have h10 := hne .x10 (by decide)
      simp only [sgSlot] at h17 h13 h12 h11 h10
      simp only [h17, h13, h12, h11, h10, ↓reduceIte]⟩
  exact {
    pcH := rfl
    s0H := hs0
    s1H := hs1
    s2H := by
      have hx1 : h_ret.getMem (rb + 104#64) = g'.getReg .x1 := hregs_keep .x1 (by decide)
      simp only [h', h1, Result.toState_getReg, b_sg_h_jalr.res, b_sg_h_nat_ext.res, RegFile.get, E.eval, BinOp.eval,
        Addr.eval, hs0, hs1, memEval,
        hne_ra 11 (by omega) (by omega), hne_ra 7 (by omega) (by omega),
        hne_ra 6 (by omega) (by omega), hne_ra 5 (by omega) (by omega),
        hne_ra 4 (by omega) (by omega), ↓reduceIte, hx1, hgpc']; rfl
    s4H := hs4
    uopsH := fun idx u hi hu => by
      rw [hwr_mem]
      simp only [hne_uop_c idx hi 11 (by omega), hne_uop_c idx hi 7 (by omega),
        hne_uop_c idx hi 6 (by omega), hne_uop_c idx hi 5 (by omega),
        hne_uop_c idx hi 4 (by omega), ↓reduceIte]
      exact huops idx u hi hu
    regsH := fun r => by
      rw [hwr_mem]
      have hreg_iff : ∀ k < 32,
          (rb + BitVec.ofNat 64 (8 * sgSlot r) = rb + BitVec.ofNat 64 (8 * k)) ↔ sgSlot r = k := by
        intro k hk; constructor
        · intro heq; have hr := sgSlot_lt r; have ht := congrArg BitVec.toNat heq
          rcases hrb with rfl | rfl <;>
            (simp only [SG_VM_REGS, SG_CB_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega)
        · intro h; rw [h]
      simp only [
        show (88#64 : Word) = BitVec.ofNat 64 (8 * 11) from rfl,
        show (56#64 : Word) = BitVec.ofNat 64 (8 * 7) from rfl,
        show (48#64 : Word) = BitVec.ofNat 64 (8 * 6) from rfl,
        show (40#64 : Word) = BitVec.ofNat 64 (8 * 5) from rfl,
        show (32#64 : Word) = BitVec.ofNat 64 (8 * 4) from rfl,
        hreg_iff 11 (by omega), hreg_iff 7 (by omega), hreg_iff 6 (by omega),
        hreg_iff 5 (by omega), hreg_iff 4 (by omega)]
      have hcl := hregs_clob r
      have hkp := hregs_keep r
      cases r <;> (
        simp only [sgSlot, ↓reduceIte, Nat.reduceEqDiff] at hcl hkp ⊢
        first | exact hcl (by decide) | exact hkp (by decide))
    memH := fun a ha => by
      rw [hwr_mem]
      simp only [hne_safe_c a ha 11 (by omega), hne_safe_c a ha 7 (by omega),
        hne_safe_c a ha 6 (by omega), hne_safe_c a ha 5 (by omega),
        hne_safe_c a ha 4 (by omega), ↓reduceIte]
      exact hmem_safe a ha
    cbZeroH := by
      rw [hwr_mem]
      simp only [hne_cb0 11 (by omega) (by omega), hne_cb0 7 (by omega) (by omega),
        hne_cb0 6 (by omega) (by omega), hne_cb0 5 (by omega) (by omega),
        hne_cb0 4 (by omega) (by omega), ↓reduceIte]
      exact hcb0 }

theorem emu_sg_nat_exit {h_ret h0 g g' : MachineState}
    (hm0 : SgHostMatches h0 g)
    (hpc : h_ret.pc = SG_PC_NAT_RET)
    (hs0 : h_ret.getReg .x8  = 0xfce000#64)
    (hs1 : h_ret.getReg .x9  = SG_VM_REGS)
    (hs4 : h_ret.getReg .x20 = SG_PC_S4_BASE)
    (huops : ∀ (idx : Nat) (u : Word), idx < 4341 → sgUopsOpt[idx]? = some (some u) →
      h_ret.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)) = u)
    (hregs_keep : ∀ r : Reg, r ∉ natExitClob →
      h_ret.getMem (SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r)) = g'.getReg r)
    (hregs_clob : ∀ r ∈ natExitClob, h_ret.getReg r = g'.getReg r)
    (hgpc' : g'.pc = (g'.getReg .x1) &&& ~~~1#64)
    (hmem_safe : ∀ a : Word, SafeWord a → h_ret.getMem a = g'.getMem a)
    (hcb0 : h_ret.getMem SG_CB_REGS = 0#64) :
    ∃ h', Steps emuSignImage h_ret 11 11 h' ∧ SgHostMatches h' g' := by
  obtain ⟨h', st, hm', _, _⟩ :=
    emu_sg_nat_exit_at (Or.inl rfl) hm0 hpc hs0 hs1 hs4 huops hregs_keep hregs_clob hgpc' hmem_safe hcb0
  exact ⟨h', st, hm'⟩

end ShrincsGolfCandidate.S2769.Machine.SgVm
