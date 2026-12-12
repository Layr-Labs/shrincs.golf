import ShrincsGolfCandidate.Match.Machine.VmExec
import ShrincsGolfCandidate.Match.Machine.IfaceSign

/-!
# Hybrid RV64IM Bytecode VM Execution Simulation for `hybridSignImage` (`VmSignExec.lean`)

Proves that `hybridSignImage`'s interpreter loop (`SG_PC_VM_FETCH .. end`), native escape
trampoline (`SG_PC_VM_NATIVE_CALL .. SG_PC_VM_NATIVE_RET`), and cold-call bridge
(`SG_STUB_*` -> `SG_PC_VM_ENTER` -> `SG_PC_VM_SET_REGS` -> ... -> `SG_PC_VM_EXIT`):
1. Simulates every safe instruction of `coldSignImage` in `≤ 30` host steps/cycles;
2. Simulates every native escape call (`HybridSimRun0.nativeCall`) in `≤ c_nat + 24` host steps/cycles;
3. Lifts any `HybridSimRun` to `SimRun hybridSignImage` (`HybridSimRun.emulate`);
4. Wraps any cold-code `HybridSimRun` or `SafeSteps` at a stub `SG_STUB_*` into a native-callable
   `SimRun hybridSignImage` or `Steps hybridSignImage` with `≤ 100` cycles overhead
   (`emulate_cold_call`, `emulate_cold_steps`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.VmSg

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.VmHybrid ShrincsGolfCandidate.S2769.Machine.Vm

set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

/-! ### VM code addresses and memory layout -/

abbrev PVSg (k : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * k)
abbrev SG_VM_S0 : Word := 0xdfb3d0#64
abbrev SG_PC_VM_DISP : Word := PVSg 125
abbrev SG_PC_VM_BR_TAKEN : Word := PVSg 129
abbrev SG_PC_VM_WB : Word := PVSg 130
abbrev SG_PC_HANDLERS_BASE : Word := PVSg 134

theorem vmSgCode_len : vmSgCode.length = 219 := by decide +kernel

theorem vmSgBlk {cfg : Config} {k len fuel : Nat} {r : Result}
    (hrun : symRun cfg ((vmSgCode.drop k).take len) (PVSg k) fuel = some r)
    (h : k + len ≤ vmSgCode.length)
    (s : MachineState) (hpc : s.pc = PVSg k) (ho : r.obligs s) :
    Steps hybridSignImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hrun (CodeAt.sub codeAt_HYB_vmSgCode k len h) s hpc ho

theorem vmSg_fetch_word (k : Nat) (w : BitVec 32) (hw : vmSgCode[k]? = some w)
    (s : MachineState) (hpc : s.pc = PVSg k) :
    fetch hybridSignImage s = decodeInstruction w :=
  CodeAt.fetch_at codeAt_HYB_vmSgCode k w hw s hpc

/-! ### Symbolic blocks for interpreter, trampoline, and enter/exit -/

shrincs_block b_sg_fetch_chk  := symRun {} ((vmSgCode.drop 110).take 1)  (PVSg 110) 10
shrincs_block b_sg_fetch_head := symRun {} ((vmSgCode.drop 111).take 12) (PVSg 111) 20
shrincs_block b_sg_fetch_rs2  := symRun {} ((vmSgCode.drop 123).take 2)  (PVSg 123) 10
shrincs_block b_sg_dispatch   := symRun {} ((vmSgCode.drop 125).take 4)  (PVSg 125) 10
shrincs_block b_sg_br_taken   := symRun {} ((vmSgCode.drop 129).take 1)  (PVSg 129) 10
shrincs_block b_sg_wb_chk     := symRun {} ((vmSgCode.drop 130).take 1)  (PVSg 130) 10
shrincs_block b_sg_wb_st      := symRun {} ((vmSgCode.drop 131).take 3)  (PVSg 131) 10
shrincs_block b_sg_h_jal      := symRun {} ((vmSgCode.drop 134).take 2)  (PVSg 134) 10
shrincs_block b_sg_h_jalr     := symRun {} ((vmSgCode.drop 188).take 3)  (PVSg 188) 10
shrincs_block b_sg_h_ecall_ld := symRun {} ((vmSgCode.drop 191).take 4)  (PVSg 191) 10
shrincs_block b_sg_h_ecall_j  := symRun {} ((vmSgCode.drop 196).take 1)  (PVSg 196) 10
shrincs_block b_sg_nat_call   := symRun {} ((vmSgCode.drop 197).take 14) (PVSg 197) 30
shrincs_block b_sg_nat_ret    := symRun {} ((vmSgCode.drop 211).take 8)  (PVSg 211) 20

/-! ### Simulation invariant `HostMatchesSg` and host-frame preservation `VmPreserves` -/

/-- Host registers never written by the VM interpreter or native trampoline (`s3, s6, s7, s9..s11`). -/
abbrev vmUntouchedHostRegs : List Reg := [.x19, .x22, .x23, .x25, .x26, .x27]

/-- Host state preserved across every VM step and native escape call:
    untouched callee-saved registers and all non-`SafeWord` memory outside `[0xe08008, 0xe08100)`. -/
def VmPreserves (h h' : MachineState) : Prop :=
  (∀ r : Reg, r ∈ vmUntouchedHostRegs → h'.getReg r = h.getReg r) ∧
  (∀ a : Word, ¬SafeWord a → (a.toNat < 0xe08008 ∨ 0xe08100 ≤ a.toNat) → h'.getMem a = h.getMem a)

theorem VmPreserves.refl (h : MachineState) : VmPreserves h h :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem VmPreserves.trans {a b c : MachineState} (h1 : VmPreserves a b) (h2 : VmPreserves b c) :
    VmPreserves a c :=
  ⟨fun r hr => (h2.1 r hr).trans (h1.1 r hr), fun x hx h2x => (h2.2 x hx h2x).trans (h1.2 x hx h2x)⟩

structure HostMatchesSg (h g : MachineState) : Prop where
  pc     : h.pc = SG_PC_VM_FETCH
  pcEven : g.pc.toNat % 2 = 0
  s0     : h.getReg .x8  = SG_VM_S0
  s1     : h.getReg .x9  = VM_REGS
  s2     : h.getReg .x18 = g.pc
  s4     : h.getReg .x20 = SG_PC_HANDLERS_BASE
  s5     : h.getReg .x21 = SG_PC_COLD_BASE
  uopsH  : ∀ idx (hi : idx < sgUops64.length),
    h.getMem (VM_UOPS + BitVec.ofNat 64 (8 * idx)) = vmPredecode vmSgJtab (sgUops64[idx]'hi)
  regsH  : ∀ r : Reg, h.getMem (VM_REGS + BitVec.ofNat 64 (8 * r.toNat)) = g.getReg r
  memH   : ∀ a : Word, SafeWord a → h.getMem a = g.getMem a

theorem HostMatchesSg.read_eq {h g} (hm : HostMatchesSg h g)
    {a : Word} (hs : SafeWord a) (k : LoadKind) : k.read h a = k.read g a := by
  cases k <;> simp only [LoadKind.read, MachineState.getWord32, MachineState.getHalfword,
    MachineState.getByte]
  · exact hm.memH a hs
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword hs)]
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword hs)]
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword hs)]
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword hs)]
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword hs)]
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword hs)]

/-! ### Even-PC & pointer/alignment lemmas for `coldSgCode` (`903` uops) -/

theorem bv_and_not1_even (w : Word) : (w &&& ~~~1#64).toNat % 2 = 0 := by
  have h : (w &&& ~~~1#64).getLsbD 0 = false := by simp
  rw [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not] at h
  omega

theorem bv_add_even {a b : Word} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0) :
    (a + b).toNat % 2 = 0 := by
  rw [BitVec.toNat_add]; omega

theorem sg_branch_jal_even :
    coldSgCode.all (fun w =>
      match decodeInstruction w with
      | some i =>
        match classify i with
        | some (.branch _ _ _ o) => o.toNat % 2 == 0
        | some (.jal _ o) => o.toNat % 2 == 0
        | _ => true
      | none => true) = true := by
  decide +kernel

theorem sg_branch_even_at {idx : Nat} (hi : idx < coldSgCode.length)
    {i : Instruction} {op : CmpOp} {rs1 rs2 : Reg} {off : Word}
    (hd : decodeInstruction (coldSgCode[idx]'hi) = some i)
    (hc : classify i = some (.branch op rs1 rs2 off)) :
    off.toNat % 2 = 0 := by
  have hall := List.all_eq_true.mp sg_branch_jal_even _ (List.getElem_mem hi)
  rw [hd] at hall; dsimp only at hall; rw [hc] at hall; simpa using hall

theorem sg_jal_even_at {idx : Nat} (hi : idx < coldSgCode.length)
    {i : Instruction} {rd : Reg} {off : Word}
    (hd : decodeInstruction (coldSgCode[idx]'hi) = some i)
    (hc : classify i = some (.jal rd off)) :
    off.toNat % 2 = 0 := by
  have hall := List.all_eq_true.mp sg_branch_jal_even _ (List.getElem_mem hi)
  rw [hd] at hall; dsimp only at hall; rw [hc] at hall; simpa using hall

theorem sg_uop_ptr_eq (gpc : Word) (hge : SG_PC_COLD_BASE.toNat ≤ gpc.toNat) (hal : gpc.toNat % 4 = 0)
    (hlt : (gpc.toNat - SG_PC_COLD_BASE.toNat) / 4 < coldSgCode.length) :
    SG_VM_S0 + (gpc <<< ((1#64 : Word).toNat % 64)) =
      VM_UOPS + BitVec.ofNat 64 (8 * ((gpc.toNat - SG_PC_COLD_BASE.toNat) / 4)) := by
  have hlen := coldSgCode_len
  have hcb : SG_PC_COLD_BASE.toNat = 0x2618 := by decide
  have hsh : ((1#64 : Word).toNat % 64) = 1 := by decide
  rw [hsh]
  apply BitVec.eq_of_toNat_eq
  simp only [SG_VM_S0, VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft]
  omega

theorem sg_uop_ptr_valid (idx : Nat) (hi : idx < coldSgCode.length) :
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx)) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 1#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 2#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 3#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 4#64) 4 = true ∧
    (VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat % 8 = 0 := by
  have hlen := coldSgCode_len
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

theorem sg_uop_ptr_align (idx : Nat) (hi : idx < coldSgCode.length) :
    alignToDword (VM_UOPS + BitVec.ofNat 64 (8 * idx)) =
      VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  have hlen := coldSgCode_len
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat]
  simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem sg_uop_align_ne_reg (idx : Nat) (hi : idx < coldSgCode.length) (r : Reg) :
    alignToDword (VM_UOPS + BitVec.ofNat 64 (8 * idx)) ≠
      alignToDword (VM_REGS + BitVec.ofNat 64 (8 * r.toNat)) := by
  have hlen := coldSgCode_len
  have hr : r.toNat < 32 := by cases r <;> decide
  rw [sg_uop_ptr_align idx hi, reg_ptr_align]
  intro heq
  have hto := congrArg BitVec.toNat heq
  simp only [VM_UOPS, VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto
  omega

theorem sg_safe_align_ne_uop (a : Word) (ha : SafeWord a) (idx : Nat) (hi : idx < coldSgCode.length) :
    alignToDword (VM_UOPS + BitVec.ofNat 64 (8 * idx)) ≠ alignToDword a := by
  have hlen := coldSgCode_len
  have hsa := safeWord_alignToDword ha
  rw [sg_uop_ptr_align idx hi]
  intro heq
  have hto := congrArg BitVec.toNat heq
  have h1 : (VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat = 0xe00000 + 8 * idx := by
    simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold SafeWord VM_LO VM_HI at hsa
  omega

theorem safe_align_ne_unsafe (a b : Word) (ha : SafeWord a) (hb : ¬SafeWord b) :
    b ≠ alignToDword a := by
  have hsa := safeWord_alignToDword ha
  intro heq; subst heq; exact hb hsa

private theorem uopCommutative_sound_sg {op : BinOp} (h : uopCommutative op = true)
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

private theorem dispatchOffsets_fit_sg : ∀ b < 32, (vmSgJtab.getD b 0#8).toNat < 64 := by
  decide +kernel

private theorem byteDispatchFlag_sg : ∀ off < 64, ∀ immediate : Bool,
    ((BitVec.ofNat 64 (4 * off + (if immediate then 1 else 0)) &&& 1#64) != 0#64) = immediate := by
  decide +kernel

private theorem byteDispatchTarget_sg : ∀ off < 64, ∀ immediate : Bool,
    (SG_PC_HANDLERS_BASE + BitVec.ofNat 64 (4 * off + (if immediate then 1 else 0))) &&& ~~~1#64 =
      (SG_PC_HANDLERS_BASE + BitVec.ofNat 64 (4 * off)) &&& ~~~1#64 := by
  decide +kernel

private theorem slotImm_eq_sg (u : Word) (b : Byte) :
    extractWord32 (replaceByte u 0 b) 1 = extractWord32 u 1 := by
  rw [extractWord32_eq_extractLsb, extractWord32_eq_extractLsb]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  rw [replaceByte_getLsbD _ _ _ (by decide) _ (by omega)]
  exact if_neg (by omega)

/-! ### Fetch + Dispatch lemma (`PVSg 108 .. PVSg 126`) -/

theorem step_fetch_disp_sg {h g : MachineState} {idx : Nat} {rd rs1 rs2 : Reg}
    (hm : HostMatchesSg h g)
    (hgpc : SG_PC_COLD_BASE.toNat ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0 ∧
      (g.pc.toNat - SG_PC_COLD_BASE.toNat) / 4 = idx)
    (hidx : idx < coldSgCode.length)
    (hrd : uopRd8 (sgUops64[idx]'(by rw [sgUops_len]; exact hidx)) = 8 * rd.toNat)
    (hrs1 : uopRs1_8 (sgUops64[idx]'(by rw [sgUops_len]; exact hidx)) = 8 * rs1.toNat)
    (hrs2 : uopRs2_8 (sgUops64[idx]'(by rw [sgUops_len]; exact hidx)) = 8 * rs2.toNat)
    (hbase : uopBase (sgUops64[idx]'(by rw [sgUops_len]; exact hidx)) < 32) :
    let u := sgUops64[idx]'(by rw [sgUops_len]; exact hidx)
    let joff := (vmSgJtab.getD (uopBase u) 0#8).toNat
    ∃ h' k, k ≤ 19 ∧ Steps hybridSignImage h k k h' ∧
      h'.pc = (SG_PC_HANDLERS_BASE + BitVec.ofNat 64 (4 * joff)) &&& ~~~1#64 ∧
      h'.getReg .x8  = SG_VM_S0 ∧
      h'.getReg .x9  = VM_REGS ∧
      h'.getReg .x18 = g.pc + 4#64 ∧
      h'.getReg .x20 = SG_PC_HANDLERS_BASE ∧
      h'.getReg .x21 = SG_PC_COLD_BASE ∧
      h'.getReg .x10 = g.getReg rs1 ∧
      h'.getReg .x11 = (if uopUseImm u then uopImm u else g.getReg rs2) ∧
      h'.getReg .x12 = g.getReg rs1 + uopImm u ∧
      h'.getReg .x28 = BitVec.ofNat 64 (8 * rd.toNat) ∧
      h'.getReg .x31 = uopImm u ∧
      (∀ r ∈ vmUntouchedHostRegs, h'.getReg r = h.getReg r) ∧
      (∀ a, h'.getMem a = h.getMem a) := by
  intro u joff
  have hiU : idx < sgUops64.length := by rw [sgUops_len]; exact hidx
  have huop_ptr : SG_VM_S0 + (g.pc <<< ((1#64 : Word).toNat % 64)) =
      VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
    rw [← hgpc.2.2]; exact sg_uop_ptr_eq g.pc hgpc.1 hgpc.2.1 (by omega)
  set encoded := vmPredecode vmSgJtab u with hEncoded
  have joLt : joff < 64 := dispatchOffsets_fit_sg _ hbase
  have encLt : vmDispatchNat vmSgJtab u < 256 := by
    change 4 * joff + (if uopUseImm u then 1 else 0) < 256
    split <;> omega
  have huop_mem : h.getMem (VM_UOPS + BitVec.ofNat 64 (8 * idx)) = encoded := hm.uopsH idx hiU
  have hv_uop := sg_uop_ptr_valid idx hidx
  have hv_rs1 := reg_ptr_valid rs1
  have hv_rs2 := reg_ptr_valid rs2
  have h_b0 : (extractByte encoded 0).zeroExtend 64 = BitVec.ofNat 64 (vmDispatchNat vmSgJtab u) := by
    rw [hEncoded, vmPredecode, extractByte_replaceByte_eq _ _ _ (by decide)]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt encLt]
  have h_b1 : (extractByte encoded 1).zeroExtend 64 = BitVec.ofNat 64 (8 * rd.toNat) := by
    rw [hEncoded, vmPredecode, extractByte_replaceByte_ne _ _ _ _ (by decide) (by decide) (by decide), zext_extractByte_eq u 1]
    exact congrArg (BitVec.ofNat 64) hrd
  have h_b2 : (extractByte encoded 2).zeroExtend 64 = BitVec.ofNat 64 (8 * rs1.toNat) := by
    rw [hEncoded, vmPredecode, extractByte_replaceByte_ne _ _ _ _ (by decide) (by decide) (by decide), zext_extractByte_eq u 2]
    exact congrArg (BitVec.ofNat 64) hrs1
  have h_b3 : (extractByte encoded 3).zeroExtend 64 = BitVec.ofNat 64 (8 * rs2.toNat) := by
    rw [hEncoded, vmPredecode, extractByte_replaceByte_ne _ _ _ _ (by decide) (by decide) (by decide), zext_extractByte_eq u 3]
    exact congrArg (BitVec.ofNat 64) hrs2
  have h_w1 : (extractWord32 encoded 1).signExtend 64 = uopImm u := by
    rw [hEncoded, vmPredecode, slotImm_eq_sg, extractWord32_eq_extractLsb u 1]; rfl
  have st0 := vmSgBlk b_sg_fetch_chk (by decide) h hm.pc trivial
  set h0 := b_sg_fetch_chk.res.toState h
  have h0_pc : h0.pc = PVSg 111 := by
    change (if (h.getReg .x18).ult (h.getReg .x21) then SG_PC_VM_NATIVE_CALL else PVSg 111) = PVSg 111
    rw [hm.s2, hm.s5]
    have hnf : g.pc.ult SG_PC_COLD_BASE = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not]; omega
    rw [hnf]; rfl
  have h0_reg : ∀ r : Reg, h0.getReg r = h.getReg r := fun r => by cases r <;> rfl
  have h0_mem : ∀ a, h0.getMem a = h.getMem a := fun _ => rfl
  have hobl1 : b_sg_fetch_head.res.obligs h0 := by
    simp only [Result.obligs, b_sg_fetch_head.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BinOp.eval, UnOp.eval, LoadKind.fromWord, h0_reg, h0_mem, hm.s0, hm.s1, hm.s2, huop_ptr, huop_mem,
      h_b2, BitVec.add_zero]
    exact ⟨hv_rs1, hv_uop.2.2.2.2.1, hv_uop.2.2.2.1, hv_uop.2.2.1, hv_uop.2.1, hv_uop.2.2.2.2.2, hv_uop.1⟩
  have st1 := vmSgBlk b_sg_fetch_head (by decide) h0 h0_pc hobl1
  set h1 := b_sg_fetch_head.res.toState h0
  have h1_s0 : h1.getReg .x8 = SG_VM_S0 := hm.s0
  have h1_s1 : h1.getReg .x9 = VM_REGS := hm.s1
  have h1_s2 : h1.getReg .x18 = g.pc := hm.s2
  have h1_s4 : h1.getReg .x20 = SG_PC_HANDLERS_BASE := hm.s4
  have h1_s5 : h1.getReg .x21 = SG_PC_COLD_BASE := hm.s5
  have h1_unt : ∀ r ∈ vmUntouchedHostRegs, h1.getReg r = h.getReg r := fun r hr => by
    have hp : RegsPreserved [.x5, .x6, .x10, .x11, .x28, .x29, .x30, .x31] h0 h1 :=
      SymState.regsPreserved rfl h0 _
    exact (hp r (by revert hr; cases r <;> decide)).trans (h0_reg r)
  have h1_t1 : h1.getReg .x6 = BitVec.ofNat 64 (vmDispatchNat vmSgJtab u) := by
    change (extractByte (h0.getMem (h0.getReg .x8 + (h0.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 0).zeroExtend 64 = _
    rw [h0_reg, h0_reg, h0_mem, hm.s0, hm.s2, huop_ptr, huop_mem, h_b0]
  have h1_t3 : h1.getReg .x28 = BitVec.ofNat 64 (8 * rd.toNat) := by
    change (extractByte (h0.getMem (h0.getReg .x8 + (h0.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 1).zeroExtend 64 = _
    rw [h0_reg, h0_reg, h0_mem, hm.s0, hm.s2, huop_ptr, huop_mem, h_b1]
  have h1_t5 : h1.getReg .x30 = BitVec.ofNat 64 (8 * rs2.toNat) := by
    change (extractByte (h0.getMem (h0.getReg .x8 + (h0.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 3).zeroExtend 64 = _
    rw [h0_reg, h0_reg, h0_mem, hm.s0, hm.s2, huop_ptr, huop_mem, h_b3]
  have h1_t6 : h1.getReg .x31 = uopImm u := by
    change (extractWord32 (h0.getMem (h0.getReg .x8 + (h0.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 1).signExtend 64 = _
    rw [h0_reg, h0_reg, h0_mem, hm.s0, hm.s2, huop_ptr, huop_mem, h_w1]
  have h1_a0 : h1.getReg .x10 = g.getReg rs1 := by
    change h0.getMem (h0.getReg .x9 + (extractByte (h0.getMem (h0.getReg .x8 + (h0.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 2).zeroExtend 64) = _
    rw [h0_reg, h0_reg, h0_reg, h0_mem, h0_mem, hm.s0, hm.s1, hm.s2, huop_ptr, huop_mem, h_b2, hm.regsH rs1]
  have h1_a1 : h1.getReg .x11 = uopImm u := by
    change (extractWord32 (h0.getMem (h0.getReg .x8 + (h0.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 1).signExtend 64 = _
    rw [h0_reg, h0_reg, h0_mem, hm.s0, hm.s2, huop_ptr, huop_mem, h_w1]
  have h1_mem : ∀ a, h1.getMem a = h.getMem a := fun _ => rfl
  have h1_cond : ((BitVec.ofNat 64 (vmDispatchNat vmSgJtab u) &&& 1#64) != 0#64) = uopUseImm u :=
    byteDispatchFlag_sg joff joLt (uopUseImm u)
  have h1_pc_eq : h1.pc = if uopUseImm u then PVSg 125 else PVSg 123 := by
    change (if ((extractByte (h0.getMem (h0.getReg .x8 + (h0.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 0).zeroExtend 64 &&& 1#64) != 0#64 then _ else _) = _
    rw [h0_reg, h0_reg, h0_mem, hm.s0, hm.s2, huop_ptr, huop_mem, h_b0, h1_cond]
    simp only [E.eval]
    cases uopUseImm u <;> decide
  have hreach_disp : ∃ h2 k2, k2 ≤ 15 ∧ Steps hybridSignImage h k2 k2 h2 ∧
      h2.pc = PVSg 125 ∧
      h2.getReg .x8  = SG_VM_S0 ∧
      h2.getReg .x9  = VM_REGS ∧
      h2.getReg .x18 = g.pc ∧
      h2.getReg .x20 = SG_PC_HANDLERS_BASE ∧
      h2.getReg .x21 = SG_PC_COLD_BASE ∧
      h2.getReg .x6  = BitVec.ofNat 64 (vmDispatchNat vmSgJtab u) ∧
      h2.getReg .x10 = g.getReg rs1 ∧
      h2.getReg .x11 = (if uopUseImm u then uopImm u else g.getReg rs2) ∧
      h2.getReg .x28 = BitVec.ofNat 64 (8 * rd.toNat) ∧
      h2.getReg .x31 = uopImm u ∧
      (∀ r ∈ vmUntouchedHostRegs, h2.getReg r = h.getReg r) ∧
      (∀ a, h2.getMem a = h.getMem a) := by
    cases himm : uopUseImm u
    · rw [himm] at h1_pc_eq
      have hobl2 : b_sg_fetch_rs2.res.obligs h1 := by
        simp only [Result.obligs, b_sg_fetch_rs2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          BinOp.eval, h1_s1, h1_t5, BitVec.add_zero]
        exact hv_rs2
      have st2 := vmSgBlk b_sg_fetch_rs2 (by decide) h1 h1_pc_eq hobl2
      have hp2 : RegsPreserved [.x11, .x30] h1 (b_sg_fetch_rs2.res.toState h1) :=
        SymState.regsPreserved rfl h1 _
      refine ⟨b_sg_fetch_rs2.res.toState h1, 15, le_rfl, (st0.trans st1).trans st2, rfl,
        h1_s0, h1_s1, h1_s2, h1_s4, h1_s5, h1_t1, h1_a0, ?_, h1_t3, h1_t6,
        fun r hr => (hp2 r (by revert hr; cases r <;> decide)).trans (h1_unt r hr), fun _ => rfl⟩
      change h1.getMem (h1.getReg .x9 + h1.getReg .x30) = g.getReg rs2
      rw [h1_s1, h1_t5, h1_mem, hm.regsH rs2]
    · rw [himm] at h1_pc_eq
      exact ⟨h1, 13, by decide, st0.trans st1, h1_pc_eq,
        h1_s0, h1_s1, h1_s2, h1_s4, h1_s5, h1_t1, h1_a0, h1_a1, h1_t3, h1_t6, h1_unt, h1_mem⟩
  obtain ⟨h2, k2, hk2, st12, h2_pc, h2_s0, h2_s1, h2_s2, h2_s4, h2_s5,
          h2_t1, h2_a0, h2_a1, h2_t3, h2_t6, h2_unt, h2_mem⟩ := hreach_disp
  have st3 := vmSgBlk b_sg_dispatch (by decide) h2 h2_pc trivial
  set h3 := b_sg_dispatch.res.toState h2
  have hp3 : RegsPreserved [.x5, .x12, .x18] h2 h3 := SymState.regsPreserved rfl h2 _
  have h3_pc : h3.pc = (SG_PC_HANDLERS_BASE + BitVec.ofNat 64 (4 * joff)) &&& ~~~1#64 := by
    change (h2.getReg .x20 + h2.getReg .x6) &&& 0xfffffffffffffffe#64 = _
    rw [h2_s4, h2_t1]
    exact byteDispatchTarget_sg joff joLt (uopUseImm u)
  refine ⟨h3, k2 + 4, by omega, st12.trans st3, h3_pc,
    h2_s0, h2_s1, ?_, h2_s4, h2_s5, h2_a0, h2_a1, ?_, h2_t3, h2_t6,
    fun r hr => (hp3 r (by revert hr; cases r <;> decide)).trans (h2_unt r hr), h2_mem⟩
  · change h2.getReg .x18 + 4#64 = g.pc + 4#64; rw [h2_s2]
  · change h2.getReg .x10 + h2.getReg .x31 = g.getReg rs1 + uopImm u; rw [h2_a0, h2_t6]

/-! ### Writeback (`SG_PC_VM_WB`) and Branch-Taken (`SG_PC_VM_BR_TAKEN`) -/

theorem step_vm_wb_sg {h h0 g : MachineState} {rd : Reg} {val newpc : Word}
    (hm : HostMatchesSg h0 g)
    (heven : newpc.toNat % 2 = 0)
    (hpc : h.pc = SG_PC_VM_WB)
    (hs0 : h.getReg .x8  = SG_VM_S0)
    (hs1 : h.getReg .x9  = VM_REGS)
    (hs2 : h.getReg .x18 = newpc)
    (hs4 : h.getReg .x20 = SG_PC_HANDLERS_BASE)
    (hs5 : h.getReg .x21 = SG_PC_COLD_BASE)
    (ha0 : h.getReg .x10 = val)
    (ht3 : h.getReg .x28 = BitVec.ofNat 64 (8 * rd.toNat))
    (hunt : ∀ r ∈ vmUntouchedHostRegs, h.getReg r = h0.getReg r)
    (hmem : ∀ a, h.getMem a = h0.getMem a) :
    ∃ h' k, k ≤ 4 ∧ Steps hybridSignImage h k k h' ∧
      HostMatchesSg h' ((g.setReg rd val).setPC newpc) ∧ VmPreserves h0 h' := by
  have st1 := vmSgBlk b_sg_wb_chk (by decide) h hpc trivial
  set h1 := b_sg_wb_chk.res.toState h
  have h1_reg : ∀ r : Reg, h1.getReg r = h.getReg r := fun r => by cases r <;> rfl
  have h1_mem : ∀ a, h1.getMem a = h0.getMem a := fun a => hmem a
  by_cases hrd : rd = .x0
  · subst hrd
    have h1_pc : h1.pc = SG_PC_VM_FETCH := by
      change (if h.getReg .x28 == 0#64 then SG_PC_VM_FETCH else PVSg 131) = SG_PC_VM_FETCH
      rw [ht3]; decide
    refine ⟨h1, 1, by decide, st1,
      { pc := h1_pc, pcEven := heven, s0 := hs0, s1 := hs1, s2 := hs2, s4 := hs4, s5 := hs5,
        uopsH := fun i hi => (h1_mem _).trans (hm.uopsH i hi),
        regsH := fun r => by
          rw [h1_mem, hm.regsH r, MachineState.getReg_setPC]
          simp [MachineState.setReg, MachineState.getReg],
        memH := fun a ha => (h1_mem a).trans (hm.memH a ha) },
      ⟨fun r hr => (h1_reg r).trans (hunt r hr), fun a _ _ => h1_mem a⟩⟩
  · have hne0 : (BitVec.ofNat 64 (8 * rd.toNat) == 0#64) = false := by
      cases rd <;> first | exact absurd rfl hrd | decide
    have h1_pc : h1.pc = PVSg 131 := by
      change (if h.getReg .x28 == 0#64 then SG_PC_VM_FETCH else PVSg 131) = PVSg 131
      rw [ht3, hne0]; rfl
    have hobl2 : b_sg_wb_st.res.obligs h1 := by
      simp only [Result.obligs, b_sg_wb_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        BinOp.eval, h1_reg, hs1, ht3, BitVec.add_zero]
      exact reg_ptr_valid rd
    have st2 := vmSgBlk b_sg_wb_st (by decide) h1 h1_pc hobl2
    set h2 := b_sg_wb_st.res.toState h1
    have hp2 : RegsPreserved [.x28] h1 h2 := SymState.regsPreserved rfl h1 _
    have h2_mem : ∀ a : Word, h2.getMem a =
        if a = VM_REGS + BitVec.ofNat 64 (8 * rd.toNat) then val else h0.getMem a := fun a => by
      change (if a = h1.getReg .x9 + h1.getReg .x28 + 0#64 then h1.getReg .x10 else h1.getMem a) = _
      rw [h1_reg, h1_reg, h1_reg, hs1, ht3, ha0, BitVec.add_zero, h1_mem]
    have hrd_pos : 1 ≤ rd.toNat ∧ rd.toNat < 32 := by
      cases rd <;> first | exact absurd rfl hrd | decide
    have hslot_in : 0xe08008 ≤ (VM_REGS + BitVec.ofNat 64 (8 * rd.toNat)).toNat ∧
        (VM_REGS + BitVec.ofNat 64 (8 * rd.toNat)).toNat < 0xe08100 := by
      simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine ⟨h2, 4, le_rfl, st1.trans st2,
      { pc := rfl, pcEven := heven, s0 := hs0, s1 := hs1, s2 := hs2, s4 := hs4, s5 := hs5,
        uopsH := fun i hi => by
          rw [h2_mem, if_neg (fun heq => sg_uop_align_ne_reg i (by rw [← sgUops_len]; exact hi) rd (congrArg alignToDword heq))]
          exact hm.uopsH i hi,
        regsH := fun r => by
          rw [h2_mem, MachineState.getReg_setPC]
          by_cases he : r = rd
          · subst he; rw [if_pos rfl, MachineState.getReg_setReg_eq hrd]
          · rw [if_neg (fun heq => reg_align_ne_reg he (congrArg alignToDword heq)),
                MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm he), hm.regsH r],
        memH := fun a ha => by
          rw [h2_mem, if_neg (fun heq => reg_align_ne_safe a ha rd (congrArg alignToDword heq))]
          simpa [MachineState.getMem, MachineState.setPC, MachineState.setReg] using hm.memH a ha },
      ⟨fun r hr => (hp2 r (by revert hr; cases r <;> decide)).trans ((h1_reg r).trans (hunt r hr)),
       fun a _ hna => by
         rw [h2_mem, if_neg]; intro heq; subst heq; omega⟩⟩

theorem step_vm_br_taken_sg {h h0 g : MachineState} {imm : Word}
    (hm : HostMatchesSg h0 g)
    (heven : (g.pc + (imm + 4#64)).toNat % 2 = 0)
    (hpc : h.pc = SG_PC_VM_BR_TAKEN)
    (hs0 : h.getReg .x8  = SG_VM_S0)
    (hs1 : h.getReg .x9  = VM_REGS)
    (hs2 : h.getReg .x18 = g.pc + 4#64)
    (hs4 : h.getReg .x20 = SG_PC_HANDLERS_BASE)
    (hs5 : h.getReg .x21 = SG_PC_COLD_BASE)
    (ht6 : h.getReg .x31 = imm)
    (ht3 : h.getReg .x28 = 0#64)
    (hunt : ∀ r ∈ vmUntouchedHostRegs, h.getReg r = h0.getReg r)
    (hmem : ∀ a, h.getMem a = h0.getMem a) :
    ∃ h', Steps hybridSignImage h 2 2 h' ∧
      HostMatchesSg h' (g.setPC (g.pc + (imm + 4#64))) ∧ VmPreserves h0 h' := by
  have st1 := vmSgBlk b_sg_br_taken (by decide) h hpc trivial
  set h1 := b_sg_br_taken.res.toState h
  have hp1 : RegsPreserved [.x18] h h1 := SymState.regsPreserved rfl h _
  have h1_s2 : h1.getReg .x18 = g.pc + (imm + 4#64) := by
    change h.getReg .x18 + h.getReg .x31 = _
    rw [hs2, ht6, BitVec.add_assoc, BitVec.add_comm 4#64 imm]
  have st2 := vmSgBlk b_sg_wb_chk (by decide) h1 rfl trivial
  set h2 := b_sg_wb_chk.res.toState h1
  have h2_reg : ∀ r : Reg, h2.getReg r = h1.getReg r := fun r => by cases r <;> rfl
  have h2_pc : h2.pc = SG_PC_VM_FETCH := by
    change (if h1.getReg .x28 == 0#64 then SG_PC_VM_FETCH else PVSg 131) = SG_PC_VM_FETCH
    rw [show h1.getReg .x28 = 0#64 from ht3]; decide
  refine ⟨h2, st1.trans st2,
    { pc := h2_pc, pcEven := heven, s0 := hs0, s1 := hs1, s2 := h1_s2, s4 := hs4, s5 := hs5,
      uopsH := fun i hi => (hmem _).trans (hm.uopsH i hi),
      regsH := fun r => (hmem _).trans (hm.regsH r),
      memH := fun a ha => (hmem a).trans (hm.memH a ha) },
    ⟨fun r hr => (h2_reg r).trans ((hp1 r (by revert hr; cases r <;> decide)).trans (hunt r hr)),
     fun a _ _ => hmem a⟩⟩

/-! ### Generic handler checkers for `vmSgCode` -/

theorem step_j_at_sg {k : Nat} {w : BitVec 32} {tgt : Word} {off : BitVec 21} {h : MachineState}
    (hw : vmSgCode[k]? = some w)
    (hd : decodeInstruction w = some (.base (.JAL .x0 off)))
    (hpc : h.pc = PVSg k) (htgt : PVSg k + signExtend21 off = tgt) :
    Steps hybridSignImage h 1 1 (h.setPC tgt) := by
  have hf : fetch hybridSignImage h = some (.base (.JAL .x0 off)) := by
    rw [vmSg_fetch_word k w hw h hpc, hd]
  have hm : (Micro.jal .x0 (signExtend21 off)).exec h = some (h.setPC tgt) := by
    simp [Micro.exec, MachineState.setReg, hpc, htgt]
  exact Steps.of_micro hf rfl hm

def aluHandlerOkSg (k : Nat) (op : BinOp) (cyc : Nat) : Bool :=
  match vmSgCode[k]?, vmSgCode[k + 1]? with
  | some w, some wj =>
    match decodeInstruction w, decodeInstruction wj with
    | some i, some (.base (.JAL .x0 off)) =>
      match classify i with
      | some (.alu .x10 op' (.reg .x10) (.reg .x11)) =>
        op' == op && instructionCycles i + 1 == cyc &&
          PVSg (k + 1) + signExtend21 off == SG_PC_VM_WB
      | _ => false
    | _, _ => false
  | _, _ => false

theorem step_alu_op_sg {k cyc : Nat} {op : BinOp} {h : MachineState}
    (hok : aluHandlerOkSg k op cyc = true) (hpc : h.pc = PVSg k) :
    Steps hybridSignImage h 2 cyc
      ((h.setReg .x10 (op.eval (h.getReg .x10) (h.getReg .x11))).setPC SG_PC_VM_WB) := by
  unfold aluHandlerOkSg at hok
  split at hok; case h_2 => cases hok
  rename_i w wj hw hwj
  split at hok; case h_2 => cases hok
  rename_i i off hd hdj
  split at hok; case h_2 => cases hok
  rename_i op' hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨rfl, rfl⟩, htgt⟩ := hok
  have hf1 : fetch hybridSignImage h = some i := by rw [vmSg_fetch_word k w hw h hpc, hd]
  have st1 := Steps.of_micro hf1 hc (show (Micro.alu .x10 op' (.reg .x10) (.reg .x11)).exec h = _ from rfl)
  set h1 := (h.setReg .x10 (op'.eval (h.getReg .x10) (h.getReg .x11))).setPC (h.pc + 4#64)
  have h1_pc : h1.pc = PVSg (k + 1) := by
    change h.pc + 4#64 = PVSg (k + 1)
    rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [PVSg, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have st2 := step_j_at_sg hwj hdj h1_pc htgt
  exact Steps.of_eq (st1.trans st2) rfl rfl

def loadHandlerOkSg (k : Nat) (lk : LoadKind) : Bool :=
  match vmSgCode[k]?, vmSgCode[k + 1]? with
  | some wl, some wj =>
    match decodeInstruction wl, decodeInstruction wj with
    | some il, some (.base (.JAL .x0 off)) =>
      match classify il with
      | some (.load lk' .x10 .x12 0#64) =>
        lk' == lk && instructionCycles il == 1 &&
          PVSg (k + 1) + signExtend21 off == SG_PC_VM_WB
      | _ => false
    | _, _ => false
  | _, _ => false

theorem step_load_op_sg {k : Nat} {lk : LoadKind} {h : MachineState}
    (hok : loadHandlerOkSg k lk = true) (hpc : h.pc = PVSg k)
    (hv : accessValid (h.getReg .x12) lk.width = true) :
    Steps hybridSignImage h 2 2
      ((h.setReg .x10 (lk.read h (h.getReg .x12))).setPC SG_PC_VM_WB) := by
  unfold loadHandlerOkSg at hok
  split at hok; case h_2 => cases hok
  rename_i wl wj hwl hwj
  split at hok; case h_2 => cases hok
  rename_i il off hdl hdj
  split at hok; case h_2 => cases hok
  rename_i lk' hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨rfl, hcyc⟩, htgt⟩ := hok
  have hf1 : fetch hybridSignImage h = some il := by rw [vmSg_fetch_word k wl hwl h hpc, hdl]
  have hm1 : (Micro.load lk' .x10 .x12 0#64).exec h =
      some ((h.setReg .x10 (lk'.read h (h.getReg .x12 + 0#64))).setPC (h.pc + 4#64)) := by
    simp only [Micro.exec, BitVec.add_zero, hv, ↓reduceIte]; rfl
  have st1 := Steps.of_micro hf1 hcl hm1
  rw [hcyc] at st1
  set h1 := (h.setReg .x10 (lk'.read h (h.getReg .x12 + 0#64))).setPC (h.pc + 4#64)
  have h1_pc : h1.pc = PVSg (k + 1) := by
    change h.pc + 4#64 = PVSg (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [PVSg, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have st2 := step_j_at_sg hwj hdj h1_pc htgt
  have hfinal : h1.setPC SG_PC_VM_WB =
      (h.setReg .x10 (lk'.read h (h.getReg .x12))).setPC SG_PC_VM_WB := by
    dsimp only [h1]; rw [BitVec.add_zero]; apply MachineState.ext' <;> rfl
  rw [hfinal] at st2
  exact Steps.of_eq (st1.trans st2) rfl rfl

def storeHandlerOkSg (k : Nat) (sk : StoreKind) : Bool :=
  match vmSgCode[k]?, vmSgCode[k + 1]? with
  | some w, some wj =>
    match decodeInstruction w, decodeInstruction wj with
    | some i, some (.base (.JAL .x0 off)) =>
      match classify i with
      | some (.store sk' .x12 .x11 0#64) =>
        (sk' == sk) && (instructionCycles i == 1) &&
          PVSg (k + 1) + signExtend21 off == SG_PC_VM_FETCH
      | _ => false
    | _, _ => false
  | _, _ => false

theorem step_store_op_sg {k : Nat} {sk : StoreKind} {h : MachineState}
    (hok : storeHandlerOkSg k sk = true) (hpc : h.pc = PVSg k)
    (hv : accessValid (h.getReg .x12) sk.width = true) :
    ∃ h', Steps hybridSignImage h 2 2 h' ∧
      h'.pc = SG_PC_VM_FETCH ∧
      (∀ r : Reg, h'.getReg r = h.getReg r) ∧
      (∀ a : Word, h'.getMem a = (sk.write h (h.getReg .x12) (h.getReg .x11)).getMem a) := by
  unfold storeHandlerOkSg at hok
  split at hok; case h_2 => cases hok
  rename_i w wj hk0 hk1
  split at hok; case h_2 => cases hok
  rename_i i off hdec hdecj
  split at hok; case h_2 => cases hok
  rename_i sk' hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hsk_eq, hcyc⟩, hpcj⟩ := hok; rw [hsk_eq] at hcl
  have hf1 : fetch hybridSignImage h = some i := (vmSg_fetch_word k w hk0 h hpc).trans hdec
  have hm1 : (Micro.store sk .x12 .x11 0#64).exec h =
      some ((sk.write h (h.getReg .x12) (h.getReg .x11)).setPC (h.pc + 4#64)) := by
    simp only [Micro.exec, BitVec.add_zero, hv, ↓reduceIte]; rfl
  have st1 := Steps.of_eq (Steps.of_micro hf1 hcl hm1) rfl hcyc
  set h1 := (sk.write h (h.getReg .x12) (h.getReg .x11)).setPC (h.pc + 4#64)
  have h1_pc : h1.pc = PVSg (k + 1) := by
    change h.pc + 4#64 = PVSg (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [PVSg, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have st2 := step_j_at_sg hk1 hdecj h1_pc hpcj
  have hreg_sw : ∀ (s : MachineState) (a v : Word) (r : Reg), (sk.write s a v).getReg r = s.getReg r := by
    intro s a v r; cases sk <;> simp [StoreKind.write, MachineState.setWord32, MachineState.setHalfword, MachineState.setByte, MachineState.setMem, MachineState.getReg]
  refine ⟨h1.setPC SG_PC_VM_FETCH, Steps.of_eq (st1.trans st2) rfl rfl, rfl,
    fun r => hreg_sw h (h.getReg .x12) (h.getReg .x11) r, fun _ => rfl⟩

def branchHandlerOkSg (k : Nat) (op : CmpOp) : Bool :=
  match vmSgCode[k]?, vmSgCode[k + 1]? with
  | some wb, some wj =>
    match decodeInstruction wb, decodeInstruction wj with
    | some ib, some (.base (.JAL .x0 offj)) =>
      match classify ib with
      | some (.branch op' .x10 .x11 off) =>
        op' == op && instructionCycles ib == 1 &&
          PVSg k + off == SG_PC_VM_BR_TAKEN &&
          PVSg (k + 1) + signExtend21 offj == SG_PC_VM_FETCH
      | _ => false
    | _, _ => false
  | _, _ => false

theorem step_branch_op_sg {k : Nat} {op : CmpOp} {h : MachineState}
    (hok : branchHandlerOkSg k op = true) (hpc : h.pc = PVSg k) :
    if op.eval (h.getReg .x10) (h.getReg .x11) then
      Steps hybridSignImage h 1 1 (h.setPC SG_PC_VM_BR_TAKEN)
    else
      Steps hybridSignImage h 2 2 (h.setPC SG_PC_VM_FETCH) := by
  unfold branchHandlerOkSg at hok
  split at hok; case h_2 => cases hok
  rename_i wb wj hwb hwj
  split at hok; case h_2 => cases hok
  rename_i ib offj hdb hdj
  split at hok; case h_2 => cases hok
  rename_i op' off hcb
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨rfl, hcycb⟩, htgtb⟩, htgtj⟩ := hok
  have hf1 : fetch hybridSignImage h = some ib := by rw [vmSg_fetch_word k wb hwb h hpc, hdb]
  have st1 := Steps.of_micro hf1 hcb (show (Micro.branch op' .x10 .x11 off).exec h = _ from rfl)
  rw [hcycb] at st1
  split_ifs with hcond
  · simp only [hcond, ↓reduceIte, hpc, htgtb] at st1; exact st1
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at st1
    have h1_pc : (h.setPC (h.pc + 4#64)).pc = PVSg (k + 1) := by
      change h.pc + 4#64 = PVSg (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
      simp only [PVSg, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have st2 := step_j_at_sg hwj hdj h1_pc htgtj
    exact Steps.of_eq (st1.trans st2) rfl rfl

def aluSlotSg (b : Nat) : Nat := if b < 9 then 136 + 2 * b else 134 + 2 * b
def loadSlotSg (b : Nat) : Nat := 158 + 2 * (b - 13)
def storeSlotSg (b : Nat) : Nat := if b = 18 then 168 else if b = 19 then 170 else if b = 29 then 172 else 174
def branchSlotSg (b : Nat) : Nat := if b = 30 then 186 else 176 + 2 * (b - 20)

theorem alu_dispatch_ok_sg :
    ∀ b < 12, b ≠ 9 → ∀ op, uopBinOp b = some op →
      ((SG_PC_HANDLERS_BASE + BitVec.ofNat 64 (4 * (vmSgJtab.getD b 0#8).toNat)) &&& ~~~1#64) = PVSg (aluSlotSg b) ∧
      ∃ cyc ≤ 5, aluHandlerOkSg (aluSlotSg b) op cyc = true := by
  intro b hb h9 op hop
  interval_cases b <;> first | exact absurd rfl h9 | (simp only [uopBinOp, Option.some.injEq] at hop; subst hop; refine ⟨by decide, ?_⟩)
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨5, by decide, by decide⟩
  · exact ⟨5, by decide, by decide⟩
  · exact ⟨5, by decide, by decide⟩

theorem load_dispatch_ok_sg :
    ∀ b < 32, ∀ lk : LoadKind, uopLoadKindSg b = some lk →
      ((SG_PC_HANDLERS_BASE + BitVec.ofNat 64 (4 * (vmSgJtab.getD b 0#8).toNat)) &&& ~~~1#64) = PVSg (loadSlotSg b) ∧
      loadHandlerOkSg (loadSlotSg b) lk = true := by
  decide +kernel

theorem store_dispatch_ok_sg :
    ∀ b < 32, ∀ sk : StoreKind, uopStoreKindSg b = some sk →
      ((SG_PC_HANDLERS_BASE + BitVec.ofNat 64 (4 * (vmSgJtab.getD b 0#8).toNat)) &&& ~~~1#64) = PVSg (storeSlotSg b) ∧
      storeHandlerOkSg (storeSlotSg b) sk = true := by
  decide +kernel

theorem branch_dispatch_ok_sg :
    ∀ b < 32, ∀ op : CmpOp, uopCmpOpSg b = some op →
      ((SG_PC_HANDLERS_BASE + BitVec.ofNat 64 (4 * (vmSgJtab.getD b 0#8).toNat)) &&& ~~~1#64) = PVSg (branchSlotSg b) ∧
      branchHandlerOkSg (branchSlotSg b) op = true := by
  decide +kernel

/-! ### 1. Single cold-instruction simulation (`emu_ordinary_step_sg`) -/

theorem emu_ordinary_step_sg {h g g' : MachineState} {i : Instruction}
    (hm : HostMatchesSg h g)
    (hf : fetch coldSignImage g = some i)
    (hs : ordinaryStep g i = some g')
    (hsafe : SafeInstr g i) :
    ∃ h' k c, k ≤ 28 ∧ c ≤ 28 ∧ Steps hybridSignImage h k c h' ∧
      HostMatchesSg h' g' ∧ VmPreserves h h' := by
  obtain ⟨hge, hal, idx, w, hidx_eq, hidx, hw_get, hdec, _⟩ := fetch_cold_spec hf
  have hok := sgUops_ok_get idx hidx
  have hw_eq : coldSgCode[idx]'hidx = w := (List.getElem?_eq_some_iff.mp hw_get).2
  have hdec_at : decodeInstruction (coldSgCode[idx]'hidx) = some i := hw_eq ▸ hdec
  rw [hw_eq] at hok
  set u := sgUops64[idx]'(by rw [sgUops_len]; exact hidx)
  have hne_ecall : i ≠ .base .ECALL := ordinaryStep_ne_ecall hs
  unfold uopOkSg at hok
  rw [hdec] at hok
  have hok' : match classify i with | some m => uopMatchesMicroSg u m | none => false := by
    cases i with
    | base b => cases b <;> first | exact absurd rfl hne_ecall | exact hok
    | word _ _ _ _ => exact hok
    | sraiw _ _ _ => exact hok
  have hpc4_even : (g.pc + 4#64).toNat % 2 = 0 := bv_add_even hm.pcEven (by decide)
  cases hcl : classify i with
  | none => rw [hcl] at hok'; simp at hok'
  | some m =>
    rw [hcl] at hok'; dsimp only at hok'
    have hok := hok'
    have hm_exec : m.exec g = some g' := (classify_sound hcl g).symm.trans hs
    cases m with
    | alu rd op a b =>
      simp only [Micro.exec, Option.some.injEq] at hm_exec; subst hm_exec
      cases a <;> cases b <;> simp [uopMatchesMicroSg] at hok
      case reg.reg rs1 rs2 =>
        obtain ⟨⟨⟨⟨hbop, h9⟩, hnu⟩, hrd⟩, hpair⟩ := hok
        obtain ⟨a, b, hrs1, hrs2, hval⟩ :
            ∃ a b : Reg, uopRs1_8 u = 8 * a.toNat ∧ uopRs2_8 u = 8 * b.toNat ∧
              op.eval (g.getReg a) (g.getReg b) = op.eval (g.getReg rs1) (g.getReg rs2) := by
          rcases hpair with ⟨h1, h2⟩ | ⟨⟨hc, h1⟩, h2⟩
          · exact ⟨rs1, rs2, h1, h2, rfl⟩
          · exact ⟨rs2, rs1, h1, h2, uopCommutative_sound_sg hc _ _⟩
        have hb12 : uopBase u < 12 := by
          unfold uopBinOp at hbop
          match h : uopBase u with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => omega
          | n + 12 => simp [h] at hbop
        obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4, hd_s5,
                hd_a0, hd_a1, _, hd_t3, _, hd_unt, hd_mem⟩ :=
          step_fetch_disp_sg hm ⟨hge, hal, hidx_eq.symm⟩ hidx hrd hrs1 hrs2 (show uopBase u < 32 by omega)
        rw [hnu] at hd_a1; simp only [Bool.false_eq_true, ↓reduceIte] at hd_a1
        obtain ⟨hpc_alu, cyc, hcyc, halu⟩ := alu_dispatch_ok_sg (uopBase u) hb12 h9 op hbop
        rw [hpc_alu] at hd_pc
        have sta := step_alu_op_sg halu hd_pc
        rw [hd_a0, hd_a1, hval] at sta
        set ha := (hd.setReg .x10 (op.eval (g.getReg rs1) (g.getReg rs2))).setPC SG_PC_VM_WB
        obtain ⟨hf', kw, hkw, stw, hmf, hpr⟩ :=
          step_vm_wb_sg (h := ha) hm hpc4_even rfl
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s0)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s1)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s2)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s4)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s5)
            (setReg_x10_setPC_getReg_eq _ _ _)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t3)
            (fun r hr => (setReg_x10_setPC_getReg_ne _ _ _ (by revert hr; cases r <;> decide)).trans (hd_unt r hr))
            hd_mem
        exact ⟨hf', kd + 2 + kw, kd + cyc + kw, by omega, by omega, (std.trans sta).trans stw, hmf, hpr⟩
      case reg.imm rs1 v =>
        obtain ⟨⟨⟨⟨⟨⟨hbop, h9⟩, hu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hok
        have hb12 : uopBase u < 12 := by
          unfold uopBinOp at hbop
          match h : uopBase u with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => omega
          | n + 12 => simp [h] at hbop
        obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4, hd_s5,
                hd_a0, hd_a1, _, hd_t3, _, hd_unt, hd_mem⟩ :=
          step_fetch_disp_sg (rs2 := .x0) hm ⟨hge, hal, hidx_eq.symm⟩ hidx hrd hrs1 hrs2 (show uopBase u < 32 by omega)
        rw [hu, himm] at hd_a1; simp only [↓reduceIte] at hd_a1
        obtain ⟨hpc_alu, cyc, hcyc, halu⟩ := alu_dispatch_ok_sg (uopBase u) hb12 h9 op hbop
        rw [hpc_alu] at hd_pc
        have sta := step_alu_op_sg halu hd_pc
        rw [hd_a0, hd_a1] at sta
        set ha := (hd.setReg .x10 (op.eval (g.getReg rs1) v)).setPC SG_PC_VM_WB
        obtain ⟨hf', kw, hkw, stw, hmf, hpr⟩ :=
          step_vm_wb_sg (h := ha) hm hpc4_even rfl
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s0)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s1)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s2)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s4)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s5)
            (setReg_x10_setPC_getReg_eq _ _ _)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t3)
            (fun r hr => (setReg_x10_setPC_getReg_ne _ _ _ (by revert hr; cases r <;> decide)).trans (hd_unt r hr))
            hd_mem
        exact ⟨hf', kd + 2 + kw, kd + cyc + kw, by omega, by omega, (std.trans sta).trans stw, hmf, hpr⟩
      case imm.imm v v0 =>
        cases op <;> simp at hok
        obtain ⟨⟨⟨⟨⟨⟨hv0, hbase0⟩, hu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hok
        subst hv0
        obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4, hd_s5,
                hd_a0, hd_a1, _, hd_t3, _, hd_unt, hd_mem⟩ :=
          step_fetch_disp_sg (rs1 := .x0) (rs2 := .x0) hm ⟨hge, hal, hidx_eq.symm⟩ hidx hrd hrs1 hrs2 (show uopBase u < 32 by omega)
        rw [hbase0] at hd_pc
        have hd_pc' : hd.pc = PVSg 136 := hd_pc.trans (by decide)
        rw [hu, himm] at hd_a1; simp only [↓reduceIte] at hd_a1
        have sta := step_alu_op_sg (k := 136) (op := .add) (cyc := 2) (by decide) hd_pc'
        have hval : BinOp.eval .add (hd.getReg .x10) (hd.getReg .x11) = v + 0#64 := by
          rw [hd_a0, hd_a1]; simp [BinOp.eval, getReg_x0_eq_zero]
        set ha := (hd.setReg .x10 (BinOp.eval .add (hd.getReg .x10) (hd.getReg .x11))).setPC SG_PC_VM_WB
        obtain ⟨hf', kw, hkw, stw, hmf, hpr⟩ :=
          step_vm_wb_sg (h := ha) hm hpc4_even rfl
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s0)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s1)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s2)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s4)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s5)
            ((setReg_x10_setPC_getReg_eq _ _ _).trans hval)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t3)
            (fun r hr => (setReg_x10_setPC_getReg_ne _ _ _ (by revert hr; cases r <;> decide)).trans (hd_unt r hr))
            hd_mem
        exact ⟨hf', kd + 2 + kw, kd + 2 + kw, by omega, by omega, (std.trans sta).trans stw, hmf, hpr⟩
    | load lk rd rs off =>
      simp only [uopMatchesMicroSg, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
      obtain ⟨⟨⟨⟨⟨hlk, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hok
      simp only [Micro.exec] at hm_exec
      by_cases hv : accessValid (g.getReg rs + off) lk.width = true
      case neg => simp [hv] at hm_exec
      simp only [hv, ↓reduceIte, Option.some.injEq] at hm_exec; subst hm_exec
      have hsafe_addr : SafeWord (g.getReg rs + off) := by
        cases i with
        | base j =>
          cases j <;> simp only [classify, Option.some.injEq, reduceCtorEq] at hcl <;>
            (injection hcl with h1 h2 h3 h4; subst h1 h2 h3 h4; simpa [SafeInstr, memAccess] using hsafe)
        | word _ _ _ _ => simp [classify] at hcl
        | sraiw _ _ _ => simp [classify] at hcl
      have hb32 : uopBase u < 32 := by
        unfold uopLoadKindSg at hlk
        match h : uopBase u with
        | 13 | 14 | 15 | 16 | 17 => omega
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | n + 18 => simp [h] at hlk
      obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4, hd_s5,
              _, _, hd_a2, hd_t3, _, hd_unt, hd_mem⟩ :=
        step_fetch_disp_sg (rs2 := .x0) hm ⟨hge, hal, hidx_eq.symm⟩ hidx hrd hrs1 hrs2 hb32
      rw [himm] at hd_a2
      have hread_eq : lk.read hd (hd.getReg .x12) = lk.read g (g.getReg rs + off) := by
        rw [hd_a2]
        have : lk.read hd (g.getReg rs + off) = lk.read h (g.getReg rs + off) := by
          cases lk <;> simp [LoadKind.read, MachineState.getWord32, MachineState.getHalfword, MachineState.getByte, hd_mem]
        rw [this, hm.read_eq hsafe_addr lk]
      obtain ⟨hpc_ld, hldok⟩ := load_dispatch_ok_sg (uopBase u) hb32 lk hlk
      rw [hpc_ld] at hd_pc
      have hstep_ld := step_load_op_sg hldok hd_pc (by rw [hd_a2]; exact hv)
      set hl := (hd.setReg .x10 (lk.read hd (hd.getReg .x12))).setPC SG_PC_VM_WB
      obtain ⟨hf', kw, hkw, stw, hmf, hpr⟩ :=
        step_vm_wb_sg (h := hl) hm hpc4_even rfl
          ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s0)
          ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s1)
          ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s2)
          ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s4)
          ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s5)
          ((setReg_x10_setPC_getReg_eq _ _ _).trans hread_eq)
          ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t3)
          (fun r hr => (setReg_x10_setPC_getReg_ne _ _ _ (by revert hr; cases r <;> decide)).trans (hd_unt r hr))
          hd_mem
      exact ⟨hf', kd + 2 + kw, kd + 2 + kw, by omega, by omega, (std.trans hstep_ld).trans stw, hmf, hpr⟩
    | store sk rs1 rs2 off =>
      simp only [uopMatchesMicroSg, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
      obtain ⟨⟨⟨⟨⟨hsk, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hok
      have hb32 : uopBase u < 32 := by
        unfold uopStoreKindSg at hsk
        match h : uopBase u with
        | 18 | 19 | 25 | 29 => omega
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
        | 20 | 21 | 22 | 23 | 24 | 26 | 27 | 28 | n + 30 => simp [h] at hsk
      simp only [Micro.exec] at hm_exec
      by_cases hv : accessValid (g.getReg rs1 + off) sk.width = true
      case neg => simp [hv] at hm_exec
      simp only [hv, ↓reduceIte, Option.some.injEq] at hm_exec; subst hm_exec
      have hsafe_addr : SafeWord (g.getReg rs1 + off) := by
        cases i with
        | base j =>
          cases j <;> simp only [classify, Option.some.injEq, reduceCtorEq] at hcl
          all_goals
            (injection hcl with h1 h2 h3 h4
             cases h1 <;> (subst h2 h3 h4; simpa [SafeInstr, memAccess] using hsafe))
        | word _ _ _ _ => simp [classify] at hcl
        | sraiw _ _ _ => simp [classify] at hcl
      obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4, hd_s5,
              _, hd_a1, hd_a2, _, _, hd_unt, hd_mem⟩ :=
        step_fetch_disp_sg (rd := .x0) hm ⟨hge, hal, hidx_eq.symm⟩ hidx hrd hrs1 hrs2 hb32
      obtain ⟨hdisp, hst_ok⟩ := store_dispatch_ok_sg (uopBase u) hb32 sk hsk
      have hd_pc' : hd.pc = PVSg (storeSlotSg (uopBase u)) := hd_pc.trans hdisp
      rw [hnu] at hd_a1; simp only [Bool.false_eq_true, ↓reduceIte] at hd_a1
      rw [himm] at hd_a2
      obtain ⟨hf', st_sw, hf_pc, hf_reg, hf_mem⟩ := step_store_op_sg hst_ok hd_pc' (by rw [hd_a2]; exact hv)
      have hmem_write : ∀ a : Word, hf'.getMem a = (sk.write hd (g.getReg rs1 + off) (g.getReg rs2)).getMem a := fun a => by
        rw [hf_mem a, hd_a2, hd_a1]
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
          rw [hd_mem]; exact hm.memH _ (safeWord_alignToDword hsafe_addr)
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
      refine ⟨hf', kd + 2, kd + 2, by omega, by omega, std.trans st_sw,
        { pc := hf_pc, pcEven := hpc4_even,
          s0 := (hf_reg .x8).trans hd_s0,
          s1 := (hf_reg .x9).trans hd_s1,
          s2 := (hf_reg .x18).trans hd_s2,
          s4 := (hf_reg .x20).trans hd_s4,
          s5 := (hf_reg .x21).trans hd_s5,
          uopsH := fun idx' hi' => by
            have hi_c : idx' < coldSgCode.length := by rw [← sgUops_len]; exact hi'
            have hne : VM_UOPS + BitVec.ofNat 64 (8 * idx') ≠ alignToDword (g.getReg rs1 + off) := by
              intro heq; exact sg_safe_align_ne_uop _ hsafe_addr idx' hi_c (by rw [sg_uop_ptr_align idx' hi_c]; exact heq)
            rw [hwrite_ne' _ hne, hd_mem]; exact hm.uopsH idx' hi',
          regsH := fun r => by
            have hne : VM_REGS + BitVec.ofNat 64 (8 * r.toNat) ≠ alignToDword (g.getReg rs1 + off) := by
              intro heq; exact reg_align_ne_safe _ hsafe_addr r (by rw [reg_ptr_align]; exact heq.symm)
            rw [hwrite_ne' _ hne, hd_mem]
            have hrg : (sk.write g (g.getReg rs1 + off) (g.getReg rs2)).getReg r = g.getReg r := by
              cases sk <;> simp [StoreKind.write, MachineState.setWord32, MachineState.setHalfword, MachineState.setByte, MachineState.setMem, MachineState.getReg]
            rw [hm.regsH r, MachineState.getReg_setPC, hrg],
          memH := fun a hsa => hwrite_eq a hsa },
        ⟨fun r hr => (hf_reg r).trans (hd_unt r hr),
         fun a hna _ => by rw [hwrite_ne' a (safe_align_ne_unsafe _ a hsafe_addr hna), hd_mem]⟩⟩
    | branch op rs1 rs2 off =>
      simp only [uopMatchesMicroSg, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
      obtain ⟨⟨⟨⟨⟨hop, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hok
      simp only [Micro.exec, Option.some.injEq] at hm_exec; subst hm_exec
      have hoff_even : off.toNat % 2 = 0 := sg_branch_even_at hidx hdec_at hcl
      have hb32 : uopBase u < 32 := by
        unfold uopCmpOpSg at hop
        match h : uopBase u with
        | 20 | 21 | 22 | 23 | 24 | 30 => omega
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
        | 18 | 19 | 25 | 26 | 27 | 28 | 29 | n + 31 => simp [h] at hop
      obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4, hd_s5,
              hd_a0, hd_a1, _, hd_t3, hd_t6, hd_unt, hd_mem⟩ :=
        step_fetch_disp_sg (rd := .x0) hm ⟨hge, hal, hidx_eq.symm⟩ hidx hrd hrs1 hrs2 hb32
      rw [hnu] at hd_a1; simp only [Bool.false_eq_true, ↓reduceIte] at hd_a1
      obtain ⟨hpc_br, hbrok⟩ := branch_dispatch_ok_sg (uopBase u) hb32 op hop
      rw [hpc_br] at hd_pc
      have hbr := step_branch_op_sg hbrok hd_pc
      rw [hd_a0, hd_a1] at hbr
      split_ifs at hbr ⊢ with hcond
      · have hbr_even : (g.pc + (uopImm u + 4#64)).toNat % 2 = 0 := by
          rw [himm]; exact bv_add_even hm.pcEven hoff_even
        obtain ⟨hf', stbt, hmf, hpr⟩ :=
          step_vm_br_taken_sg (h := hd.setPC SG_PC_VM_BR_TAKEN) hm hbr_even rfl hd_s0 hd_s1 hd_s2 hd_s4 hd_s5 hd_t6 hd_t3 hd_unt hd_mem
        rw [himm] at hmf
        exact ⟨hf', kd + 3, kd + 3, by omega, by omega,
          Steps.of_eq ((std.trans hbr).trans stbt) (by omega) (by omega), hmf, hpr⟩
      · exact ⟨hd.setPC SG_PC_VM_FETCH, kd + 2, kd + 2, by omega, by omega, std.trans hbr,
          { pc := rfl, pcEven := hpc4_even, s0 := hd_s0, s1 := hd_s1, s2 := hd_s2, s4 := hd_s4, s5 := hd_s5,
            uopsH := fun i hi => (hd_mem _).trans (hm.uopsH i hi),
            regsH := fun r => (hd_mem _).trans (hm.regsH r),
            memH := fun a ha => (hd_mem a).trans (hm.memH a ha) },
          ⟨hd_unt, fun a _ _ => hd_mem a⟩⟩
    | jal rd off =>
      simp only [uopMatchesMicroSg, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
      obtain ⟨⟨⟨⟨⟨hb26, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hok
      simp only [Micro.exec, Option.some.injEq] at hm_exec; subst hm_exec
      have hoff_even : off.toNat % 2 = 0 := sg_jal_even_at hidx hdec_at hcl
      obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4, hd_s5,
              _, _, _, hd_t3, hd_t6, hd_unt, hd_mem⟩ :=
        step_fetch_disp_sg (rs1 := .x0) (rs2 := .x0) hm ⟨hge, hal, hidx_eq.symm⟩ hidx hrd hrs1 hrs2 (show uopBase u < 32 by omega)
      rw [hb26] at hd_pc
      have hd_pc' : hd.pc = PVSg 134 := hd_pc.trans (by decide)
      have stj := vmSgBlk b_sg_h_jal (by decide) hd hd_pc' trivial
      set hj := b_sg_h_jal.res.toState hd
      have hpj : RegsPreserved [.x10] hd hj := SymState.regsPreserved rfl hd _
      have stbt := vmSgBlk b_sg_br_taken (by decide) hj rfl trivial
      set hb := b_sg_br_taken.res.toState hj
      have hpb : RegsPreserved [.x18] hj hb := SymState.regsPreserved rfl hj _
      have hb_s2 : hb.getReg .x18 = g.pc + off := by
        change hd.getReg .x18 + hd.getReg .x31 = g.pc + off
        rw [hd_s2, hd_t6, ← himm, BitVec.add_assoc, BitVec.add_comm 4#64 (uopImm u)]
      obtain ⟨hf', kw, hkw, stw, hmf, hpr⟩ :=
        step_vm_wb_sg (h := hb) hm (bv_add_even hm.pcEven hoff_even) rfl hd_s0 hd_s1 hb_s2 hd_s4 hd_s5 hd_s2 hd_t3
          (fun r hr => (hpb r (by revert hr; cases r <;> decide)).trans ((hpj r (by revert hr; cases r <;> decide)).trans (hd_unt r hr)))
          hd_mem
      exact ⟨hf', kd + 3 + kw, kd + 3 + kw, by omega, by omega, ((std.trans stj).trans stbt).trans stw, hmf, hpr⟩
    | jalr rd rs off =>
      simp only [uopMatchesMicroSg, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
      obtain ⟨⟨⟨⟨⟨hb27, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hok
      simp only [Micro.exec, Option.some.injEq] at hm_exec; subst hm_exec
      obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4, hd_s5,
              _, _, hd_a2, hd_t3, _, hd_unt, hd_mem⟩ :=
        step_fetch_disp_sg (rs2 := .x0) hm ⟨hge, hal, hidx_eq.symm⟩ hidx hrd hrs1 hrs2 (show uopBase u < 32 by omega)
      rw [hb27] at hd_pc
      have hd_pc' : hd.pc = PVSg 188 := hd_pc.trans (by decide)
      have stj := vmSgBlk b_sg_h_jalr (by decide) hd hd_pc' trivial
      set hj := b_sg_h_jalr.res.toState hd
      have hpj : RegsPreserved [.x10, .x18] hd hj := SymState.regsPreserved rfl hd _
      have hj_s2 : hj.getReg .x18 = (g.getReg rs + off) &&& ~~~1#64 := by
        change hd.getReg .x12 &&& 0xfffffffffffffffe#64 = _
        rw [hd_a2, himm]; rfl
      obtain ⟨hf', kw, hkw, stw, hmf, hpr⟩ :=
        step_vm_wb_sg (h := hj) hm (bv_and_not1_even _) rfl hd_s0 hd_s1 hj_s2 hd_s4 hd_s5 hd_s2 hd_t3
          (fun r hr => (hpj r (by revert hr; cases r <;> decide)).trans (hd_unt r hr))
          hd_mem
      exact ⟨hf', kd + 3 + kw, kd + 3 + kw, by omega, by omega, (std.trans stj).trans stw, hmf, hpr⟩

theorem emu_safeSteps_sg {h g g' : MachineState} {k c : Nat}
    (hm : HostMatchesSg h g) (hs : SafeSteps coldSignImage g k c g') :
    ∃ h' k' c', k' ≤ 28 * k ∧ c' ≤ 28 * k ∧ Steps hybridSignImage h k' c' h' ∧
      HostMatchesSg h' g' ∧ VmPreserves h h' := by
  induction hs generalizing h with
  | refl => exact ⟨h, 0, 0, le_rfl, le_rfl, Steps.refl h, hm, VmPreserves.refl h⟩
  | step hf hord hsafe rest ih =>
    rename_i s1 s2 s3 i k0 c0
    obtain ⟨h1, k1, c1, hk1, hc1, st1, hm1, hp1⟩ := emu_ordinary_step_sg hm hf hord hsafe
    obtain ⟨h2, k2, c2, hk2, hc2, st2, hm2, hp2⟩ := ih hm1
    exact ⟨h2, k1 + k2, c1 + c2, by omega, by omega, st1.trans st2, hm2, hp1.trans hp2⟩

/-! ### 1b. Cold `HASH` ecall simulation (`H_ECALL` at `PVSg 191 .. PVSg 196`) -/

theorem emu_ecall_pre_sg {h g : MachineState}
    (hm : HostMatchesSg h g)
    (hf : fetch coldSignImage g = some (.base .ECALL)) :
    ∃ h' k, k ≤ 25 ∧ Steps hybridSignImage h k k h' ∧
      fetch hybridSignImage h' = some (.base .ECALL) ∧
      h'.pc = PVSg 195 ∧
      h'.getReg .x8  = SG_VM_S0 ∧
      h'.getReg .x9  = VM_REGS ∧
      h'.getReg .x18 = g.pc + 4#64 ∧
      h'.getReg .x20 = SG_PC_HANDLERS_BASE ∧
      h'.getReg .x21 = SG_PC_COLD_BASE ∧
      h'.getReg .x5  = g.getReg .x5 ∧
      h'.getReg .x10 = g.getReg .x10 ∧
      h'.getReg .x11 = g.getReg .x11 ∧
      h'.getReg .x12 = g.getReg .x12 ∧
      (∀ r ∈ vmUntouchedHostRegs, h'.getReg r = h.getReg r) ∧
      (∀ a, h'.getMem a = h.getMem a) := by
  obtain ⟨hge, hal, idx, w, hidx_eq, hidx, hw_get, hdec, _⟩ := fetch_cold_spec hf
  have hok := sgUops_ok_get idx hidx
  have hw_eq : coldSgCode[idx]'hidx = w := (List.getElem?_eq_some_iff.mp hw_get).2
  rw [hw_eq] at hok
  unfold uopOkSg at hok
  rw [hdec] at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hop, hrd⟩, hrs1⟩, hrs2⟩, _⟩ := hok
  have hbase : uopBase (sgUops64[idx]'(by rw [sgUops_len]; exact hidx)) = 28 := by
    unfold uopBase; rw [hop]
  obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4, hd_s5,
          _, _, _, _, _, hd_unt, hd_mem⟩ :=
    step_fetch_disp_sg (rd := .x0) (rs1 := .x0) (rs2 := .x0) hm ⟨hge, hal, hidx_eq.symm⟩ hidx hrd hrs1 hrs2 (by rw [hbase]; decide)
  rw [hbase] at hd_pc
  have hd_pc' : hd.pc = PVSg 191 := hd_pc.trans (by decide)
  have hobl : b_sg_h_ecall_ld.res.obligs hd := by
    simp only [Result.obligs, b_sg_h_ecall_ld.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hd_s1]
    exact ⟨reg_ptr_valid .x12, reg_ptr_valid .x11, reg_ptr_valid .x10, reg_ptr_valid .x5⟩
  have ste := vmSgBlk b_sg_h_ecall_ld (by decide) hd hd_pc' hobl
  set he := b_sg_h_ecall_ld.res.toState hd
  have hpe : RegsPreserved [.x5, .x10, .x11, .x12] hd he := SymState.regsPreserved rfl hd _
  have hfe : fetch hybridSignImage he = some (.base .ECALL) := by
    rw [vmSg_fetch_word 195 0x00000073#32 (by decide) he rfl]; rfl
  refine ⟨he, kd + 4, by omega, std.trans ste, hfe, rfl,
    hd_s0, hd_s1, hd_s2, hd_s4, hd_s5, ?_, ?_, ?_, ?_,
    fun r hr => (hpe r (by revert hr; cases r <;> decide)).trans (hd_unt r hr), hd_mem⟩
  · change hd.getMem (hd.getReg .x9 + 40#64) = _; rw [hd_s1, hd_mem]; exact hm.regsH .x5
  · change hd.getMem (hd.getReg .x9 + 80#64) = _; rw [hd_s1, hd_mem]; exact hm.regsH .x10
  · change hd.getMem (hd.getReg .x9 + 88#64) = _; rw [hd_s1, hd_mem]; exact hm.regsH .x11
  · change hd.getMem (hd.getReg .x9 + 96#64) = _; rw [hd_s1, hd_mem]; exact hm.regsH .x12

theorem emu_hash_post_sg {h h0 g : MachineState} (ans : BitVec 256)
    (hm : HostMatchesSg h0 g)
    (hpc : h.pc = PVSg 195)
    (hs0 : h.getReg .x8  = SG_VM_S0)
    (hs1 : h.getReg .x9  = VM_REGS)
    (hs2 : h.getReg .x18 = g.pc + 4#64)
    (hs4 : h.getReg .x20 = SG_PC_HANDLERS_BASE)
    (hs5 : h.getReg .x21 = SG_PC_COLD_BASE)
    (ha2 : h.getReg .x12 = g.getReg .x12)
    (hunt : ∀ r ∈ vmUntouchedHostRegs, h.getReg r = h0.getReg r)
    (hmem : ∀ a, h.getMem a = h0.getMem a)
    (hv : hashArgumentsValid g = true)
    (hsafe : SafeHash g) :
    ∃ h', Steps hybridSignImage (writeHash h ans) 1 1 h' ∧
      HostMatchesSg h' (writeHash g ans) ∧ VmPreserves h0 h' := by
  have hpc' : (writeHash h ans).pc = PVSg 196 := by
    change h.pc + 4#64 = PVSg 196; rw [hpc]; decide
  have stj := vmSgBlk b_sg_h_ecall_j (by decide) (writeHash h ans) hpc' trivial
  have hdst_rng : (g.getReg .x12).toNat + 32 ≤ MEMORY_BYTES := by
    unfold hashArgumentsValid rangeValid at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.2
  have hdst_safe : ∀ j < 4, SafeWord (g.getReg .x12 + BitVec.ofNat 64 (8 * j)) := by
    intro j hj
    unfold SafeWord
    have hto : (g.getReg .x12 + BitVec.ofNat 64 (8 * j)).toNat = (g.getReg .x12).toNat + 8 * j := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES] at hdst_rng ⊢; omega
    rw [hto]; rcases hsafe.2 with h1 | h2 <;> omega
  have hwrite_ne : ∀ a : Word, (∀ j < 4, a ≠ g.getReg .x12 + BitVec.ofNat 64 (8 * j)) →
      (writeHash h ans).getMem a = h0.getMem a := by
    intro a hne
    unfold writeHash; rw [MachineState.getMem_setPC, ha2]
    have hstep : ∀ (st : MachineState) (base : Word) (ws : List Word),
        (∀ j < ws.length, a ≠ base + BitVec.ofNat 64 (8 * j)) →
        (st.writeWords base ws).getMem a = st.getMem a := by
      intro st base ws
      induction ws generalizing st base with
      | nil => intro _; rfl
      | cons w ws ih =>
        intro hne'
        simp only [MachineState.writeWords]
        rw [ih _ (base + 8) (fun j hj => by
          have := hne' (j + 1) (by simp; omega)
          have heq : base + 8 + BitVec.ofNat 64 (8 * j) = base + BitVec.ofNat 64 (8 * (j + 1)) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [heq]; exact this)]
        exact setMem_getMem_ne _ _ (by simpa using hne' 0 (by simp))
    rw [hstep h (g.getReg .x12) _ (by simpa using hne), hmem a]
  have hwrite_eq : ∀ a : Word, SafeWord a → (writeHash h ans).getMem a = (writeHash g ans).getMem a := by
    intro a ha
    unfold writeHash; rw [MachineState.getMem_setPC, MachineState.getMem_setPC, ha2]
    have hstep : ∀ (st1 st2 : MachineState) (base : Word) (ws : List Word),
        st1.getMem a = st2.getMem a →
        (st1.writeWords base ws).getMem a = (st2.writeWords base ws).getMem a := by
      intro st1 st2 base ws hbase
      induction ws generalizing st1 st2 base with
      | nil => exact hbase
      | cons w ws ih =>
        simp only [MachineState.writeWords]
        apply ih
        by_cases heq : a = base
        · subst heq; simp [MachineState.setMem, MachineState.getMem]
        · rw [setMem_getMem_ne _ _ heq, setMem_getMem_ne _ _ heq, hbase]
    exact hstep h g (g.getReg .x12) _ ((hmem a).trans (hm.memH a ha))
  have hpc4_even : (g.pc + 4#64).toNat % 2 = 0 := bv_add_even hm.pcEven (by decide)
  set h' := b_sg_h_ecall_j.res.toState (writeHash h ans)
  have h'_reg : ∀ r : Reg, h'.getReg r = h.getReg r := fun r => by
    have h1 : h'.getReg r = (writeHash h ans).getReg r := by cases r <;> rfl
    exact h1.trans (writeHash_getReg h ans r)
  have h'_mem : ∀ a, h'.getMem a = (writeHash h ans).getMem a := fun _ => rfl
  refine ⟨h', stj,
    { pc := rfl, pcEven := hpc4_even,
      s0 := (h'_reg .x8).trans hs0,
      s1 := (h'_reg .x9).trans hs1,
      s2 := (h'_reg .x18).trans hs2,
      s4 := (h'_reg .x20).trans hs4,
      s5 := (h'_reg .x21).trans hs5,
      uopsH := fun i hi => by
        have hlen := coldSgCode_len
        have hi_c : i < coldSgCode.length := by rw [← sgUops_len]; exact hi
        have hne : ∀ j < 4, VM_UOPS + BitVec.ofNat 64 (8 * i) ≠ g.getReg .x12 + BitVec.ofNat 64 (8 * j) := by
          intro j hj heq
          have h1 := hdst_safe j hj; rw [← heq] at h1
          unfold SafeWord VM_LO VM_HI VM_UOPS at h1; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
        exact (h'_mem _).trans ((hwrite_ne _ hne).trans (hm.uopsH i hi)),
      regsH := fun r => by
        have hne : ∀ j < 4, VM_REGS + BitVec.ofNat 64 (8 * r.toNat) ≠ g.getReg .x12 + BitVec.ofNat 64 (8 * j) := by
          intro j hj heq
          have h1 := hdst_safe j hj; rw [← heq] at h1
          have hr : r.toNat < 32 := by cases r <;> decide
          unfold SafeWord VM_LO VM_HI VM_REGS at h1; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
        rw [writeHash_getReg]; exact (h'_mem _).trans ((hwrite_ne _ hne).trans (hm.regsH r)),
      memH := fun a ha => (h'_mem a).trans (hwrite_eq a ha) },
    ⟨fun r hr => (h'_reg r).trans (hunt r hr),
     fun a hna _ => (h'_mem a).trans (hwrite_ne a fun j hj heq => hna (heq ▸ hdst_safe j hj))⟩⟩

/-! ### 2. Native escape trampoline (`VM_FETCH` -> `VM_NATIVE_CALL` ... `VM_NATIVE_RET`) -/

/-- Entering `VM_NATIVE_CALL` from `VM_FETCH` when `g.pc < SG_PC_COLD_BASE`. -/
theorem step_enter_native_sg {h g : MachineState}
    (hm : HostMatchesSg h g) (hlt : g.pc.toNat < SG_PC_COLD_BASE.toNat) :
    ∃ h_nat, Steps hybridSignImage h 15 15 h_nat ∧
      h_nat.pc = g.pc ∧
      h_nat.getReg .x1 = SG_PC_VM_NATIVE_RET ∧
      h_nat.getReg .x2 = g.getReg .x2 ∧
      h_nat.getReg .x3 = g.getReg .x3 ∧
      h_nat.getReg .x4 = g.getReg .x4 ∧
      (∀ r ∈ nativeInRegs, h_nat.getReg r = g.getReg r) ∧
      h_nat.getReg .x8  = SG_VM_S0 ∧
      h_nat.getReg .x9  = VM_REGS ∧
      h_nat.getReg .x20 = SG_PC_HANDLERS_BASE ∧
      h_nat.getReg .x21 = SG_PC_COLD_BASE ∧
      (∀ r ∈ vmUntouchedHostRegs, h_nat.getReg r = h.getReg r) ∧
      (∀ a, h_nat.getMem a = h.getMem a) := by
  have st0 := vmSgBlk b_sg_fetch_chk (by decide) h hm.pc trivial
  set h0 := b_sg_fetch_chk.res.toState h
  have h0_pc : h0.pc = PVSg 197 := by
    change (if (h.getReg .x18).ult (h.getReg .x21) then SG_PC_VM_NATIVE_CALL else PVSg 111) = PVSg 197
    rw [hm.s2, hm.s5]
    have ht : g.pc.ult SG_PC_COLD_BASE = true := by simp only [BitVec.ult, decide_eq_true_eq]; exact hlt
    rw [ht]; decide
  have h0_reg : ∀ r : Reg, h0.getReg r = h.getReg r := fun r => by cases r <;> rfl
  have h0_mem : ∀ a, h0.getMem a = h.getMem a := fun _ => rfl
  have hobl : b_sg_nat_call.res.obligs h0 := by
    simp only [Result.obligs, b_sg_nat_call.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h0_reg, hm.s1]
    exact ⟨reg_ptr_valid .x17, reg_ptr_valid .x16, reg_ptr_valid .x15, reg_ptr_valid .x14,
           reg_ptr_valid .x13, reg_ptr_valid .x12, reg_ptr_valid .x11, reg_ptr_valid .x10,
           reg_ptr_valid .x24, reg_ptr_valid .x4, reg_ptr_valid .x3, reg_ptr_valid .x2⟩
  have st1 := vmSgBlk b_sg_nat_call (by decide) h0 h0_pc hobl
  set h1 := b_sg_nat_call.res.toState h0
  have hp1 : RegsPreserved [.x1, .x2, .x3, .x4, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x24] h0 h1 :=
    SymState.regsPreserved rfl h0 _
  refine ⟨h1, st0.trans st1, ?_, rfl, ?_, ?_, ?_, ?_,
    (hp1 .x8 (by decide)).trans ((h0_reg .x8).trans hm.s0),
    (hp1 .x9 (by decide)).trans ((h0_reg .x9).trans hm.s1),
    (hp1 .x20 (by decide)).trans ((h0_reg .x20).trans hm.s4),
    (hp1 .x21 (by decide)).trans ((h0_reg .x21).trans hm.s5),
    fun r hr => (hp1 r (by revert hr; cases r <;> decide)).trans (h0_reg r),
    fun _ => rfl⟩
  · change h0.getReg .x18 &&& 0xfffffffffffffffe#64 = g.pc
    rw [h0_reg, hm.s2]
    exact bv_and_not_one_of_even hm.pcEven
  · change h0.getMem (h0.getReg .x9 + 16#64) = _; rw [h0_reg, h0_mem, hm.s1]; exact hm.regsH .x2
  · change h0.getMem (h0.getReg .x9 + 24#64) = _; rw [h0_reg, h0_mem, hm.s1]; exact hm.regsH .x3
  · change h0.getMem (h0.getReg .x9 + 32#64) = _; rw [h0_reg, h0_mem, hm.s1]; exact hm.regsH .x4
  · intro r hr
    simp only [nativeInRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change h0.getMem (h0.getReg .x9 + 80#64) = _; rw [h0_reg, h0_mem, hm.s1]; exact hm.regsH .x10
    · change h0.getMem (h0.getReg .x9 + 88#64) = _; rw [h0_reg, h0_mem, hm.s1]; exact hm.regsH .x11
    · change h0.getMem (h0.getReg .x9 + 96#64) = _; rw [h0_reg, h0_mem, hm.s1]; exact hm.regsH .x12
    · change h0.getMem (h0.getReg .x9 + 104#64) = _; rw [h0_reg, h0_mem, hm.s1]; exact hm.regsH .x13
    · change h0.getMem (h0.getReg .x9 + 112#64) = _; rw [h0_reg, h0_mem, hm.s1]; exact hm.regsH .x14
    · change h0.getMem (h0.getReg .x9 + 120#64) = _; rw [h0_reg, h0_mem, hm.s1]; exact hm.regsH .x15
    · change h0.getMem (h0.getReg .x9 + 128#64) = _; rw [h0_reg, h0_mem, hm.s1]; exact hm.regsH .x16
    · change h0.getMem (h0.getReg .x9 + 136#64) = _; rw [h0_reg, h0_mem, hm.s1]; exact hm.regsH .x17
    · change h0.getMem (h0.getReg .x9 + 192#64) = _; rw [h0_reg, h0_mem, hm.s1]; exact hm.regsH .x24

/-- Returning from a native escape call at `SG_PC_VM_NATIVE_RET` back to `SG_PC_VM_FETCH`. -/
theorem step_return_native_sg {h g t_nat : MachineState}
    (hm : HostMatchesSg h g)
    (hpc : t_nat.pc = SG_PC_VM_NATIVE_RET)
    (hs0 : t_nat.getReg .x8  = SG_VM_S0)
    (hs1 : t_nat.getReg .x9  = VM_REGS)
    (hs4 : t_nat.getReg .x20 = SG_PC_HANDLERS_BASE)
    (hs5 : t_nat.getReg .x21 = SG_PC_COLD_BASE)
    (hunt : ∀ r ∈ vmUntouchedHostRegs, t_nat.getReg r = h.getReg r)
    (hvm : ∀ a : Word, ¬SafeWord a → t_nat.getMem a = h.getMem a) :
    ∃ h', Steps hybridSignImage t_nat 8 8 h' ∧
      HostMatchesSg h' (guestAfterNativeS8 g t_nat) ∧ VmPreserves h h' := by
  have hobl : b_sg_nat_ret.res.obligs t_nat := by
    simp only [Result.obligs, b_sg_nat_ret.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1]
    exact ⟨reg_ptr_valid .x1, reg_ptr_valid .x24, reg_ptr_valid .x17, reg_ptr_valid .x12, reg_ptr_valid .x11, reg_ptr_valid .x10⟩
  have st := vmSgBlk b_sg_nat_ret (by decide) t_nat hpc hobl
  set h' := b_sg_nat_ret.res.toState t_nat
  have hp : RegsPreserved [.x18] t_nat h' := SymState.regsPreserved rfl t_nat _
  have hmem : ∀ a : Word, h'.getMem a =
      if a = VM_REGS + 192#64 then t_nat.getReg .x24
      else if a = VM_REGS + 136#64 then t_nat.getReg .x17
      else if a = VM_REGS + 96#64 then t_nat.getReg .x12
      else if a = VM_REGS + 88#64 then t_nat.getReg .x11
      else if a = VM_REGS + 80#64 then t_nat.getReg .x10
      else t_nat.getMem a := fun a => by
    change (if a = t_nat.getReg .x9 + 192#64 then t_nat.getReg .x24
            else if a = t_nat.getReg .x9 + 136#64 then t_nat.getReg .x17
            else if a = t_nat.getReg .x9 + 96#64 then t_nat.getReg .x12
            else if a = t_nat.getReg .x9 + 88#64 then t_nat.getReg .x11
            else if a = t_nat.getReg .x9 + 80#64 then t_nat.getReg .x10
            else t_nat.getMem a) = _
    rw [hs1]
  have hne_out : ∀ a : Word, (a.toNat < 0xe08050 ∨ 0xe080c8 ≤ a.toNat) → h'.getMem a = t_nat.getMem a := fun a ha => by
    rw [hmem, if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide),
      if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide),
      if_neg (by rintro rfl; revert ha; decide)]
  have hvm_x1 : ¬SafeWord (VM_REGS + 8#64) := by unfold SafeWord VM_LO VM_HI VM_REGS; decide
  refine ⟨h', st,
    { pc := rfl,
      pcEven := bv_and_not1_even _,
      s0 := (hp .x8 (by decide)).trans hs0,
      s1 := (hp .x9 (by decide)).trans hs1,
      s2 := by
        simp only [h', Result.toState_getReg, RegFile.get, b_sg_nat_ret.res, E.eval, BinOp.eval,
          Addr.eval, memEval, hs1]
        rw [hvm _ hvm_x1]
        have h1eq := hm.regsH .x1
        rw [show VM_REGS + BitVec.ofNat 64 (8 * Reg.x1.toNat) = 0xe08008#64 from rfl] at h1eq
        exact congrArg (· &&& ~~~1#64) h1eq,
      s4 := (hp .x20 (by decide)).trans hs4,
      s5 := (hp .x21 (by decide)).trans hs5,
      uopsH := fun i hi => by
        have hi_c : i < coldSgCode.length := by rw [← sgUops_len]; exact hi
        have hlen := coldSgCode_len
        have hlt : (VM_UOPS + BitVec.ofNat 64 (8 * i)).toNat < 0xe08050 := by
          simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hns : ¬SafeWord (VM_UOPS + BitVec.ofNat 64 (8 * i)) := by
          unfold SafeWord VM_LO VM_HI VM_UOPS; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hne_out _ (Or.inl hlt), hvm _ hns]; exact hm.uopsH i hi,
      regsH := fun r => by
        rw [hmem]
        have hns : ¬SafeWord (VM_REGS + BitVec.ofNat 64 (8 * r.toNat)) := by
          have hr : r.toNat < 32 := by cases r <;> decide
          unfold SafeWord VM_LO VM_HI VM_REGS; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        by_cases h24 : r = .x24
        · subst h24; rw [if_pos (by decide), guestAfterNativeS8_getReg_out g t_nat (Or.inr rfl)]
        · by_cases h17 : r = .x17
          · subst h17; rw [if_neg (by decide), if_pos (by decide), guestAfterNativeS8_getReg_out g t_nat (Or.inl (by decide))]
          · by_cases h12 : r = .x12
            · subst h12; rw [if_neg (by decide), if_neg (by decide), if_pos (by decide), guestAfterNativeS8_getReg_out g t_nat (Or.inl (by decide))]
            · by_cases h11 : r = .x11
              · subst h11; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide), guestAfterNativeS8_getReg_out g t_nat (Or.inl (by decide))]
              · by_cases h10 : r = .x10
                · subst h10; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide), guestAfterNativeS8_getReg_out g t_nat (Or.inl (by decide))]
                · have hnot : r ∉ nativeOutRegs ∧ r ≠ .x24 := by
                    refine ⟨?_, h24⟩
                    simp only [nativeOutRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨h10, h11, h12, h17⟩
                  have h24n : Reg.x24.toNat = 24 := rfl
                  have h17n : Reg.x17.toNat = 17 := rfl
                  have h12n : Reg.x12.toNat = 12 := rfl
                  have h11n : Reg.x11.toNat = 11 := rfl
                  have h10n : Reg.x10.toNat = 10 := rfl
                  rw [if_neg (fun heq => h24 (Reg.toNat_inj (by
                        have hto := congrArg BitVec.toNat heq; have hr : r.toNat < 32 := by cases r <;> decide
                        simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega))),
                      if_neg (fun heq => h17 (Reg.toNat_inj (by
                        have hto := congrArg BitVec.toNat heq; have hr : r.toNat < 32 := by cases r <;> decide
                        simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega))),
                      if_neg (fun heq => h12 (Reg.toNat_inj (by
                        have hto := congrArg BitVec.toNat heq; have hr : r.toNat < 32 := by cases r <;> decide
                        simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega))),
                      if_neg (fun heq => h11 (Reg.toNat_inj (by
                        have hto := congrArg BitVec.toNat heq; have hr : r.toNat < 32 := by cases r <;> decide
                        simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega))),
                      if_neg (fun heq => h10 (Reg.toNat_inj (by
                        have hto := congrArg BitVec.toNat heq; have hr : r.toNat < 32 := by cases r <;> decide
                        simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega))),
                      hvm _ hns, hm.regsH r, guestAfterNativeS8_getReg_other g t_nat hnot],
      memH := fun a ha => by
        rw [hne_out a (by unfold SafeWord VM_LO VM_HI at ha; omega)]
        simp only [MachineState.getMem, guestAfterNativeS8, safeWordBool_iff.mpr ha, ↓reduceIte] },
    ⟨fun r hr => (hp r (by revert hr; cases r <;> decide)).trans (hunt r hr),
     fun a hna hout => by rw [hne_out a (by omega), hvm a hna]⟩⟩

/-! ### 3. Lifting `HybridSimRun0` and `HybridSimRun` to `SimRun hybridSignImage` -/

private theorem simRun0_bind_var {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ M : Nat} {m₂ : MachineState → α → ExecCost → Nat}
    {P₁ : MachineState → α → ExecCost → Prop}
    {P₂ : MachineState → α → ExecCost → MachineState → β → ExecCost → Prop}
    (h₁ : SimRun0 image s ideal₁ m₁ P₁) (hm : m₁ ≤ M)
    (hbound : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ → c₁.steps + m₂ t a c₁ ≤ M)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
      SimRun0 image t (ideal₂ a) (m₂ t a c₁) (P₂ t a c₁)) :
    SimRun0 image s (ideal₁ >>= ideal₂) M
      (fun u b c => ∃ t a c₁ c₂, P₁ t a c₁ ∧ c₁.steps ≤ m₁ ∧
        P₂ t a c₁ u b c₂ ∧ c₂.steps ≤ m₂ t a c₁ ∧ c = c₁.add c₂) := by
  intro fuel hfuel γ cont R hcont
  rw [bind_assoc]
  apply h₁ fuel (by omega) (fun a => ideal₂ a >>= cont) R
  intro t a c₁ hp₁ hst₁
  have hbm := hbound t a c₁ hp₁ hst₁
  apply h₂ t a c₁ hp₁ hst₁ (fuel - c₁.steps) (by omega) cont
    (fun e b tailBlks tailCalls =>
      R (e.charge c₁.cycles c₁.blocks) b (c₁.blocks + tailBlks) (c₁.calls + tailCalls))
  intro u b c₂ hp₂ hst₂
  have hc := hcont u b (c₁.add c₂) ⟨t, a, c₁, c₂, hp₁, hst₁, hp₂, hst₂, rfl⟩
    (by simp [ExecCost.add]; omega)
  rw [Nat.sub_sub]
  refine hc.conseq ?_
  intro e g tailBlks tailCalls hr
  simpa [ExecCost.add, charge_charge, Nat.add_assoc] using hr

private theorem simRun0_ghost {image : Image} {s : MachineState} {α γ : Type} (g0 : γ)
    {y : OracleComp HashSpec (α × γ)} {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (h : SimRun0 image s (Prod.fst <$> y) m (fun t a c => P t a c ∧ Out (Prod.fst <$> y) a)) :
    SimRun0 image s y m (fun t x c => P t x.1 c ∧ Out y x) := by
  intro fuel hfuel β cont R hcont
  classical
  have ex : ∀ a, Out (Prod.fst <$> y) a → ∃ g, Out y (a, g) := fun a ha => ha (fun a => ∃ g, Out y (a, g)) <| by
    rw [map_eq_bind_pure_comp]; exact (Out.all y).bind fun x hx => (show ∃ g, Out y (x.1, g) from ⟨x.2, hx⟩)
  obtain ⟨f, hf1, hf2⟩ : ∃ f : α → γ → γ, (∀ a g, Out (Prod.fst <$> y) a → Out y (a, f a g)) ∧ ∀ a g, Out y (a, g) → f a g = g :=
    ⟨fun a g => if Out y (a, g) then g else if h : ∃ g, Out y (a, g) then h.choose else g, fun a g ha => by
      dsimp only; split_ifs with h1 h2
      · exact h1
      · exact h2.choose_spec
      · exact absurd (ex a ha) h2, fun a g h => if_pos h⟩
  rw [← PathInv.congr (f := fun b => cont (b.1, f b.1 b.2)) ((Out.all y).mono fun b hb => by rw [hf2 b.1 b.2 hb])]
  exact execSim_ghost_base g0 (fun b => cont (b.1, f b.1 b.2)) y R _ fun g =>
    h fuel hfuel (fun a => cont (a, f a g)) R fun t a c ⟨hp, ho⟩ hst =>
      hcont t (a, f a g) c ⟨hp, hf1 a g ho⟩ hst

theorem HybridSimRun0.emulate {g : MachineState} {α : Type} {comp : OracleComp HashSpec α}
    {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (hr : HybridSimRun0 g comp m P) :
    ∀ {h : MachineState}, HostMatchesSg h g →
      SimRun0 hybridSignImage h comp m (fun h' a c =>
        ∃ g' c', HostMatchesSg h' g' ∧ VmPreserves h h' ∧ P g' a c' ∧ c'.steps ≤ m ∧
          c.steps ≤ c'.steps ∧ c.cycles ≤ c'.cycles ∧ c.blocks = c'.blocks ∧ c.calls = c'.calls) := by
  induction hr with
  | of_steps_val val hsteps =>
    intro h hm
    obtain ⟨h', k', c', hk', hc', st, hm', hpr⟩ := emu_safeSteps_sg hm hsteps
    refine SimRun0.conseq (SimRun0.of_steps_val val st) hk' ?_
    rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
    exact ⟨_, _, hm', hpr, ⟨rfl, rfl, rfl⟩, le_rfl, hk', hc', rfl, rfl⟩
  | of_hash hf ht0 hv hsafe hq =>
    rename_i g0 q0
    intro h hm
    obtain ⟨he, kpre, hkpre, stpre, hfe, hpe, hs0, hs1, hs2, hs4, hs5, ht0e, ha0e, ha1e, ha2e, hunt, hmem⟩ :=
      emu_ecall_pre_sg hm hf
    have hv_e : hashArgumentsValid he = true := by
      unfold hashArgumentsValid at hv ⊢; rw [ha0e, ha1e, ha2e]; exact hv
    have hq_e : hashInput he = q0 := by
      rw [← hq]
      have hrng : (g0.getReg .x10).toNat + (g0.getReg .x11).toNat ≤ MEMORY_BYTES := by
        unfold hashArgumentsValid rangeValid at hv
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.1.1.2
      have hdiv : 64 * ((g0.getReg .x11).toNat / 64 - 1 + 1) = (g0.getReg .x11).toNat := by
        unfold hashArgumentsValid at hv
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hv; omega
      have hrb : readBuffer he (g0.getReg .x10).toNat (64 * ((g0.getReg .x11).toNat / 64 - 1 + 1)) =
          readBuffer g0 (g0.getReg .x10).toNat (64 * ((g0.getReg .x11).toNat / 64 - 1 + 1)) := by
        unfold readBuffer; congr 1; apply Finset.sum_congr rfl
        intro i hi
        have hi_lt : i < (g0.getReg .x11).toNat := by rw [← hdiv]; exact Finset.mem_range.mp hi
        have hba : (g0.getReg .x10).toNat + i < MEMORY_BYTES := by omega
        have hsafe_b : SafeWord (alignToDword (BitVec.ofNat 64 ((g0.getReg .x10).toNat + i))) := by
          unfold SafeWord
          have hal : (alignToDword (BitVec.ofNat 64 ((g0.getReg .x10).toNat + i))).toNat =
              ((g0.getReg .x10).toNat + i) - ((g0.getReg .x10).toNat + i) % 8 := by
            rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hba; omega)]
          rw [hal]; rcases hsafe.1 with h1 | h2
          · dsimp only [VM_LO, VM_HI] at h1 ⊢; omega
          · dsimp only [VM_LO, VM_HI] at h2 ⊢; omega
        simp only [MachineState.getByte, hmem, hm.memH _ hsafe_b]
      unfold hashInput; dsimp only
      have h10 : (he.getReg .x10).toNat = (g0.getReg .x10).toNat := congrArg BitVec.toNat ha0e
      have h11 : (he.getReg .x11).toNat = (g0.getReg .x11).toNat := congrArg BitVec.toNat ha1e
      generalize (he.getReg .x10).toNat = a10 at h10 ⊢
      generalize (he.getReg .x11).toNat = a11 at h11 ⊢
      subst h10 h11
      exact congrArg (fun b => (⟨(g0.getReg .x11).toNat / 64 - 1, b⟩ : Query)) hrb
    have sh := SimRun0.of_hash (image := hybridSignImage) hfe (ht0e.trans ht0) hv_e hq_e
    have hpre := SimRun0.steps_then stpre sh
    refine (hpre.then_steps_var (M := 1) (Q := fun h' a c =>
      ∃ (g' : MachineState) (c' : ExecCost), HostMatchesSg h' g' ∧ VmPreserves h h' ∧
        (g' = writeHash g0 a ∧ c' = ⟨28, 28 + ORACLE_QUERY_RISCV_CYCLES * q0.blocks, q0.blocks, 1⟩) ∧
        c'.steps ≤ 28 ∧ c.steps ≤ c'.steps ∧ c.cycles ≤ c'.cycles ∧ c.blocks = c'.blocks ∧ c.calls = c'.calls) ?_).conseq (by omega) (fun _ _ _ h _ => h)
    rintro _ ans c ⟨c1, ⟨rfl, rfl⟩, _, rfl⟩ _
    obtain ⟨h', stpost, hm', hpr'⟩ := emu_hash_post_sg ans hm hpe hs0 hs1 hs2 hs4 hs5 ha2e hunt hmem hv hsafe
    exact ⟨1, 1, h', le_rfl, stpost, writeHash g0 ans,
      ⟨28, 28 + ORACLE_QUERY_RISCV_CYCLES * q0.blocks, q0.blocks, 1⟩, hm', hpr', ⟨rfl, rfl⟩,
      le_rfl, by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, by simp [ExecCost.add], by simp [ExecCost.add]⟩
  | nativeCall hnat hrun =>
    rename_i g0 α comp k_nat P
    intro h hm
    obtain ⟨h_nat, st_in, hp_n, h1_n, h2_n, h3_n, h4_n, hin_n, hs0_n, hs1_n, hs4_n, hs5_n, hunt_n, hmem_n⟩ :=
      step_enter_native_sg hm hnat
    have hrn := (hrun h_nat hp_n h1_n h2_n h3_n h4_n hin_n (fun a ha => (hmem_n a).trans (hm.memH a ha))).conseq le_rfl
      (fun t a c hq hst => And.intro hq hst)
    have hpre := SimRun0.steps_then st_in hrn
    refine (hpre.then_steps_var (M := 8) (Q := fun h' a c =>
      ∃ g' c', HostMatchesSg h' g' ∧ VmPreserves h h' ∧ P g' a c' ∧ c'.steps ≤ k_nat + 24 ∧
        c.steps ≤ c'.steps ∧ c.cycles ≤ c'.cycles ∧ c.blocks = c'.blocks ∧ c.calls = c'.calls) ?_).conseq (by omega) (fun _ _ _ h _ => h)
    rintro t_nat a c ⟨c_n, ⟨⟨htp, htr, hvm, hp_post⟩, hcn_le⟩, _, rfl⟩ _
    obtain ⟨h', st_ret, hm', hpr'⟩ := step_return_native_sg hm htp
      ((htr .x8 (by decide)).trans hs0_n)
      ((htr .x9 (by decide)).trans hs1_n)
      ((htr .x20 (by decide)).trans hs4_n)
      ((htr .x21 (by decide)).trans hs5_n)
      (fun r hr => (htr r (by revert hr; cases r <;> decide)).trans (hunt_n r hr))
      (fun a ha => (hvm a ha).trans (hmem_n a))
    rw [guestAfterNativeS8_eq g0 t_nat ((htr .x24 (by decide)).trans (hin_n .x24 (by decide)))] at hm'
    exact ⟨8, 8, h', le_rfl, st_ret, guestAfterNative g0 t_nat,
      ⟨c_n.steps + 24, c_n.cycles + 24, c_n.blocks, c_n.calls⟩, hm', hpr', hp_post,
      by dsimp only; omega, by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega,
      by simp [ExecCost.add], by simp [ExecCost.add]⟩
  | nativeCallS8 hnat hrun =>
    rename_i g0 α comp k_nat P
    intro h hm
    obtain ⟨h_nat, st_in, hp_n, h1_n, h2_n, h3_n, h4_n, hin_n, hs0_n, hs1_n, hs4_n, hs5_n, hunt_n, hmem_n⟩ :=
      step_enter_native_sg hm hnat
    have hrn := (hrun h_nat hp_n h1_n h2_n h3_n h4_n hin_n (fun a ha => (hmem_n a).trans (hm.memH a ha))).conseq le_rfl
      (fun t a c hq hst => And.intro hq hst)
    have hpre := SimRun0.steps_then st_in hrn
    refine (hpre.then_steps_var (M := 8) (Q := fun h' a c =>
      ∃ g' c', HostMatchesSg h' g' ∧ VmPreserves h h' ∧ P g' a c' ∧ c'.steps ≤ k_nat + 24 ∧
        c.steps ≤ c'.steps ∧ c.cycles ≤ c'.cycles ∧ c.blocks = c'.blocks ∧ c.calls = c'.calls) ?_).conseq (by omega) (fun _ _ _ h _ => h)
    rintro t_nat a c ⟨c_n, ⟨⟨htp, htr, hvm, hp_post⟩, hcn_le⟩, _, rfl⟩ _
    obtain ⟨h', st_ret, hm', hpr'⟩ := step_return_native_sg hm htp
      ((htr .x8 (by decide)).trans hs0_n)
      ((htr .x9 (by decide)).trans hs1_n)
      ((htr .x20 (by decide)).trans hs4_n)
      ((htr .x21 (by decide)).trans hs5_n)
      (fun r hr => (htr r (by revert hr; cases r <;> decide)).trans (hunt_n r hr))
      (fun a ha => (hvm a ha).trans (hmem_n a))
    exact ⟨8, 8, h', le_rfl, st_ret, guestAfterNativeS8 g0 t_nat,
      ⟨c_n.steps + 24, c_n.cycles + 24, c_n.blocks, c_n.calls⟩, hm', hpr', hp_post,
      by dsimp only; omega, by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega,
      by simp [ExecCost.add], by simp [ExecCost.add]⟩
  | bind_var h1 hm1 hbound h2 ih1 ih2 =>
    rename_i g0 α β ideal₁ ideal₂ m₁ M m₂ P₁ P₂
    intro h hm
    let Q₂ : MachineState → α → ExecCost → MachineState → β → ExecCost → Prop :=
      fun h1 a c1 h2 b c2 =>
        ∃ g1 c1v g2 c2v, HostMatchesSg h1 g1 ∧ VmPreserves h h1 ∧ P₁ g1 a c1v ∧ c1v.steps ≤ m₁ ∧
          HostMatchesSg h2 g2 ∧ VmPreserves h1 h2 ∧ P₂ g1 a c1v g2 b c2v ∧ c2v.steps ≤ m₂ g1 a c1v ∧
          c1.steps ≤ c1v.steps ∧ c1.cycles ≤ c1v.cycles ∧ c1.blocks = c1v.blocks ∧ c1.calls = c1v.calls ∧
          c2.steps ≤ c2v.steps ∧ c2.cycles ≤ c2v.cycles ∧ c2.blocks = c2v.blocks ∧ c2.calls = c2v.calls
    have hb := simRun0_bind_var (m₂ := fun _ _ c => M - c.steps) (P₂ := Q₂) (ih1 hm) hm1
      (fun _ _ c _ hst => by omega)
      (fun h1 a c1 ⟨g1, c1v, hm1', hpr1, hp1, hc1v, hst1, hcy1, hbl1, hca1⟩ hst_h1 =>
        (ih2 g1 a c1v hp1 hc1v hm1').conseq (by have := hbound g1 a c1v hp1 hc1v; omega)
          (fun h2 b c2 ⟨g2, c2v, hm2', hpr2, hp2, hc2v, hst2, hcy2, hbl2, hca2⟩ _ =>
            ⟨g1, c1v, g2, c2v, hm1', hpr1, hp1, hc1v, hm2', hpr2, hp2, hc2v,
              hst1, hcy1, hbl1, hca1, hst2, hcy2, hbl2, hca2⟩))
    refine hb.conseq le_rfl ?_
    rintro h2 b c ⟨h1, a, c1, c2, _, _,
      ⟨g1, c1v, g2, c2v, _, hpr1, hp1, hc1v, hm2', hpr2, hp2, hc2v,
        hst1, hcy1, hbl1, hca1, hst2, hcy2, hbl2, hca2⟩, _, rfl⟩ _
    refine ⟨g2, c1v.add c2v, hm2', hpr1.trans hpr2, ⟨g1, a, c1v, c2v, hp1, hc1v, hp2, hc2v, rfl⟩,
      by have := hbound g1 a c1v hp1 hc1v; simp only [ExecCost.add]; omega,
      by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega,
      by simp only [ExecCost.add, hbl1, hbl2], by simp only [ExecCost.add, hca1, hca2]⟩
  | ghost g0 h ih =>
    rename_i s0 α γ y m P
    intro h_host hm
    let Qg : MachineState → α → ExecCost → Prop := fun h' a c =>
      ∃ g' c', HostMatchesSg h' g' ∧ VmPreserves h_host h' ∧ P g' a c' ∧ c'.steps ≤ m ∧
        c.steps ≤ c'.steps ∧ c.cycles ≤ c'.cycles ∧ c.blocks = c'.blocks ∧ c.calls = c'.calls
    have hg := simRun0_ghost (P := Qg) g0 ((ih hm).conseq le_rfl
      fun h' a c ⟨g', c', hm', hpr', ⟨hp, ho⟩, hle, hst, hcy, hbl, hca⟩ _ =>
        ⟨⟨g', c', hm', hpr', hp, hle, hst, hcy, hbl, hca⟩, ho⟩)
    exact hg.conseq le_rfl fun h' x c ⟨⟨g', c', hm', hpr', hp, hle, hst, hcy, hbl, hca⟩, ho⟩ _ =>
      ⟨g', c', hm', hpr', ⟨hp, ho⟩, hle, hst, hcy, hbl, hca⟩
  | conseq h hm_le himp ih =>
    intro h_host hm
    refine (ih hm).conseq hm_le ?_
    rintro h' a c ⟨g', c', hm', hpr', hp, hle, hst, hcy, hbl, hca⟩ _
    exact ⟨g', c', hm', hpr', himp g' a c' hp hle, hle.trans hm_le, hst, hcy, hbl, hca⟩

theorem HybridSimRun.emulate {g : MachineState} {α : Type} {comp : OracleComp HashSpec α}
    {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (hr : HybridSimRun g comp m P) {h : MachineState} (hm : HostMatchesSg h g) :
    SimRun hybridSignImage h comp m (fun h' a c =>
      ∃ g' c', HostMatchesSg h' g' ∧ VmPreserves h h' ∧ P g' a c' ∧
        c.steps ≤ c'.steps ∧ c.cycles ≤ c'.cycles ∧ c.blocks = c'.blocks ∧ c.calls = c'.calls) :=
  (HybridSimRun0.emulate hr hm).conseq le_rfl fun _ _ _ ⟨g', c', hm', hpr', ⟨hp, ho⟩, _, hst, hcy, hbl, hca⟩ _ =>
    ⟨⟨g', c', hm', hpr', hp, hst, hcy, hbl, hca⟩, ho⟩

end ShrincsGolfCandidate.S2769.Machine.VmSg
