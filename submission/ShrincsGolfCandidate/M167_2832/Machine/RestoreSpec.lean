import ShrincsGolfCandidate.M167_2832.Machine.MemPreds

/-!
# `M167_2832` Shared Millicode Epilogue Specification (`RestoreSpec.lean`)

Proves `restore12_spec`, `restore9_spec`, `restore8_spec`, and `restore3_spec` for the
shared 15-instruction `CODE_restore_12` stub (`VF_PC_restore_12 = 0x1a44`,
`SG_PC_restore_12 = 0x20e4`), plus the 2-word tail (`addi t0, zero, F; jal zero, restore_K`)
and 1-word fallthrough (`addi t0, zero, 112`) wrappers.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.RestoreSpec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private def restore12Body : List (BitVec 32) := (CODE_restore_12.drop 0).take 14
private def restore9Body  : List (BitVec 32) := (CODE_restore_12.drop 3).take 11
private def restore8Body  : List (BitVec 32) := (CODE_restore_12.drop 4).take 10
private def restore3Body  : List (BitVec 32) := (CODE_restore_12.drop 9).take 5

shrincs_block r12Sym := symRun {} restore12Body 0x1000#64 20
shrincs_block r9Sym  := symRun {} restore9Body  0x1000#64 16
shrincs_block r8Sym  := symRun {} restore8Body  0x1000#64 15
shrincs_block r3Sym  := symRun {} restore3Body  0x1000#64 10

private theorem r12Indep : allPcIndep restore12Body = true := rfl
private theorem r9Indep  : allPcIndep restore9Body  = true := rfl
private theorem r8Indep  : allPcIndep restore8Body  = true := rfl
private theorem r3Indep  : allPcIndep restore3Body  = true := rfl

private theorem r12MemNil : r12Sym.res.st.mem = [] := rfl
private theorem r9MemNil  : r9Sym.res.st.mem  = [] := rfl
private theorem r8MemNil  : r8Sym.res.st.mem  = [] := rfl
private theorem r3MemNil  : r3Sym.res.st.mem  = [] := rfl

def restore12Clob : List Reg := [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]
def restore9Clob  : List Reg := [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24]
def restore8Clob  : List Reg := [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23]
def restore3Clob  : List Reg := [.x1, .x2, .x8, .x9, .x18]

private theorem r12Pres : regFilePreserved restore12Clob r12Sym.res.st.regs = true := rfl
private theorem r9Pres  : regFilePreserved restore9Clob  r9Sym.res.st.regs  = true := rfl
private theorem r8Pres  : regFilePreserved restore8Clob  r8Sym.res.st.regs  = true := rfl
private theorem r3Pres  : regFilePreserved restore3Clob  r3Sym.res.st.regs  = true := rfl

private theorem r_ret_insn : CODE_restore_12[14]? = some 0x00008067#32 := by decide

private theorem accessValid_sp_slot {sp' : Word} (h8 : sp'.toNat % 8 = 0)
    (k n : Nat) (hk : k < n) (hhi : sp'.toNat + 8 * n ≤ MEMORY_BYTES) :
    accessValid (sp' + BitVec.ofNat 64 (8 * k)) 8 = true := by
  have hoff : (sp' + BitVec.ofNat 64 (8 * k)).toNat = sp'.toNat + 8 * k := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hhi; omega)]
    exact Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hhi; omega)
  exact accessValid_of_nat _ 8 (by rw [hoff]; omega) (by rw [hoff]; omega)

theorem addi_t0_step {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code)
    (idx : Nat) (w0 : BitVec 32) (h0 : code[idx]? = some w0)
    (imm : BitVec 12) (hd : decodeInstruction w0 = some (.base (.ADDI .x5 .x0 imm)))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    let u := (s.setReg .x5 (signExtend12 imm)).setPC (s.pc + 4#64)
    Steps image s 1 1 u ∧
    u.pc = base + BitVec.ofNat 64 (4 * (idx + 1)) ∧
    u.getReg .x5 = signExtend12 imm ∧
    RegsPreserved [.x5] s u ∧
    (∀ a, u.getMem a = s.getMem a) := by
  have hf : fetch image s = some (.base (.ADDI .x5 .x0 imm)) := by
    rw [CodeAt.fetch_at hcode idx w0 h0 s hpc, hd]
  have hs : ordinaryStep s (.base (.ADDI .x5 .x0 imm)) =
      some ((s.setReg .x5 (s.getReg .x0 + signExtend12 imm)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  rw [show s.getReg .x0 = 0#64 from rfl, BitVec.zero_add] at hs
  refine ⟨Steps.step hf hs (Steps.refl _), ?_, ?_, ?_, ?_⟩
  · rw [show ((s.setReg .x5 (signExtend12 imm)).setPC (s.pc + 4#64)).pc = s.pc + 4#64 from rfl,
      hpc, BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl,
      bv_ofNat_add, show 4 * idx + 4 = 4 * (idx + 1) by omega]
  · simp [MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
  · intro r hr
    have hne : Reg.x5 ≠ r := fun h => hr (by subst h; simp)
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne]
  · intro a; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

private theorem of_jal_zero {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x0 off))) :
    Steps image s 1 1 (s.setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg]
  exact Steps.step hf hs (Steps.refl _)

theorem addi_t0_jal_step {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code)
    (idx : Nat) (w0 w1 : BitVec 32)
    (h0 : code[idx]? = some w0) (h1 : code[idx + 1]? = some w1)
    (imm : BitVec 12) (off : BitVec 21)
    (hd0 : decodeInstruction w0 = some (.base (.ADDI .x5 .x0 imm)))
    (hd1 : decodeInstruction w1 = some (.base (.JAL .x0 off)))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    let u1 := (s.setReg .x5 (signExtend12 imm)).setPC (base + BitVec.ofNat 64 (4 * (idx + 1)))
    let u2 := u1.setPC (u1.pc + signExtend21 off)
    Steps image s 2 2 u2 ∧
    u2.pc = base + BitVec.ofNat 64 (4 * (idx + 1)) + signExtend21 off ∧
    u2.getReg .x5 = signExtend12 imm ∧
    RegsPreserved [.x5] s u2 ∧
    (∀ a, u2.getMem a = s.getMem a) := by
  obtain ⟨hst1, hpc1, h5_1, hreg1, hmem1⟩ := addi_t0_step hcode idx w0 h0 imm hd0 s hpc
  set u1' := (s.setReg .x5 (signExtend12 imm)).setPC (s.pc + 4#64)
  have hu1_eq : u1' = (s.setReg .x5 (signExtend12 imm)).setPC (base + BitVec.ofNat 64 (4 * (idx + 1))) := by
    dsimp only [u1']; rw [← hpc1]; rfl
  have hf1 : fetch image u1' = some (.base (.JAL .x0 off)) := by
    rw [CodeAt.fetch_at hcode (idx + 1) w1 h1 u1' hpc1, hd1]
  have hst2 := of_jal_zero hf1
  rw [hu1_eq] at hst1 hst2
  refine ⟨hst1.trans hst2, rfl, ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC, ← hu1_eq]; exact h5_1
  · intro r hr; rw [MachineState.getReg_setPC, ← hu1_eq]; exact hreg1 r hr
  · intro a; rw [MachineState.getMem_setPC, ← hu1_eq]; exact hmem1 a

/-- Entry `+0`: restores `ra, s0..s11` from `sp' + 0..96`, sets `sp = sp' + t0`, returns (`15` steps/cycles). -/
theorem restore12_spec {image : Image} {rBase : Word}
    (hrc : CodeAt image rBase CODE_restore_12)
    (sp' : Word) (hsp'8 : sp'.toNat % 8 = 0) (hsp'Hi : sp'.toNat + 104 ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = rBase) (hsp : s.getReg .x2 = sp') :
    ∃ t : MachineState,
      Steps image s 15 15 t ∧
      t.pc = s.getMem sp' &&& ~~~1#64 ∧
      t.getReg .x1  = s.getMem sp' ∧
      t.getReg .x2  = sp' + s.getReg .x5 ∧
      t.getReg .x8  = s.getMem (sp' + 8#64) ∧
      t.getReg .x9  = s.getMem (sp' + 16#64) ∧
      t.getReg .x18 = s.getMem (sp' + 24#64) ∧
      t.getReg .x19 = s.getMem (sp' + 32#64) ∧
      t.getReg .x20 = s.getMem (sp' + 40#64) ∧
      t.getReg .x21 = s.getMem (sp' + 48#64) ∧
      t.getReg .x22 = s.getMem (sp' + 56#64) ∧
      t.getReg .x23 = s.getMem (sp' + 64#64) ∧
      t.getReg .x24 = s.getMem (sp' + 72#64) ∧
      t.getReg .x25 = s.getMem (sp' + 80#64) ∧
      t.getReg .x26 = s.getMem (sp' + 88#64) ∧
      t.getReg .x27 = s.getMem (sp' + 96#64) ∧
      RegsPreserved restore12Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hv : ∀ k < 13, accessValid (sp' + BitVec.ofNat 64 (8 * k)) 8 = true := fun k hk =>
    accessValid_sp_slot hsp'8 k 13 hk (by omega)
  have hsub : CodeAt image (rBase + BitVec.ofNat 64 (4 * 0)) restore12Body := by
    simpa [restore12Body] using CodeAt.sub hrc 0 14 (by decide)
  have hobl : r12Sym.res.obligs s := by
    simp only [Result.obligs, r12Sym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp, BitVec.add_zero]
    exact ⟨by simpa using hv 0 (by decide), hv 1 (by decide), hv 2 (by decide), hv 3 (by decide),
      hv 4 (by decide), hv 5 (by decide), hv 6 (by decide), hv 7 (by decide),
      hv 8 (by decide), hv 9 (by decide), hv 10 (by decide), hv 11 (by decide),
      hv 12 (by decide)⟩
  have hstB := symRun_reloc r12Sym r12Indep hsub s
    (by rw [hpc, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]) hobl
  set u := r12Sym.res.st.toState s _ with hu
  have hupc : u.pc = rBase + BitVec.ofNat 64 (4 * 14) := by
    simp only [hu, SymState.toState_pc, r12Sym.res, E.eval]; exact bv_reloc_off rBase _ _ _ rfl
  have hret := Steps.of_ret hrc 14 r_ret_insn u hupc
  have hregB : RegsPreserved restore12Clob s u := SymState.regsPreserved r12Pres s _
  have hmemB : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil r12MemNil s _
  have hu1 : u.getReg .x1 = s.getMem sp' := by
    simp only [hu, SymState.toState_getReg, r12Sym.res, RegFile.get, E.eval, Addr.eval, hsp, BitVec.add_zero]
  refine ⟨u.setPC (u.getReg .x1 &&& ~~~1#64),
    Steps.of_eq (hstB.trans hret) (by simp [r12Sym.res]) (by simp [r12Sym.res]),
    by change u.getReg .x1 &&& ~~~1#64 = _; rw [hu1],
    by rw [MachineState.getReg_setPC, hu1],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r12Sym.res, RegFile.get, E.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r12Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r12Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r12Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r12Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r12Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r12Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r12Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r12Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r12Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r12Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r12Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r12Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    fun r hr => by rw [MachineState.getReg_setPC]; exact hregB r hr,
    fun a => by rw [MachineState.getMem_setPC, hmemB]⟩

/-- Entry `+3`: restores `ra, s0..s8` from `sp' + 0..72`, sets `sp = sp' + t0`, returns (`12` steps/cycles). -/
theorem restore9_spec {image : Image} {rBase : Word}
    (hrc : CodeAt image rBase CODE_restore_12)
    (sp' : Word) (hsp'8 : sp'.toNat % 8 = 0) (hsp'Hi : sp'.toNat + 80 ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = rBase + BitVec.ofNat 64 (4 * 3)) (hsp : s.getReg .x2 = sp') :
    ∃ t : MachineState,
      Steps image s 12 12 t ∧
      t.pc = s.getMem sp' &&& ~~~1#64 ∧
      t.getReg .x1  = s.getMem sp' ∧
      t.getReg .x2  = sp' + s.getReg .x5 ∧
      t.getReg .x8  = s.getMem (sp' + 8#64) ∧
      t.getReg .x9  = s.getMem (sp' + 16#64) ∧
      t.getReg .x18 = s.getMem (sp' + 24#64) ∧
      t.getReg .x19 = s.getMem (sp' + 32#64) ∧
      t.getReg .x20 = s.getMem (sp' + 40#64) ∧
      t.getReg .x21 = s.getMem (sp' + 48#64) ∧
      t.getReg .x22 = s.getMem (sp' + 56#64) ∧
      t.getReg .x23 = s.getMem (sp' + 64#64) ∧
      t.getReg .x24 = s.getMem (sp' + 72#64) ∧
      RegsPreserved restore9Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hv : ∀ k < 10, accessValid (sp' + BitVec.ofNat 64 (8 * k)) 8 = true := fun k hk =>
    accessValid_sp_slot hsp'8 k 10 hk (by omega)
  have hsub : CodeAt image (rBase + BitVec.ofNat 64 (4 * 3)) restore9Body := by
    simpa [restore9Body] using CodeAt.sub hrc 3 11 (by decide)
  have hobl : r9Sym.res.obligs s := by
    simp only [Result.obligs, r9Sym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp, BitVec.add_zero]
    exact ⟨by simpa using hv 0 (by decide), hv 1 (by decide), hv 2 (by decide), hv 3 (by decide), hv 4 (by decide),
      hv 5 (by decide), hv 6 (by decide), hv 7 (by decide), hv 8 (by decide), hv 9 (by decide)⟩
  have hstB := symRun_reloc r9Sym r9Indep hsub s hpc hobl
  set u := r9Sym.res.st.toState s _ with hu
  have hupc : u.pc = rBase + BitVec.ofNat 64 (4 * 14) := by
    simp only [hu, SymState.toState_pc, r9Sym.res, E.eval]; exact bv_reloc_off rBase _ _ _ rfl
  have hret := Steps.of_ret hrc 14 r_ret_insn u hupc
  have hregB : RegsPreserved restore9Clob s u := SymState.regsPreserved r9Pres s _
  have hmemB : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil r9MemNil s _
  have hu1 : u.getReg .x1 = s.getMem sp' := by
    simp only [hu, SymState.toState_getReg, r9Sym.res, RegFile.get, E.eval, Addr.eval, hsp, BitVec.add_zero]
  refine ⟨u.setPC (u.getReg .x1 &&& ~~~1#64),
    Steps.of_eq (hstB.trans hret) (by simp [r9Sym.res]) (by simp [r9Sym.res]),
    by change u.getReg .x1 &&& ~~~1#64 = _; rw [hu1],
    by rw [MachineState.getReg_setPC, hu1],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r9Sym.res, RegFile.get, E.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r9Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r9Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r9Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r9Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r9Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r9Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r9Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r9Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r9Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    fun r hr => by rw [MachineState.getReg_setPC]; exact hregB r hr,
    fun a => by rw [MachineState.getMem_setPC, hmemB]⟩

/-- Entry `+4`: restores `ra, s0..s7` from `sp' + 0..64`, sets `sp = sp' + t0`, returns (`11` steps/cycles). -/
theorem restore8_spec {image : Image} {rBase : Word}
    (hrc : CodeAt image rBase CODE_restore_12)
    (sp' : Word) (hsp'8 : sp'.toNat % 8 = 0) (hsp'Hi : sp'.toNat + 72 ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = rBase + BitVec.ofNat 64 (4 * 4)) (hsp : s.getReg .x2 = sp') :
    ∃ t : MachineState,
      Steps image s 11 11 t ∧
      t.pc = s.getMem sp' &&& ~~~1#64 ∧
      t.getReg .x1  = s.getMem sp' ∧
      t.getReg .x2  = sp' + s.getReg .x5 ∧
      t.getReg .x8  = s.getMem (sp' + 8#64) ∧
      t.getReg .x9  = s.getMem (sp' + 16#64) ∧
      t.getReg .x18 = s.getMem (sp' + 24#64) ∧
      t.getReg .x19 = s.getMem (sp' + 32#64) ∧
      t.getReg .x20 = s.getMem (sp' + 40#64) ∧
      t.getReg .x21 = s.getMem (sp' + 48#64) ∧
      t.getReg .x22 = s.getMem (sp' + 56#64) ∧
      t.getReg .x23 = s.getMem (sp' + 64#64) ∧
      RegsPreserved restore8Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hv : ∀ k < 9, accessValid (sp' + BitVec.ofNat 64 (8 * k)) 8 = true := fun k hk =>
    accessValid_sp_slot hsp'8 k 9 hk (by omega)
  have hsub : CodeAt image (rBase + BitVec.ofNat 64 (4 * 4)) restore8Body := by
    simpa [restore8Body] using CodeAt.sub hrc 4 10 (by decide)
  have hobl : r8Sym.res.obligs s := by
    simp only [Result.obligs, r8Sym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp, BitVec.add_zero]
    exact ⟨by simpa using hv 0 (by decide), hv 1 (by decide), hv 2 (by decide), hv 3 (by decide), hv 4 (by decide),
      hv 5 (by decide), hv 6 (by decide), hv 7 (by decide), hv 8 (by decide)⟩
  have hstB := symRun_reloc r8Sym r8Indep hsub s hpc hobl
  set u := r8Sym.res.st.toState s _ with hu
  have hupc : u.pc = rBase + BitVec.ofNat 64 (4 * 14) := by
    simp only [hu, SymState.toState_pc, r8Sym.res, E.eval]; exact bv_reloc_off rBase _ _ _ rfl
  have hret := Steps.of_ret hrc 14 r_ret_insn u hupc
  have hregB : RegsPreserved restore8Clob s u := SymState.regsPreserved r8Pres s _
  have hmemB : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil r8MemNil s _
  have hu1 : u.getReg .x1 = s.getMem sp' := by
    simp only [hu, SymState.toState_getReg, r8Sym.res, RegFile.get, E.eval, Addr.eval, hsp, BitVec.add_zero]
  refine ⟨u.setPC (u.getReg .x1 &&& ~~~1#64),
    Steps.of_eq (hstB.trans hret) (by simp [r8Sym.res]) (by simp [r8Sym.res]),
    by change u.getReg .x1 &&& ~~~1#64 = _; rw [hu1],
    by rw [MachineState.getReg_setPC, hu1],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r8Sym.res, RegFile.get, E.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r8Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r8Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r8Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r8Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r8Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r8Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r8Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r8Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    fun r hr => by rw [MachineState.getReg_setPC]; exact hregB r hr,
    fun a => by rw [MachineState.getMem_setPC, hmemB]⟩

/-- Entry `+9`: restores `ra, s0..s2` from `sp' + 0..24`, sets `sp = sp' + t0`, returns (`6` steps/cycles). -/
theorem restore3_spec {image : Image} {rBase : Word}
    (hrc : CodeAt image rBase CODE_restore_12)
    (sp' : Word) (hsp'8 : sp'.toNat % 8 = 0) (hsp'Hi : sp'.toNat + 32 ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = rBase + BitVec.ofNat 64 (4 * 9)) (hsp : s.getReg .x2 = sp') :
    ∃ t : MachineState,
      Steps image s 6 6 t ∧
      t.pc = s.getMem sp' &&& ~~~1#64 ∧
      t.getReg .x1  = s.getMem sp' ∧
      t.getReg .x2  = sp' + s.getReg .x5 ∧
      t.getReg .x8  = s.getMem (sp' + 8#64) ∧
      t.getReg .x9  = s.getMem (sp' + 16#64) ∧
      t.getReg .x18 = s.getMem (sp' + 24#64) ∧
      RegsPreserved restore3Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hv : ∀ k < 4, accessValid (sp' + BitVec.ofNat 64 (8 * k)) 8 = true := fun k hk =>
    accessValid_sp_slot hsp'8 k 4 hk (by omega)
  have hsub : CodeAt image (rBase + BitVec.ofNat 64 (4 * 9)) restore3Body := by
    simpa [restore3Body] using CodeAt.sub hrc 9 5 (by decide)
  have hobl : r3Sym.res.obligs s := by
    simp only [Result.obligs, r3Sym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp, BitVec.add_zero]
    exact ⟨by simpa using hv 0 (by decide), hv 1 (by decide), hv 2 (by decide), hv 3 (by decide)⟩
  have hstB := symRun_reloc r3Sym r3Indep hsub s hpc hobl
  set u := r3Sym.res.st.toState s _ with hu
  have hupc : u.pc = rBase + BitVec.ofNat 64 (4 * 14) := by
    simp only [hu, SymState.toState_pc, r3Sym.res, E.eval]; exact bv_reloc_off rBase _ _ _ rfl
  have hret := Steps.of_ret hrc 14 r_ret_insn u hupc
  have hregB : RegsPreserved restore3Clob s u := SymState.regsPreserved r3Pres s _
  have hmemB : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil r3MemNil s _
  have hu1 : u.getReg .x1 = s.getMem sp' := by
    simp only [hu, SymState.toState_getReg, r3Sym.res, RegFile.get, E.eval, Addr.eval, hsp, BitVec.add_zero]
  refine ⟨u.setPC (u.getReg .x1 &&& ~~~1#64),
    Steps.of_eq (hstB.trans hret) (by simp [r3Sym.res]) (by simp [r3Sym.res]),
    by change u.getReg .x1 &&& ~~~1#64 = _; rw [hu1],
    by rw [MachineState.getReg_setPC, hu1],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r3Sym.res, RegFile.get, E.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r3Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r3Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC]; simp only [hu, SymState.toState_getReg, r3Sym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, hsp],
    fun r hr => by rw [MachineState.getReg_setPC]; exact hregB r hr,
    fun a => by rw [MachineState.getMem_setPC, hmemB]⟩

end ShrincsGolfCandidate.M167_2832.Machine.RestoreSpec
