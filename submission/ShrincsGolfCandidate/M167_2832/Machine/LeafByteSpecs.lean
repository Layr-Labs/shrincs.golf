import ShrincsGolfCandidate.M167_2832.Machine.Base

/-!
# `M167_2832` Unaligned Byte-I/O Subroutine Specifications (`LeafByteSpecs.lean`)

1. `loadLeBytes_spec` — `load_le_bytes` (11 insns, `5 + 6*n` cyc): unaligned 1..8 B LE load.
2. `loadLe15_spec` — `load_le_15` (17 insns, 17 cyc): unaligned 15 B LE load from three aligned `ld`s.
3. `storeLeBytes_spec` — `store_le_bytes` (6 insns, `2 + 4*n` cyc): unaligned 1..8 B LE store.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.LeafByteSpecs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Helpers: single register ops & byte-range arithmetic -/

private theorem pc_setPC' (s : MachineState) (p : Word) : (s.setPC p).pc = p := rfl
private theorem getReg_setByte' (s : MachineState) (a : Word) (b : BitVec 8) (r : Reg) :
    (s.setByte a b).getReg r = s.getReg r := rfl

private theorem accessValid_byte {n : Nat} (hn : n < 0x1000000) :
    accessValid (BitVec.ofNat 64 n) 1 = true :=
  accessValid_of_nat (BitVec.ofNat 64 n) 1
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _)

private theorem Steps.of_slli {image : Image} {s : MachineState} {rd rs1 : Reg} {sh : BitVec 6}
    (hf : fetch image s = some (.base (.SLLI rd rs1 sh))) :
    Steps image s 1 1 ((s.setReg rd (s.getReg rs1 <<< sh.toNat)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.SLLI rd rs1 sh)) =
      some ((s.setReg rd (s.getReg rs1 <<< sh.toNat)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private theorem Steps.of_or {image : Image} {s : MachineState} {rd rs1 rs2 : Reg}
    (hf : fetch image s = some (.base (.OR rd rs1 rs2))) :
    Steps image s 1 1 ((s.setReg rd (s.getReg rs1 ||| s.getReg rs2)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.OR rd rs1 rs2)) =
      some ((s.setReg rd (s.getReg rs1 ||| s.getReg rs2)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private theorem Steps.of_addi {image : Image} {s : MachineState} {rd rs1 : Reg} {imm : BitVec 12}
    (hf : fetch image s = some (.base (.ADDI rd rs1 imm))) :
    Steps image s 1 1 ((s.setReg rd (s.getReg rs1 + signExtend12 imm)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.ADDI rd rs1 imm)) =
      some ((s.setReg rd (s.getReg rs1 + signExtend12 imm)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private theorem byte_zeroExtend_eq (b : BitVec 8) :
    b.zeroExtend 64 = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

/-- Accumulate a single byte at bit offset `8 * k` into an accumulator `< 2^(8*k)`. -/
private theorem or_byte_shift_eq {acc : Nat} {b : BitVec 8} {k : Nat}
    (hacc : acc < 2 ^ (8 * k)) (hk : k < 8) :
    BitVec.ofNat 64 acc ||| (b.zeroExtend 64 <<< (8 * k)) =
      BitVec.ofNat 64 (acc + b.toNat * 2 ^ (8 * k)) := by
  rw [byte_zeroExtend_eq]
  have hlt : b.toNat * 2 ^ (8 * k) < 2 ^ 64 := by
    have h1 : b.toNat * 2 ^ (8 * k) < 2 ^ 8 * 2 ^ (8 * k) :=
      Nat.mul_lt_mul_of_pos_right b.isLt (Nat.pow_pos (by decide))
    have h2 : (2 : Nat) ^ 8 * 2 ^ (8 * k) ≤ 2 ^ 64 := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_lt_of_le h1 h2
  exact bv_or_shift_eq_add hacc (by omega) hlt

private theorem readBytesVal_lt (s : MachineState) (base n : Nat) :
    ∑ i ∈ Finset.range n, (s.getByte (BitVec.ofNat 64 (base + i))).toNat * 2 ^ (8 * i) < 2 ^ (8 * n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hb : (s.getByte (BitVec.ofNat 64 (base + k))).toNat ≤ 2 ^ 8 - 1 :=
      Nat.le_pred_of_lt (BitVec.isLt _)
    have hmul : (s.getByte (BitVec.ofNat 64 (base + k))).toNat * 2 ^ (8 * k) ≤ (2 ^ 8 - 1) * 2 ^ (8 * k) :=
      Nat.mul_le_mul_right _ hb
    have hpow : (2 : Nat) ^ (8 * (k + 1)) = 2 ^ 8 * 2 ^ (8 * k) := by
      rw [← pow_add]; congr 1; omega
    have hsub : (2 ^ 8 - 1) * 2 ^ (8 * k) + 1 * 2 ^ (8 * k) = 2 ^ 8 * 2 ^ (8 * k) := by
      rw [← Nat.add_mul]; rfl
    rw [Nat.one_mul] at hsub
    omega

/-! ### 1. `load_le_bytes` (11 insns: 3 init + 6 loop + 2 fin) -/

private def llbInit : List (BitVec 32) := CODE_load_le_bytes.take 3
private def llbBody : List (BitVec 32) := (CODE_load_le_bytes.drop 4).take 5
private def llbFin  : List (BitVec 32) := (CODE_load_le_bytes.drop 9).take 1

shrincs_block llbInitSym := symRun {} llbInit 0x1000#64 6
shrincs_block llbBodySym := symRun {} llbBody 0x1000#64 8
shrincs_block llbFinSym  := symRun {} llbFin  0x1000#64 4

private theorem llbIndepInit : allPcIndep llbInit = true := rfl
private theorem llbIndepBody : allPcIndep llbBody = true := rfl
private theorem llbIndepFin  : allPcIndep llbFin  = true := rfl

def loadLeBytesClob : List Reg := [.x5, .x6, .x7, .x10, .x28]
private theorem llbPresInit : regFilePreserved loadLeBytesClob llbInitSym.res.st.regs = true := rfl
private theorem llbPresBody : regFilePreserved loadLeBytesClob llbBodySym.res.st.regs = true := rfl
private theorem llbPresFin  : regFilePreserved loadLeBytesClob llbFinSym.res.st.regs  = true := rfl
private theorem llbMemInit  : llbInitSym.res.st.mem = [] := rfl
private theorem llbMemBody  : llbBodySym.res.st.mem = [] := rfl
private theorem llbMemFin   : llbFinSym.res.st.mem  = [] := rfl

private theorem llb_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_load_le_bytes)
    (ptr0 : Nat) (n : Nat) (hn8 : n ≤ 8) (hmem : ptr0 + n ≤ 0x1000000) :
    ∀ (rem : Nat) (k : Nat) (_hkn : k + (rem + 1) = n) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 3) →
      s.getReg .x5 = BitVec.ofNat 64
        (∑ i ∈ Finset.range k, (s.getByte (BitVec.ofNat 64 (ptr0 + i))).toNat * 2 ^ (8 * i)) →
      s.getReg .x6 = BitVec.ofNat 64 (8 * k) →
      s.getReg .x7 = BitVec.ofNat 64 (ptr0 + n) →
      s.getReg .x10 = BitVec.ofNat 64 (ptr0 + k) →
      ∃ t : MachineState,
        Steps image s (6 * (rem + 1)) (6 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 9) ∧
        t.getReg .x5 = BitVec.ofNat 64
          (∑ i ∈ Finset.range n, (s.getByte (BitVec.ofNat 64 (ptr0 + i))).toNat * 2 ^ (8 * i)) ∧
        RegsPreserved loadLeBytesClob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro rem
  induction rem with
  | zero =>
    intro k hkn s hpc hx5 hx6 hx7 hx10
    have hf_lbu : fetch image s = some (.base (.LBU .x28 .x10 0#12)) := by
      rw [CodeAt.fetch_at hcode 3 0x00054e03#32 rfl s hpc]; rfl
    have haddr : s.getReg .x10 + signExtend12 0#12 = BitVec.ofNat 64 (ptr0 + k) := by
      rw [hx10]; simp [signExtend12]
    have hval : accessValid (s.getReg .x10 + signExtend12 0#12) 1 = true := by
      rw [haddr]; exact accessValid_byte (by omega)
    have hstLbu := Steps.of_lbu hf_lbu hval
    set u1 := (s.setReg .x28 ((s.getByte (s.getReg .x10 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64) with hu1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 4) := by
      rw [hu1, pc_setPC', hpc, BitVec.add_assoc]; rfl
    have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 4)) llbBody := by
      simpa [llbBody] using CodeAt.sub hcode 4 5 (by decide)
    have hstB := symRun_reloc llbBodySym llbIndepBody hsubB u1 hu1pc
      (by simp [Result.obligs, llbBodySym.res, Oblig.all])
    set u2 := llbBodySym.res.st.toState u1 _ with hu2
    have hreg1 : RegsPreserved loadLeBytesClob s u1 := fun r hr => by
      have hne : Reg.x28 ≠ r := fun h => hr (by subst h; decide)
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne]
    have hreg2 : RegsPreserved loadLeBytesClob u1 u2 := SymState.regsPreserved llbPresBody u1 _
    have hmem1 : ∀ a, u1.getMem a = s.getMem a := fun a => by
      rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hu1_5 : u1.getReg .x5 = s.getReg .x5 := by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    have hu1_6 : u1.getReg .x6 = BitVec.ofNat 64 (8 * k) := by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx6]
    have hu1_7 : u1.getReg .x7 = BitVec.ofNat 64 (ptr0 + n) := by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx7]
    have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (ptr0 + k) := by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx10]
    have hu1_28 : u1.getReg .x28 = (s.getByte (BitVec.ofNat 64 (ptr0 + k))).zeroExtend 64 := by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr]
    have hadd1 : BitVec.ofNat 64 (ptr0 + k) + 1#64 = BitVec.ofNat 64 (ptr0 + n) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; congr 1; omega
    have hultF : (BitVec.ofNat 64 (ptr0 + n)).ult (BitVec.ofNat 64 (ptr0 + n)) = false := by
      simp [BitVec.ult]
    have hsh : (BitVec.ofNat 64 (8 * k)).toNat % 64 = 8 * k := by
      rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    refine ⟨u2, Steps.of_eq (hstLbu.trans hstB) (by simp [llbBodySym.res]) (by simp [llbBodySym.res]),
      ?_, ?_, hreg1.trans hreg2 (fun _ h => h) (fun _ h => h),
      fun a => by rw [SymState.memEq_of_nil llbMemBody, hmem1]⟩
    · simp only [hu2, SymState.toState_pc, llbBodySym.res, E.eval, BinOp.eval, CmpOp.eval,
        hu1_10, hu1_7, hadd1, hultF, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    · simp only [hu2, SymState.toState_getReg, llbBodySym.res, RegFile.get, E.eval, BinOp.eval,
        hu1_5, hu1_6, hu1_28, hx5, hsh]
      rw [show n = k + 1 by omega, Finset.sum_range_succ]
      exact or_byte_shift_eq (readBytesVal_lt s ptr0 k) (by omega)
  | succ r ih =>
    intro k hkn s hpc hx5 hx6 hx7 hx10
    have hf_lbu : fetch image s = some (.base (.LBU .x28 .x10 0#12)) := by
      rw [CodeAt.fetch_at hcode 3 0x00054e03#32 rfl s hpc]; rfl
    have haddr : s.getReg .x10 + signExtend12 0#12 = BitVec.ofNat 64 (ptr0 + k) := by
      rw [hx10]; simp [signExtend12]
    have hval : accessValid (s.getReg .x10 + signExtend12 0#12) 1 = true := by
      rw [haddr]; exact accessValid_byte (by omega)
    have hstLbu := Steps.of_lbu hf_lbu hval
    set u1 := (s.setReg .x28 ((s.getByte (s.getReg .x10 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64) with hu1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 4) := by
      rw [hu1, pc_setPC', hpc, BitVec.add_assoc]; rfl
    have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 4)) llbBody := by
      simpa [llbBody] using CodeAt.sub hcode 4 5 (by decide)
    have hstB := symRun_reloc llbBodySym llbIndepBody hsubB u1 hu1pc
      (by simp [Result.obligs, llbBodySym.res, Oblig.all])
    set u2 := llbBodySym.res.st.toState u1 _ with hu2
    have hreg1 : RegsPreserved loadLeBytesClob s u1 := fun r hr => by
      have hne : Reg.x28 ≠ r := fun h => hr (by subst h; decide)
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne]
    have hreg2 : RegsPreserved loadLeBytesClob u1 u2 := SymState.regsPreserved llbPresBody u1 _
    have hmem1 : ∀ a, u1.getMem a = s.getMem a := fun a => by
      rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by
      rw [SymState.memEq_of_nil llbMemBody, hmem1]
    have hbyte2 : ∀ a, u2.getByte a = s.getByte a := fun a => by
      unfold MachineState.getByte; rw [hmem2]
    have hu1_5 : u1.getReg .x5 = s.getReg .x5 := by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    have hu1_6 : u1.getReg .x6 = BitVec.ofNat 64 (8 * k) := by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx6]
    have hu1_7 : u1.getReg .x7 = BitVec.ofNat 64 (ptr0 + n) := by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx7]
    have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (ptr0 + k) := by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx10]
    have hu1_28 : u1.getReg .x28 = (s.getByte (BitVec.ofNat 64 (ptr0 + k))).zeroExtend 64 := by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr]
    have hadd1 : BitVec.ofNat 64 (ptr0 + k) + 1#64 = BitVec.ofNat 64 (ptr0 + (k + 1)) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; congr 1
    have hultT : (BitVec.ofNat 64 (ptr0 + (k + 1))).ult (BitVec.ofNat 64 (ptr0 + n)) = true := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : ptr0 + (k + 1) < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : ptr0 + n < 2 ^ 64), decide_eq_true (by omega)]
    have hsh : (BitVec.ofNat 64 (8 * k)).toNat % 64 = 8 * k := by
      rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 3) := by
      simp only [hu2, SymState.toState_pc, llbBodySym.res, E.eval, BinOp.eval, CmpOp.eval,
        hu1_10, hu1_7, hadd1, hultT, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hu2_5 : u2.getReg .x5 = BitVec.ofNat 64
        (∑ i ∈ Finset.range (k + 1), (u2.getByte (BitVec.ofNat 64 (ptr0 + i))).toNat * 2 ^ (8 * i)) := by
      simp only [hbyte2, Finset.sum_range_succ]
      simp only [hu2, SymState.toState_getReg, llbBodySym.res, RegFile.get, E.eval, BinOp.eval,
        hu1_5, hu1_6, hu1_28, hx5, hsh]
      exact or_byte_shift_eq (readBytesVal_lt s ptr0 k) (by omega)
    have hu2_6 : u2.getReg .x6 = BitVec.ofNat 64 (8 * (k + 1)) := by
      simp only [hu2, SymState.toState_getReg, llbBodySym.res, RegFile.get, E.eval, BinOp.eval, hu1_6]
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; congr 1
    obtain ⟨t, hstT, htpc, ht5, hregT, hmemT⟩ := ih (k + 1) (by omega) u2 hu2pc hu2_5 hu2_6
      (by simp [hu2, llbBodySym.res, RegFile.get, E.eval, hu1_7])
      (by simp [hu2, llbBodySym.res, RegFile.get, E.eval, BinOp.eval, hu1_10, hadd1])
    refine ⟨t, Steps.of_eq (hstLbu.trans (hstB.trans hstT))
        (by simp [llbBodySym.res]; omega) (by simp [llbBodySym.res]; omega),
      htpc, by simpa [hbyte2] using ht5,
      hreg1.trans (hreg2.trans hregT (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [hmemT, hmem2]⟩

theorem loadLeBytes_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_load_le_bytes) (s : MachineState) (hpc : s.pc = base)
    (ptr : Word) (n : Nat) (hn1 : 1 ≤ n) (hn8 : n ≤ 8) (hmem : ptr.toNat + n ≤ 0x1000000)
    (ha0 : s.getReg .x10 = ptr) (ha1 : s.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ t : MachineState,
      Steps image s (5 + 6 * n) (5 + 6 * n) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (readBuffer s ptr.toNat n).toNat ∧
      RegsPreserved loadLeBytesClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsubI : CodeAt image base llbInit := by
    simpa [llbInit] using CodeAt.sub hcode 0 3 (by decide)
  have hstI := symRun_reloc llbInitSym llbIndepInit hsubI s hpc
    (by simp [Result.obligs, llbInitSym.res, Oblig.all])
  set u1 := llbInitSym.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 3) := by
    simp only [hu1, SymState.toState_pc, llbInitSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregI : RegsPreserved loadLeBytesClob s u1 := SymState.regsPreserved llbPresInit s _
  have hmemI : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil llbMemInit s _
  have hbyteI : ∀ a, u1.getByte a = s.getByte a := fun a => by unfold MachineState.getByte; rw [hmemI]
  have hptr_eq : ptr = BitVec.ofNat 64 ptr.toNat := BitVec.eq_of_toNat_eq (by simp)
  obtain ⟨u2, hstL, hu2pc, hu2_5, hregL, hmemL⟩ :=
    llb_loop hcode ptr.toNat n hn8 hmem (n - 1) 0 (by omega) u1 hu1pc
      (by simp [hu1, llbInitSym.res, RegFile.get, E.eval])
      (by simp [hu1, llbInitSym.res, RegFile.get, E.eval])
      (by simp only [hu1, SymState.toState_getReg, llbInitSym.res, RegFile.get, E.eval, BinOp.eval, ha0, ha1]
          conv_lhs => rw [hptr_eq]
          exact bv_ofNat_add _ _)
      (by simp only [hu1, SymState.toState_getReg, llbInitSym.res, RegFile.get, E.eval, ha0, Nat.add_zero]
          exact hptr_eq)
  have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) llbFin := by
    simpa [llbFin] using CodeAt.sub hcode 9 1 (by decide)
  have hstF := symRun_reloc llbFinSym llbIndepFin hsubF u2 hu2pc
    (by simp [Result.obligs, llbFinSym.res, Oblig.all])
  set u3 := llbFinSym.res.st.toState u2 _ with hu3
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 10) := by
    simp only [hu3, SymState.toState_pc, llbFinSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hret := Steps.of_ret hcode 10 rfl u3 hu3pc
  have hregF : RegsPreserved loadLeBytesClob u2 u3 := SymState.regsPreserved llbPresFin u2 _
  have hregAll := hregI.trans (hregL.trans hregF (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
  refine ⟨_, Steps.of_eq (hstI.trans (hstL.trans (hstF.trans hret)))
      (by simp [llbInitSym.res, llbFinSym.res]; omega)
      (by simp [llbInitSym.res, llbFinSym.res]; omega), ?_, ?_, ?_, ?_⟩
  · change u3.getReg .x1 &&& ~~~1#64 = _; rw [hregAll .x1 (by decide)]
  · rw [MachineState.getReg_setPC]
    simp only [hu3, SymState.toState_getReg, llbFinSym.res, RegFile.get, E.eval, hu2_5, hbyteI, readBuffer_toNat]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregAll r hr
  · intro a; rw [MachineState.getMem_setPC, SymState.memEq_of_nil llbMemFin, hmemL, hmemI]

/-! ### 2. `load_le_15` (16 insns straight-line + `ret`, 17 cyc): three aligned `ld`s, funnel shifts -/

def loadLe15Clob : List Reg := [.x5, .x6, .x7, .x10, .x11]

private def ll15Body : List (BitVec 32) := CODE_load_le_15.take 16
shrincs_block ll15Sym := symRun {} ll15Body 0x1000#64 18
private theorem ll15Indep : allPcIndep ll15Body = true := rfl
private theorem ll15Pres : regFilePreserved loadLe15Clob ll15Sym.res.st.regs = true := rfl
private theorem ll15Mem : ll15Sym.res.st.mem = [] := rfl

/-- Bit `j` of the funnel `(lo >>> 8o) ||| ((hi <<< 1) <<< (63 - 8o))` (the `<<< 1` makes `o = 0` give `lo`). -/
private theorem ll15_funnel_bit (lo hi : Word) (o j : Nat) (ho : o < 8) (hj : j < 64) :
    ((lo >>> (8 * o)) ||| ((hi <<< 1) <<< (63 - 8 * o))).getLsbD j =
      (if 8 * o + j < 64 then lo.getLsbD (8 * o + j) else hi.getLsbD (8 * o + j - 64)) := by
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hj,
    decide_true, Bool.true_and]
  by_cases h : 8 * o + j < 64
  · rw [if_pos h]
    by_cases h2 : j < 63 - 8 * o
    · simp [h2]
    · have h3 : j - (63 - 8 * o) < 1 := by omega
      simp [h2, h3]
  · rw [if_neg h, BitVec.getLsbD_of_ge lo _ (by omega)]
    have h2 : ¬ j < 63 - 8 * o := by omega
    have h3 : ¬ j - (63 - 8 * o) < 1 := by omega
    have h4 : j - (63 - 8 * o) < 64 := by omega
    simp only [h2, h3, h4, decide_false, decide_true, Bool.not_false, Bool.true_and, Bool.false_or]
    congr 1; omega

private theorem ll15_A_toNat (ptr : Word) :
    (ptr &&& 0xfffffffffffffff8#64).toNat = ptr.toNat - ptr.toNat % 8 := by
  have h : ptr &&& 0xfffffffffffffff8#64 = alignToDword ptr := rfl
  rw [h, alignToDword_toNat]

/-- Bit `k < 120` of the 15-byte window, read from the three aligned doublewords around it. -/
private theorem ll15_rb_bit (s : MachineState) (ptr : Word) (hmem : ptr.toNat + 24 ≤ 0x1000000)
    (k : Nat) (hk : k < 120) :
    (readBuffer s ptr.toNat 15).getLsbD k =
      (if 8 * (ptr.toNat % 8) + k < 64 then
        (s.getMem (ptr &&& 0xfffffffffffffff8#64)).getLsbD (8 * (ptr.toNat % 8) + k)
      else if 8 * (ptr.toNat % 8) + k < 128 then
        (s.getMem ((ptr &&& 0xfffffffffffffff8#64) + 8#64)).getLsbD (8 * (ptr.toNat % 8) + k - 64)
      else
        (s.getMem ((ptr &&& 0xfffffffffffffff8#64) + 16#64)).getLsbD (8 * (ptr.toNat % 8) + k - 128)) := by
  rw [readBuffer_getLsbD s ptr.toNat 15 k (by omega)]
  set A := ptr &&& 0xfffffffffffffff8#64 with hAdef
  have hA : A.toNat = ptr.toNat - ptr.toNat % 8 := ll15_A_toNat ptr
  have hal : A.toNat % 8 = 0 := by omega
  have hsplit : ptr.toNat + k / 8 =
      A.toNat + (8 * ((ptr.toNat % 8 + k / 8) / 8) + (ptr.toNat % 8 + k / 8) % 8) := by omega
  rw [hsplit, getByte_aligned_eq s A hal _ _ (Nat.mod_lt _ (by decide)) (by omega), extractByte_getLsbD]
  simp only [Nat.mod_lt k (by decide : 8 > 0), decide_true, Bool.true_and]
  have hm : (ptr.toNat % 8 + k / 8) / 8 = 0 ∨ (ptr.toNat % 8 + k / 8) / 8 = 1 ∨
      (ptr.toNat % 8 + k / 8) / 8 = 2 := by omega
  rcases hm with hm | hm | hm
  · rw [hm, if_pos (by omega)]
    rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
    congr 1; omega
  · rw [hm, if_neg (by omega), if_pos (by omega)]
    rw [show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl,
      show (ptr.toNat % 8 + k / 8) % 8 * 8 + k % 8 = 8 * (ptr.toNat % 8) + k - 64 by omega]
  · rw [hm, if_neg (by omega), if_neg (by omega)]
    rw [show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl,
      show (ptr.toNat % 8 + k / 8) % 8 * 8 + k % 8 = 8 * (ptr.toNat % 8) + k - 128 by omega]

private theorem ll15_sh (ptr : Word) : (ptr <<< 3).toNat % 64 = 8 * (ptr.toNat % 8) := by
  rw [BitVec.toNat_shiftLeft]
  rw [show (2 : Nat) ^ 64 = 18446744073709551616 from rfl]
  rw [Nat.shiftLeft_eq]; omega

private theorem ll15_nsh (ptr : Word) :
    ((ptr <<< 3) ^^^ 0xffffffffffffffff#64).toNat % 64 = 63 - 8 * (ptr.toNat % 8) := by
  have hx : (ptr <<< 3) ^^^ 0xffffffffffffffff#64 = ~~~(ptr <<< 3) := by
    rw [show (0xffffffffffffffff#64 : Word) = BitVec.allOnes 64 from rfl, BitVec.xor_allOnes]
  have h1 := ll15_sh ptr
  have h2 := (ptr <<< 3).isLt
  rw [hx, BitVec.toNat_not]
  rw [show (2 : Nat) ^ 64 = 18446744073709551616 from rfl] at h2 ⊢
  omega

theorem loadLe15_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_load_le_15) (s : MachineState) (hpc : s.pc = base)
    (ptr : Word) (hmem : ptr.toNat + 24 ≤ 0x1000000)
    (ha0 : s.getReg .x10 = ptr) :
    ∃ t : MachineState,
      Steps image s 17 17 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (readBuffer s ptr.toNat 15).extractLsb' 0 64 ∧
      t.getReg .x11 = ((readBuffer s ptr.toNat 15).extractLsb' 64 56).zeroExtend 64 ∧
      RegsPreserved loadLe15Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hA : (ptr &&& 0xfffffffffffffff8#64).toNat = ptr.toNat - ptr.toNat % 8 := ll15_A_toNat ptr
  have hsub : CodeAt image base ll15Body := by
    simpa [ll15Body] using CodeAt.sub hcode 0 16 (by decide)
  have hst := symRun_reloc ll15Sym ll15Indep hsub s hpc (by
    simp only [Result.obligs, ll15Sym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ha0]
    refine ⟨?_, ?_, ?_⟩ <;>
    · apply accessValid_of_nat
      · first
          | (rw [BitVec.add_zero, hA]; unfold MEMORY_BYTES; omega)
          | (rw [BitVec.toNat_add, hA]; simp only [BitVec.toNat_ofNat]; unfold MEMORY_BYTES; omega)
      · first
          | (rw [BitVec.add_zero, hA]; omega)
          | (rw [BitVec.toNat_add, hA]; simp only [BitVec.toNat_ofNat]; omega))
  set u := ll15Sym.res.st.toState s _ with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 16) := by
    simp only [hu, SymState.toState_pc, ll15Sym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hret := Steps.of_ret hcode 16 rfl u hupc
  have hreg : RegsPreserved loadLe15Clob s u := SymState.regsPreserved ll15Pres s _
  have hmemU : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil ll15Mem s _
  have hsh := ll15_sh ptr
  have hnsh := ll15_nsh ptr
  have ho : ptr.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  refine ⟨_, Steps.of_eq (hst.trans hret) (by simp [ll15Sym.res]) (by simp [ll15Sym.res]), ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hreg .x1 (by decide)]
  · rw [MachineState.getReg_setPC]
    simp only [hu, SymState.toState_getReg, ll15Sym.res, RegFile.get, E.eval, BinOp.eval, ha0, show (3#64 : Word).toNat % 64 = 3 from rfl, hsh, hnsh,
      show (1#64 : Word).toNat % 64 = 1 from rfl]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [ll15_funnel_bit _ _ _ _ ho hj, BitVec.getLsbD_extractLsb', ll15_rb_bit s ptr hmem (0 + j) (by omega)]
    simp only [hj, decide_true, Bool.true_and, Nat.zero_add]
    by_cases h : 8 * (ptr.toNat % 8) + j < 64
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, if_pos (by omega)]
  · rw [MachineState.getReg_setPC]
    simp only [hu, SymState.toState_getReg, ll15Sym.res, RegFile.get, E.eval, BinOp.eval, ha0, show (3#64 : Word).toNat % 64 = 3 from rfl, hsh, hnsh,
      show (1#64 : Word).toNat % 64 = 1 from rfl, show (8#64 : Word).toNat % 64 = 8 from rfl]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.truncate_eq_setWidth]
    by_cases hj56 : j < 56
    · have h1 : 8 + j < 64 := by omega
      have h2 : ¬ 8 + j < 8 := by omega
      simp only [h1, h2, hj56, decide_true, decide_false, Bool.not_false, Bool.true_and,
        show 8 + j - 8 = j by omega]
      rw [ll15_funnel_bit _ _ _ _ ho hj, ll15_rb_bit s ptr hmem (64 + j) (by omega)]
      by_cases h : 8 * (ptr.toNat % 8) + j < 64
      · rw [if_pos h, if_neg (by omega), if_pos (by omega),
          show 8 * (ptr.toNat % 8) + (64 + j) - 64 = 8 * (ptr.toNat % 8) + j by omega]
        simp [hj]
      · rw [if_neg h, if_neg (by omega), if_neg (by omega),
          show 8 * (ptr.toNat % 8) + (64 + j) - 128 = 8 * (ptr.toNat % 8) + j - 64 by omega]
        simp [hj]
    · have h1 : ¬ 8 + j < 64 := by omega
      simp [h1, hj56]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hreg r hr
  · intro a; rw [MachineState.getMem_setPC, hmemU]

/-! ### 3. `store_le_bytes` (6 insns: 1 init + 4 loop + 1 ret) -/

private def slbInit : List (BitVec 32) := CODE_store_le_bytes.take 1
private def slbBody : List (BitVec 32) := (CODE_store_le_bytes.drop 2).take 3

shrincs_block slbInitSym := symRun {} slbInit 0x1000#64 4
shrincs_block slbBodySym := symRun {} slbBody 0x1000#64 6

private theorem slbIndepInit : allPcIndep slbInit = true := rfl
private theorem slbIndepBody : allPcIndep slbBody = true := rfl

def storeLeBytesClob : List Reg := [.x5, .x10, .x11]
private theorem slbPresInit : regFilePreserved storeLeBytesClob slbInitSym.res.st.regs = true := rfl
private theorem slbPresBody : regFilePreserved storeLeBytesClob slbBodySym.res.st.regs = true := rfl
private theorem slbMemInit  : slbInitSym.res.st.mem = [] := rfl
private theorem slbMemBody  : slbBodySym.res.st.mem = [] := rfl

private theorem slb_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_store_le_bytes)
    (ptr0 : Nat) (n : Nat) (_hn8 : n ≤ 8) (hmem : ptr0 + n ≤ 0x1000000) (val : Word) :
    ∀ (rem : Nat) (k : Nat) (_hkn : k + (rem + 1) = n) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 1) →
      s.getReg .x5 = BitVec.ofNat 64 (ptr0 + n) →
      s.getReg .x10 = BitVec.ofNat 64 (ptr0 + k) →
      s.getReg .x11 = val >>> (8 * k) →
      ∃ t : MachineState,
        Steps image s (4 * (rem + 1)) (4 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 5) ∧
        RegsPreserved storeLeBytesClob s t ∧
        (∀ i, k ≤ i → i < n → t.getByte (BitVec.ofNat 64 (ptr0 + i)) = val.extractLsb' (8 * i) 8) ∧
        (∀ a : Word, (∀ i, k ≤ i → i < n → a ≠ BitVec.ofNat 64 (ptr0 + i)) → t.getByte a = s.getByte a) ∧
        (∀ wa : Word, (∀ i, k ≤ i → i < n → wa ≠ alignToDword (BitVec.ofNat 64 (ptr0 + i))) → t.getMem wa = s.getMem wa) := by
  intro rem
  induction rem with
  | zero =>
    intro k hkn s hpc hx5 hx10 hx11
    have hf_sb : fetch image s = some (.base (.SB .x10 .x11 0#12)) := by
      rw [CodeAt.fetch_at hcode 1 0x00b50023#32 rfl s hpc]; rfl
    have haddr : s.getReg .x10 + signExtend12 0#12 = BitVec.ofNat 64 (ptr0 + k) := by
      rw [hx10]; simp [signExtend12]
    have hval : accessValid (s.getReg .x10 + signExtend12 0#12) 1 = true := by
      rw [haddr]; exact accessValid_byte (by omega)
    have hstSb := Steps.of_sb hf_sb hval
    have hbyte_eq : (s.getReg .x11).truncate 8 = val.extractLsb' (8 * k) 8 := by
      rw [hx11]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat]
    set u1 := (s.setByte (s.getReg .x10 + signExtend12 0#12) ((s.getReg .x11).truncate 8)).setPC (s.pc + 4#64) with hu1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 2) := by
      rw [hu1, pc_setPC', hpc, BitVec.add_assoc]; rfl
    have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 2)) slbBody := by
      simpa [slbBody] using CodeAt.sub hcode 2 3 (by decide)
    have hstB := symRun_reloc slbBodySym slbIndepBody hsubB u1 hu1pc
      (by simp [Result.obligs, slbBodySym.res, Oblig.all])
    set u2 := slbBodySym.res.st.toState u1 _ with hu2
    have hreg1 : RegsPreserved storeLeBytesClob s u1 := fun r _ => by
      rw [hu1, MachineState.getReg_setPC, getReg_setByte']
    have hreg2 : RegsPreserved storeLeBytesClob u1 u2 := SymState.regsPreserved slbPresBody u1 _
    have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 (ptr0 + n) := by
      rw [hu1, MachineState.getReg_setPC, getReg_setByte', hx5]
    have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (ptr0 + k) := by
      rw [hu1, MachineState.getReg_setPC, getReg_setByte', hx10]
    have hadd1 : BitVec.ofNat 64 (ptr0 + k) + 1#64 = BitVec.ofNat 64 (ptr0 + n) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; congr 1; omega
    have hultF : (BitVec.ofNat 64 (ptr0 + n)).ult (BitVec.ofNat 64 (ptr0 + n)) = false := by
      simp [BitVec.ult]
    have hmem2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil slbMemBody u1 _
    refine ⟨u2, Steps.of_eq (hstSb.trans hstB) (by simp [slbBodySym.res]) (by simp [slbBodySym.res]),
      ?_, hreg1.trans hreg2 (fun _ h => h) (fun _ h => h), ?_, ?_, ?_⟩
    · simp only [hu2, SymState.toState_pc, slbBodySym.res, E.eval, BinOp.eval, CmpOp.eval,
        hu1_10, hu1_5, hadd1, hultF, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    · intro i hki hin
      have hik : i = k := by omega
      subst hik
      unfold MachineState.getByte; rw [hmem2, hu1, MachineState.getMem_setPC]
      change (s.setByte (s.getReg .x10 + signExtend12 0#12) _).getByte (BitVec.ofNat 64 (ptr0 + i)) = _
      rw [haddr, getByte_setByte_eq, hbyte_eq]
    · intro a ha
      unfold MachineState.getByte; rw [hmem2, hu1, MachineState.getMem_setPC]
      change (s.setByte (s.getReg .x10 + signExtend12 0#12) _).getByte a = s.getByte a
      rw [haddr, getByte_setByte_ne _ _ _ _ (ha k le_rfl (by omega))]
    · intro wa hwa
      rw [hmem2, hu1, MachineState.getMem_setPC, haddr, getMem_setByte_ne _ _ _ _ (hwa k le_rfl (by omega))]
  | succ r ih =>
    intro k hkn s hpc hx5 hx10 hx11
    have hf_sb : fetch image s = some (.base (.SB .x10 .x11 0#12)) := by
      rw [CodeAt.fetch_at hcode 1 0x00b50023#32 rfl s hpc]; rfl
    have haddr : s.getReg .x10 + signExtend12 0#12 = BitVec.ofNat 64 (ptr0 + k) := by
      rw [hx10]; simp [signExtend12]
    have hval : accessValid (s.getReg .x10 + signExtend12 0#12) 1 = true := by
      rw [haddr]; exact accessValid_byte (by omega)
    have hstSb := Steps.of_sb hf_sb hval
    have hbyte_eq : (s.getReg .x11).truncate 8 = val.extractLsb' (8 * k) 8 := by
      rw [hx11]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat]
    set u1 := (s.setByte (s.getReg .x10 + signExtend12 0#12) ((s.getReg .x11).truncate 8)).setPC (s.pc + 4#64) with hu1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 2) := by
      rw [hu1, pc_setPC', hpc, BitVec.add_assoc]; rfl
    have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 2)) slbBody := by
      simpa [slbBody] using CodeAt.sub hcode 2 3 (by decide)
    have hstB := symRun_reloc slbBodySym slbIndepBody hsubB u1 hu1pc
      (by simp [Result.obligs, slbBodySym.res, Oblig.all])
    set u2 := slbBodySym.res.st.toState u1 _ with hu2
    have hreg1 : RegsPreserved storeLeBytesClob s u1 := fun r _ => by
      rw [hu1, MachineState.getReg_setPC, getReg_setByte']
    have hreg2 : RegsPreserved storeLeBytesClob u1 u2 := SymState.regsPreserved slbPresBody u1 _
    have hmem2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil slbMemBody u1 _
    have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 (ptr0 + n) := by
      rw [hu1, MachineState.getReg_setPC, getReg_setByte', hx5]
    have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (ptr0 + k) := by
      rw [hu1, MachineState.getReg_setPC, getReg_setByte', hx10]
    have hu1_11 : u1.getReg .x11 = val >>> (8 * k) := by
      rw [hu1, MachineState.getReg_setPC, getReg_setByte', hx11]
    have hadd1 : BitVec.ofNat 64 (ptr0 + k) + 1#64 = BitVec.ofNat 64 (ptr0 + (k + 1)) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; congr 1
    have hultT : (BitVec.ofNat 64 (ptr0 + (k + 1))).ult (BitVec.ofNat 64 (ptr0 + n)) = true := by
      rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : ptr0 + (k + 1) < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : ptr0 + n < 2 ^ 64), decide_eq_true (by omega)]
    have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 1) := by
      simp only [hu2, SymState.toState_pc, slbBodySym.res, E.eval, BinOp.eval, CmpOp.eval,
        hu1_10, hu1_5, hadd1, hultT, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hu2_11 : u2.getReg .x11 = val >>> (8 * (k + 1)) := by
      simp only [hu2, SymState.toState_getReg, slbBodySym.res, RegFile.get, E.eval, BinOp.eval,
        hu1_11, show (8#64 : Word).toNat % 64 = 8 from rfl]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← pow_add, show 8 * k + 8 = 8 * (k + 1) by omega]
    obtain ⟨t, hstT, htpc, hregT, hbytT, hbytOutT, hmemOutT⟩ := ih (k + 1) (by omega) u2 hu2pc
      (by simp [hu2, slbBodySym.res, RegFile.get, E.eval, hu1_5])
      (by simp [hu2, slbBodySym.res, RegFile.get, E.eval, BinOp.eval, hu1_10, hadd1])
      hu2_11
    refine ⟨t, Steps.of_eq (hstSb.trans (hstB.trans hstT))
        (by simp [slbBodySym.res]; omega) (by simp [slbBodySym.res]; omega),
      htpc, hreg1.trans (hreg2.trans hregT (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h),
      ?_, ?_, ?_⟩
    · intro i hki hin
      by_cases hik : i = k
      · subst hik
        rw [hbytOutT (BitVec.ofNat 64 (ptr0 + i)) (fun j hj1 hj2 heq => by
          have := congrArg BitVec.toNat heq
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega)]
        unfold MachineState.getByte; rw [hmem2, hu1, MachineState.getMem_setPC]
        change (s.setByte (s.getReg .x10 + signExtend12 0#12) _).getByte (BitVec.ofNat 64 (ptr0 + i)) = _
        rw [haddr, getByte_setByte_eq, hbyte_eq]
      · exact hbytT i (by omega) hin
    · intro a ha
      rw [hbytOutT a (fun i hi1 hi2 => ha i (by omega) hi2)]
      unfold MachineState.getByte; rw [hmem2, hu1, MachineState.getMem_setPC]
      change (s.setByte (s.getReg .x10 + signExtend12 0#12) _).getByte a = s.getByte a
      rw [haddr, getByte_setByte_ne _ _ _ _ (ha k le_rfl (by omega))]
    · intro wa hwa
      rw [hmemOutT wa (fun i hi1 hi2 => hwa i (by omega) hi2), hmem2, hu1, MachineState.getMem_setPC,
        haddr, getMem_setByte_ne _ _ _ _ (hwa k le_rfl (by omega))]

theorem storeLeBytes_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_store_le_bytes) (s : MachineState) (hpc : s.pc = base)
    (ptr val : Word) (n : Nat) (hn1 : 1 ≤ n) (hn8 : n ≤ 8) (hmem : ptr.toNat + n ≤ 0x1000000)
    (ha0 : s.getReg .x10 = ptr) (ha1 : s.getReg .x11 = val) (ha2 : s.getReg .x12 = BitVec.ofNat 64 n) :
    ∃ t : MachineState,
      Steps image s (2 + 4 * n) (2 + 4 * n) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved storeLeBytesClob s t ∧
      (∀ i < n, t.getByte (ptr + BitVec.ofNat 64 i) = val.extractLsb' (8 * i) 8) ∧
      (∀ a : Word, (∀ i < n, a ≠ ptr + BitVec.ofNat 64 i) → t.getByte a = s.getByte a) ∧
      (∀ wa : Word, (∀ i < n, wa ≠ alignToDword (ptr + BitVec.ofNat 64 i)) → t.getMem wa = s.getMem wa) := by
  have hsubI : CodeAt image base slbInit := by
    simpa [slbInit] using CodeAt.sub hcode 0 1 (by decide)
  have hstI := symRun_reloc slbInitSym slbIndepInit hsubI s hpc
    (by simp [Result.obligs, slbInitSym.res, Oblig.all])
  set u1 := slbInitSym.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 1) := by
    simp only [hu1, SymState.toState_pc, slbInitSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregI : RegsPreserved storeLeBytesClob s u1 := SymState.regsPreserved slbPresInit s _
  have hmemI : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil slbMemInit s _
  have hptr_eq : ptr = BitVec.ofNat 64 ptr.toNat := BitVec.eq_of_toNat_eq (by simp)
  have hadd_i : ∀ i, ptr + BitVec.ofNat 64 i = BitVec.ofNat 64 (ptr.toNat + i) := fun i => by
    conv_lhs => rw [hptr_eq]
    exact bv_ofNat_add _ _
  obtain ⟨u2, hstL, hu2pc, hregL, hbytL, hbytOutL, hmemOutL⟩ :=
    slb_loop hcode ptr.toNat n hn8 hmem val (n - 1) 0 (by omega) u1 hu1pc
      (by simp only [hu1, SymState.toState_getReg, slbInitSym.res, RegFile.get, E.eval, BinOp.eval, ha0, ha2]
          conv_lhs => rw [hptr_eq]
          exact bv_ofNat_add _ _)
      (by simp only [hu1, SymState.toState_getReg, slbInitSym.res, RegFile.get, E.eval, ha0, Nat.add_zero]
          exact hptr_eq)
      (by simp [hu1, slbInitSym.res, RegFile.get, E.eval, ha1])
  have hret := Steps.of_ret hcode 5 rfl u2 hu2pc
  have hregAll := hregI.trans hregL (fun _ h => h) (fun _ h => h)
  refine ⟨_, Steps.of_eq (hstI.trans (hstL.trans hret))
      (by simp [slbInitSym.res]; omega) (by simp [slbInitSym.res]; omega), ?_, ?_, ?_, ?_, ?_⟩
  · change u2.getReg .x1 &&& ~~~1#64 = _; rw [hregAll .x1 (by decide)]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregAll r hr
  · intro i hi; rw [hadd_i i]; unfold MachineState.getByte; rw [MachineState.getMem_setPC]; exact hbytL i (Nat.zero_le _) hi
  · intro a ha
    have h1 := hbytOutL a (fun i _ hi => by rw [← hadd_i i]; exact ha i hi)
    unfold MachineState.getByte at h1 ⊢
    rw [MachineState.getMem_setPC, h1, hmemI]
  · intro wa hwa; rw [MachineState.getMem_setPC, hmemOutL wa (fun i _ hi => by rw [← hadd_i i]; exact hwa i hi), hmemI]

end ShrincsGolfCandidate.M167_2832.Machine.LeafByteSpecs
