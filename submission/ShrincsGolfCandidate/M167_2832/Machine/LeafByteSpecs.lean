import ShrincsGolfCandidate.M167_2832.Machine.Base

/-!
# `M167_2832` Unaligned Byte-I/O Subroutine Specifications (`LeafByteSpecs.lean`)

1. `loadLeBytes_spec` — `load_le_bytes` (11 insns, `5 + 6*n` cyc): unaligned 1..8 B LE load.
2. `loadLe15_spec` — `load_le_15` (18 insns, 67 cyc): looped 2-byte/iter unaligned 15 B LE load.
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

/-! ### 2. `load_le_15` (18 insns, 67 cyc) -/

def loadLe15Clob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x28]

private theorem Steps.of_jal_reg {image : Image} {s : MachineState} {rd : Reg} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL rd off))) :
    Steps image s 1 1 ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL rd off)) =
      some ((s.setReg rd (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private theorem Steps.of_jalr_zero {image : Image} {s : MachineState} {rs1 : Reg}
    (hf : fetch image s = some (.base (.JALR .x0 rs1 0#12))) :
    Steps image s 1 1 (s.setPC (s.getReg rs1 &&& ~~~1#64)) := by
  have hs : ordinaryStep s (.base (.JALR .x0 rs1 0#12)) =
      some (s.setPC (s.getReg rs1 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

private theorem word_pair_shift_or (acc : Word) (bLo bHi : BitVec 8) :
    (((acc <<< 8 ||| bHi.zeroExtend 64) <<< 8) ||| bLo.zeroExtend 64) =
      (acc <<< 16) ||| BitVec.ofNat 64 (bLo.toNat + bHi.toNat * 2 ^ 8) := by
  have hb : BitVec.ofNat 64 (bLo.toNat + bHi.toNat * 2 ^ 8) =
      (bHi.zeroExtend 64 <<< 8) ||| bLo.zeroExtend 64 := by
    rw [BitVec.or_comm, byte_zeroExtend_eq, byte_zeroExtend_eq]
    exact (bv_or_shift_eq_add bLo.isLt (by decide) (by have := bHi.isLt; omega)).symm
  rw [hb, BitVec.shiftLeft_or_distrib, BitVec.or_assoc, ← BitVec.shiftLeft_add]

/-- Helper for byte extraction of `readBuffer s ptr 15` into `(lo64, hi56)`. -/
private theorem readBuffer15_split (s : MachineState) (ptr : Nat) :
    let lo := ∑ i ∈ Finset.range 8, (s.getByte (BitVec.ofNat 64 (ptr + i))).toNat * 2 ^ (8 * i)
    let hi := ∑ i ∈ Finset.range 7, (s.getByte (BitVec.ofNat 64 (ptr + 8 + i))).toNat * 2 ^ (8 * i)
    (readBuffer s ptr 15).extractLsb' 0 64 = BitVec.ofNat 64 lo ∧
    ((readBuffer s ptr 15).extractLsb' 64 56).zeroExtend 64 = BitVec.ofNat 64 hi := by
  intro lo hi
  have h15 : (readBuffer s ptr 15).toNat = lo + hi * 2 ^ 64 := by
    rw [readBuffer_toNat, show (15 : Nat) = 8 + 7 by rfl, Finset.sum_range_add]
    apply congrArg (lo + ·)
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [show ptr + (8 + i) = ptr + 8 + i by omega, show 8 * (8 + i) = 8 * i + 64 by omega,
      pow_add, ← Nat.mul_assoc]
  have hlo : lo < 2 ^ 64 := readBytesVal_lt s ptr 8
  have hhi : hi < 2 ^ 56 := readBytesVal_lt s (ptr + 8) 7
  have hhi64 : hi < 2 ^ 64 := lt_trans hhi (Nat.pow_lt_pow_right (by decide) (by decide))
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, h15, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hlo, bv_ofNat_toNat_of_lt hlo]
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, h15,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add,
      Nat.mod_eq_of_lt hhi, Nat.mod_eq_of_lt hhi64, bv_ofNat_toNat_of_lt hhi64]

private theorem Steps.of_slli_lt {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code)
    (idx : Nat) (w : BitVec 32) (hw : code[idx]? = some w)
    (rd rs1 : Reg) (sh : BitVec 6) (hd : decodeInstruction w = some (.base (.SLLI rd rs1 sh)))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 ((s.setReg rd (s.getReg rs1 <<< sh.toNat)).setPC (base + BitVec.ofNat 64 (4 * (idx + 1)))) := by
  have hf : fetch image s = some (.base (.SLLI rd rs1 sh)) := by rw [CodeAt.fetch_at hcode idx w hw s hpc, hd]
  have hs : ordinaryStep s (.base (.SLLI rd rs1 sh)) =
      some ((s.setReg rd (s.getReg rs1 <<< sh.toNat)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  rw [show s.pc + 4#64 = base + BitVec.ofNat 64 (4 * (idx + 1)) by
    rw [hpc, BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add,
      show 4 * idx + 4 = 4 * (idx + 1) by omega]] at hs
  exact Steps.step hf hs (Steps.refl _)

private theorem Steps.of_or_lt {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code)
    (idx : Nat) (w : BitVec 32) (hw : code[idx]? = some w)
    (rd rs1 rs2 : Reg) (hd : decodeInstruction w = some (.base (.OR rd rs1 rs2)))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 ((s.setReg rd (s.getReg rs1 ||| s.getReg rs2)).setPC (base + BitVec.ofNat 64 (4 * (idx + 1)))) := by
  have hf : fetch image s = some (.base (.OR rd rs1 rs2)) := by rw [CodeAt.fetch_at hcode idx w hw s hpc, hd]
  have hs : ordinaryStep s (.base (.OR rd rs1 rs2)) =
      some ((s.setReg rd (s.getReg rs1 ||| s.getReg rs2)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  rw [show s.pc + 4#64 = base + BitVec.ofNat 64 (4 * (idx + 1)) by
    rw [hpc, BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add,
      show 4 * idx + 4 = 4 * (idx + 1) by omega]] at hs
  exact Steps.step hf hs (Steps.refl _)

private def llb15Init0 : List (BitVec 32) := (CODE_load_le_15.drop 1).take 2
private def llb15Mid   : List (BitVec 32) := (CODE_load_le_15.drop 4).take 2
private def llb15R2End : List (BitVec 32) := (CODE_load_le_15.drop 13).take 4

shrincs_block llb15Init0Sym := symRun {} llb15Init0 0x1000#64 4
shrincs_block llb15MidSym   := symRun {} llb15Mid   0x1000#64 4
shrincs_block llb15R2Sym    := symRun {} llb15R2End 0x1000#64 8

private theorem llb15Indep0  : allPcIndep llb15Init0 = true := rfl
private theorem llb15IndepM  : allPcIndep llb15Mid   = true := rfl
private theorem llb15IndepR2 : allPcIndep llb15R2End = true := rfl

private theorem llb15Pres0  : regFilePreserved loadLe15Clob llb15Init0Sym.res.st.regs = true := rfl
private theorem llb15PresM  : regFilePreserved loadLe15Clob llb15MidSym.res.st.regs   = true := rfl
private theorem llb15PresR2 : regFilePreserved [.x5, .x6, .x10] llb15R2Sym.res.st.regs = true := rfl

private theorem llb15Mem0  : llb15Init0Sym.res.st.mem = [] := rfl
private theorem llb15MemM  : llb15MidSym.res.st.mem   = [] := rfl
private theorem llb15MemR2 : llb15R2Sym.res.st.mem    = [] := rfl

private theorem llb15_r2_step {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_load_le_15) (ptr0 n : Nat) (hmem : ptr0 + 2 * n ≤ 0x1000000)
    (k : Nat) (_hk : k + 1 ≤ n) (acc : Word) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 9))
    (hx5 : s.getReg .x5 = acc)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 (ptr0 + 2 * (k + 1)))
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 ptr0) :
    ∃ t : MachineState,
      Steps image s 8 8 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if k = 0 then 17 else 9)) ∧
      t.getReg .x5 = (acc <<< 16) ||| BitVec.ofNat 64
        ((s.getByte (BitVec.ofNat 64 (ptr0 + 2 * k))).toNat +
          (s.getByte (BitVec.ofNat 64 (ptr0 + 2 * k + 1))).toNat * 2 ^ 8) ∧
      t.getReg .x10 = BitVec.ofNat 64 (ptr0 + 2 * k) ∧
      RegsPreserved [.x5, .x6, .x10] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have ha_m1 : BitVec.ofNat 64 (ptr0 + 2 * (k + 1)) + signExtend12 (-1#12) = BitVec.ofNat 64 (ptr0 + 2 * k + 1) := by
    rw [show signExtend12 (-1#12) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; simp [Nat.add_assoc]; omega
  have ha_m2 : BitVec.ofNat 64 (ptr0 + 2 * (k + 1)) + signExtend12 (-2#12) = BitVec.ofNat 64 (ptr0 + 2 * k) := by
    rw [show signExtend12 (-2#12) = BitVec.ofNat 64 (2 ^ 64 - 2) from rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; simp [Nat.add_assoc]; omega
  -- `[9]` lbu x6, -1(x10)
  have hf9 : fetch image s = some (.base (.LBU .x6 .x10 (-1#12))) := by
    rw [CodeAt.fetch_at hcode 9 0xfff54303#32 rfl s hpc]; rfl
  have hs9 := Steps.of_lbu hf9 (by rw [hx10, ha_m1]; exact accessValid_byte (by omega))
  set u1 := (s.setReg .x6 ((s.getByte (s.getReg .x10 + signExtend12 (-1#12))).zeroExtend 64)).setPC (s.pc + 4#64) with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 10) := by rw [hu1, pc_setPC', hpc, BitVec.add_assoc]; rfl
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  -- `[10]` slli x5, x5, 8
  have hs10 := Steps.of_slli_lt hcode 10 0x00829293#32 rfl .x5 .x5 8#6 rfl u1 hu1pc
  set u2 := (u1.setReg .x5 (u1.getReg .x5 <<< 8)).setPC (base + BitVec.ofNat 64 (4 * 11)) with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 11) := rfl
  -- `[11]` or x5, x5, x6
  have hs11 := Steps.of_or_lt hcode 11 0x0062e2b3#32 rfl .x5 .x5 .x6 rfl u2 hu2pc
  set u3 := (u2.setReg .x5 (u2.getReg .x5 ||| u2.getReg .x6)).setPC (base + BitVec.ofNat 64 (4 * 12)) with hu3
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 12) := rfl
  have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => by
    rw [hu3, MachineState.getMem_setPC, MachineState.getMem_setReg, hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
  have hu3_10 : u3.getReg .x10 = BitVec.ofNat 64 (ptr0 + 2 * (k + 1)) := by
    rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx10]
  have hu1_6 : u1.getReg .x6 = (s.getByte (BitVec.ofNat 64 (ptr0 + 2 * k + 1))).zeroExtend 64 := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hx10, ha_m1]
  have hu2_5 : u2.getReg .x5 = acc <<< 8 := by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
      hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx5]
  have hu2_6 : u2.getReg .x6 = (s.getByte (BitVec.ofNat 64 (ptr0 + 2 * k + 1))).zeroExtend 64 := by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1_6]
  have hu3_5 : u3.getReg .x5 = (acc <<< 8) ||| (s.getByte (BitVec.ofNat 64 (ptr0 + 2 * k + 1))).zeroExtend 64 := by
    rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu2_5, hu2_6]
  -- `[12]` lbu x6, -2(x10)
  have hf12 : fetch image u3 = some (.base (.LBU .x6 .x10 (-2#12))) := by
    rw [CodeAt.fetch_at hcode 12 0xffe54303#32 rfl u3 hu3pc]; rfl
  have hs12 := Steps.of_lbu hf12 (by rw [hu3_10, ha_m2]; exact accessValid_byte (by omega))
  set u4 := (u3.setReg .x6 ((u3.getByte (u3.getReg .x10 + signExtend12 (-2#12))).zeroExtend 64)).setPC (u3.pc + 4#64) with hu4
  have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 13) := by rw [hu4, pc_setPC', hu3pc, BitVec.add_assoc]; rfl
  have hmem4 : ∀ a, u4.getMem a = s.getMem a := fun a => by rw [hu4, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3]
  have hu4_5 : u4.getReg .x5 = (acc <<< 8) ||| (s.getByte (BitVec.ofNat 64 (ptr0 + 2 * k + 1))).zeroExtend 64 := by
    rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu3_5]
  have hu4_6 : u4.getReg .x6 = (s.getByte (BitVec.ofNat 64 (ptr0 + 2 * k))).zeroExtend 64 := by
    rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu3_10, ha_m2]
    have hb : u3.getByte (BitVec.ofNat 64 (ptr0 + 2 * k)) = s.getByte (BitVec.ofNat 64 (ptr0 + 2 * k)) := by
      unfold MachineState.getByte; rw [hmem3]
    rw [hb]
  have hu4_10 : u4.getReg .x10 = BitVec.ofNat 64 (ptr0 + 2 * (k + 1)) := by
    rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu3_10]
  have hu4_28 : u4.getReg .x28 = BitVec.ofNat 64 ptr0 := by
    rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx28]
  have hreg04 : RegsPreserved [.x5, .x6, .x10] s u4 := fun r hr => by
    have hne5 : Reg.x5 ≠ r := fun h => hr (by subst h; decide)
    have hne6 : Reg.x6 ≠ r := fun h => hr (by subst h; decide)
    rw [hu4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne6,
      hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne5,
      hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne5,
      hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne6]
  -- `[13..16]` llb15R2End
  have hsubE : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) llb15R2End := by
    simpa [llb15R2End] using CodeAt.sub hcode 13 4 (by decide)
  have hstE := symRun_reloc llb15R2Sym llb15IndepR2 hsubE u4 hu4pc
    (by simp [Result.obligs, llb15R2Sym.res, Oblig.all])
  set t := llb15R2Sym.res.st.toState u4 _ with ht
  have hreg4t : RegsPreserved [.x5, .x6, .x10] u4 t := SymState.regsPreserved llb15PresR2 u4 _
  have hmemt : ∀ a, t.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil llb15MemR2, hmem4]
  have hpc_t : t.pc = base + BitVec.ofNat 64 (4 * (if k = 0 then 17 else 9)) := by
    simp only [ht, SymState.toState_pc, llb15R2Sym.res, E.eval, BinOp.eval, CmpOp.eval,
      hu4_10, hu4_28, show (18446744073709551614#64 : Word) = signExtend12 (-2#12) from rfl, ha_m2]
    by_cases hk0 : k = 0
    · subst hk0; simp; exact bv_reloc_off base _ _ _ rfl
    · have hne : (BitVec.ofNat 64 (ptr0 + 2 * k) != BitVec.ofNat 64 ptr0) = true := by
        simp only [bne_iff_ne, ne_eq]; intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
      simp [hk0, hne]; exact bv_reloc_off base _ _ _ rfl
  refine ⟨t, Steps.of_eq (hs9.trans (hs10.trans (hs11.trans (hs12.trans hstE))))
      (by simp [llb15R2Sym.res]) (by simp [llb15R2Sym.res]),
    hpc_t, ?_, ?_, hreg04.trans hreg4t (fun _ h => h) (fun _ h => h), hmemt⟩
  · simp only [ht, SymState.toState_getReg, llb15R2Sym.res, RegFile.get, E.eval, BinOp.eval,
      hu4_5, hu4_6, show (8#64 : Word).toNat % 64 = 8 from rfl]
    exact word_pair_shift_or acc _ _
  · simp only [ht, SymState.toState_getReg, llb15R2Sym.res, RegFile.get, E.eval, BinOp.eval,
      hu4_10, show (18446744073709551614#64 : Word) = signExtend12 (-2#12) from rfl, ha_m2]

private theorem llb15_r2_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_load_le_15) (ptr0 n : Nat) (hn : n ≤ 4) (hmem : ptr0 + 2 * n ≤ 0x1000000) :
    ∀ (rem : Nat) (_hrem : rem + 1 ≤ n) (acc : Word) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 9) →
      s.getReg .x5 = acc →
      s.getReg .x10 = BitVec.ofNat 64 (ptr0 + 2 * (rem + 1)) →
      s.getReg .x28 = BitVec.ofNat 64 ptr0 →
      ∃ t : MachineState,
        Steps image s (8 * (rem + 1)) (8 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 17) ∧
        t.getReg .x5 = (acc <<< (16 * (rem + 1))) |||
          BitVec.ofNat 64 (∑ i ∈ Finset.range (2 * (rem + 1)), (s.getByte (BitVec.ofNat 64 (ptr0 + i))).toNat * 2 ^ (8 * i)) ∧
        t.getReg .x10 = BitVec.ofNat 64 ptr0 ∧
        RegsPreserved [.x5, .x6, .x10] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro rem
  induction rem with
  | zero =>
    intro hrem acc s hpc hx5 hx10 hx28
    obtain ⟨t, hst, htpc, ht5, ht10, hreg, hmem'⟩ :=
      llb15_r2_step hcode ptr0 n hmem 0 hrem acc s hpc hx5 hx10 hx28
    simp only [↓reduceIte, Nat.mul_zero, Nat.add_zero] at htpc ht5 ht10
    refine ⟨t, hst, htpc, ?_, ht10, hreg, hmem'⟩
    rw [ht5, show 16 * (0 + 1) = 16 by rfl]
    congr 1; simp [Finset.sum_range_succ, Nat.add_comm]
  | succ rem ih =>
    intro hrem acc s hpc hx5 hx10 hx28
    obtain ⟨u1, hst1, hu1pc, hu1_5, hu1_10, hreg1, hmem1⟩ :=
      llb15_r2_step hcode ptr0 n hmem (rem + 1) hrem acc s hpc hx5 hx10 hx28
    rw [if_neg (by omega : rem + 1 ≠ 0)] at hu1pc
    have hbyte1 : ∀ a, u1.getByte a = s.getByte a := fun a => by unfold MachineState.getByte; rw [hmem1]
    obtain ⟨t, hstT, htpc, ht5, ht10, hregT, hmemT⟩ :=
      ih (by omega) (u1.getReg .x5) u1 hu1pc rfl hu1_10 (by rw [hreg1 .x28 (by decide), hx28])
    refine ⟨t, Steps.of_eq (hst1.trans hstT) (by omega) (by omega),
      htpc, ?_, ht10, hreg1.trans hregT (fun _ h => h) (fun _ h => h), fun a => by rw [hmemT, hmem1]⟩
    rw [ht5, hu1_5]; simp only [hbyte1]
    rw [BitVec.shiftLeft_or_distrib, BitVec.or_assoc, ← BitVec.shiftLeft_add,
      show 16 + 16 * (rem + 1) = 16 * (rem + 2) by omega]
    congr 1
    have hlt_lo : (∑ i ∈ Finset.range (2 * (rem + 1)),
        (s.getByte (BitVec.ofNat 64 (ptr0 + i))).toNat * 2 ^ (8 * i)) < 2 ^ (16 * (rem + 1)) := by
      simpa [show 8 * (2 * (rem + 1)) = 16 * (rem + 1) by omega] using readBytesVal_lt s ptr0 (2 * (rem + 1))
    have hpair_lt : ((s.getByte (BitVec.ofNat 64 (ptr0 + 2 * (rem + 1)))).toNat +
        (s.getByte (BitVec.ofNat 64 (ptr0 + 2 * (rem + 1) + 1))).toNat * 2 ^ 8) * 2 ^ (16 * (rem + 1)) < 2 ^ 64 := by
      have h1 := (s.getByte (BitVec.ofNat 64 (ptr0 + 2 * (rem + 1)))).isLt
      have h2 := (s.getByte (BitVec.ofNat 64 (ptr0 + 2 * (rem + 1) + 1))).isLt
      have h3 : (2 : Nat) ^ (16 * (rem + 1)) ≤ 2 ^ 48 := Nat.pow_le_pow_right (by decide) (by omega)
      have hsum : (s.getByte (BitVec.ofNat 64 (ptr0 + 2 * (rem + 1)))).toNat +
          (s.getByte (BitVec.ofNat 64 (ptr0 + 2 * (rem + 1) + 1))).toNat * 2 ^ 8 < 2 ^ 16 := by omega
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hsum (by positivity))
        (le_trans (Nat.mul_le_mul_left (2 ^ 16) h3) (by decide : 2 ^ 16 * 2 ^ 48 ≤ 2 ^ 64))
    rw [BitVec.or_comm, bv_or_shift_eq_add hlt_lo (by omega) hpair_lt]
    apply congrArg (BitVec.ofNat 64)
    rw [show 2 * (rem + 2) = 2 * (rem + 1) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    have hp8 : 2 ^ (8 * (2 * (rem + 1))) = 2 ^ (16 * (rem + 1)) := by congr 1; omega
    have hp16 : 2 ^ (8 * (2 * (rem + 1) + 1)) = 2 ^ 8 * 2 ^ (16 * (rem + 1)) := by
      rw [show 8 * (2 * (rem + 1) + 1) = 8 + 16 * (rem + 1) by omega, pow_add]
    rw [hp8, hp16, show ptr0 + (2 * (rem + 1) + 1) = ptr0 + 2 * (rem + 1) + 1 by omega]
    ring

theorem loadLe15_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_load_le_15) (s : MachineState) (hpc : s.pc = base)
    (ptr : Word) (hmem : ptr.toNat + 15 ≤ 0x1000000)
    (ha0 : s.getReg .x10 = ptr) :
    ∃ t : MachineState,
      Steps image s 67 67 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (readBuffer s ptr.toNat 15).extractLsb' 0 64 ∧
      t.getReg .x11 = ((readBuffer s ptr.toNat 15).extractLsb' 64 56).zeroExtend 64 ∧
      RegsPreserved loadLe15Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hptr_eq : ptr = BitVec.ofNat 64 ptr.toNat := BitVec.eq_of_toNat_eq (by simp)
  have hptr14 : ptr + signExtend12 14#12 = BitVec.ofNat 64 (ptr.toNat + 14) := by
    rw [show signExtend12 14#12 = BitVec.ofNat 64 14 from rfl]
    conv_lhs => rw [hptr_eq]; exact bv_ofNat_add _ _
  have hptr8 : ptr + 8#64 = BitVec.ofNat 64 (ptr.toNat + 8) := by
    conv_lhs => rw [hptr_eq]; exact bv_ofNat_add _ _
  have hptr14_add : BitVec.ofNat 64 (ptr.toNat + 14) = BitVec.ofNat 64 ((ptr.toNat + 8) + 2 * 3) :=
    rfl
  -- `[0]` lbu x5, 14(x10)
  have hf0 : fetch image s = some (.base (.LBU .x5 .x10 14#12)) := by
    rw [CodeAt.fetch_at hcode 0 0x00e54283#32 rfl s (by simpa using hpc)]; rfl
  have hs0 := Steps.of_lbu hf0 (by rw [ha0, hptr14]; exact accessValid_byte (by omega))
  set u0 := (s.setReg .x5 ((s.getByte (s.getReg .x10 + signExtend12 14#12)).zeroExtend 64)).setPC (s.pc + 4#64) with hu0
  have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 1) := by rw [hu0, pc_setPC', hpc]
  have hreg_s0 : RegsPreserved loadLe15Clob s u0 := fun r hr => by
    have hne : Reg.x5 ≠ r := fun h => hr (by subst h; decide)
    rw [hu0, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne]
  have hmem_s0 : ∀ a, u0.getMem a = s.getMem a := fun a => by rw [hu0, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hu0_5 : u0.getReg .x5 = (s.getByte (BitVec.ofNat 64 (ptr.toNat + 14))).zeroExtend 64 := by
    rw [hu0, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), ha0, hptr14]
  have hu0_10 : u0.getReg .x10 = ptr := by
    rw [hu0, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), ha0]
  -- `[1..2]` llb15Init0
  have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 1)) llb15Init0 := by
    simpa [llb15Init0] using CodeAt.sub hcode 1 2 (by decide)
  have hst0 := symRun_reloc llb15Init0Sym llb15Indep0 hsub0 u0 hu0pc
    (by simp [Result.obligs, llb15Init0Sym.res, Oblig.all])
  set u1 := llb15Init0Sym.res.st.toState u0 _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 3) := by
    simp only [hu1, SymState.toState_pc, llb15Init0Sym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hreg0 : RegsPreserved loadLe15Clob s u1 := hreg_s0.trans (SymState.regsPreserved llb15Pres0 u0 _) (fun _ h => h) (fun _ h => h)
  have hmem0 : ∀ a, u1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil llb15Mem0, hmem_s0]
  have hu1_5 : u1.getReg .x5 = (s.getByte (BitVec.ofNat 64 (ptr.toNat + 14))).zeroExtend 64 := by
    simp only [hu1, SymState.toState_getReg, llb15Init0Sym.res, RegFile.get, E.eval, hu0_5]
  have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (ptr.toNat + 8 + 2 * 3) := by
    simp only [hu1, SymState.toState_getReg, llb15Init0Sym.res, RegFile.get, E.eval, BinOp.eval,
      hu0_10, ← show signExtend12 14#12 = 14#64 from rfl, hptr14, hptr14_add]
  have hu1_28 : u1.getReg .x28 = BitVec.ofNat 64 (ptr.toNat + 8) := by
    simp only [hu1, SymState.toState_getReg, llb15Init0Sym.res, RegFile.get, E.eval, BinOp.eval,
      hu0_10, show signExtend12 8#12 = 8#64 from rfl, hptr8]
  -- `[3]` jal t2, 24 -> [9]
  have hf3 : fetch image u1 = some (.base (.JAL .x7 24#21)) := by
    rw [CodeAt.fetch_at hcode 3 0x018003ef#32 rfl u1 hu1pc]; rfl
  have hst3 := Steps.of_jal_reg hf3
  set u2 := (u1.setReg .x7 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 24#21) with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 9) := by
    rw [hu2, show ((u1.setReg .x7 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 24#21)).pc = u1.pc + signExtend21 24#21 from rfl,
      hu1pc, BitVec.add_assoc]; rfl
  have hu2_7 : u2.getReg .x7 = base + BitVec.ofNat 64 (4 * 4) := by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc, BitVec.add_assoc]; rfl
  have hreg3 : RegsPreserved loadLe15Clob u1 u2 := fun r hr => by
    have hne : Reg.x7 ≠ r := fun h => hr (by subst h; decide)
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne]
  have hmem3 : ∀ a, u2.getMem a = s.getMem a := fun a => by
    rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem0]
  -- `[9..16]` loop (m = 3 iters for hi7) + `[17]` jalr zero, t2
  obtain ⟨u3, hstL1, hu3pc, hu3_5, hu3_10, hregL1, hmemL1⟩ :=
    llb15_r2_loop hcode (ptr.toNat + 8) 3 (by decide) (by omega) 2 (by decide)
      (u1.getReg .x5) u2 hu2pc
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)])
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1_10])
      (by rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1_28])
  have hf17a : fetch image u3 = some (.base (.JALR .x0 .x7 0#12)) := by
    rw [CodeAt.fetch_at hcode 17 0x00038067#32 rfl u3 hu3pc]; rfl
  have hst17a := Steps.of_jalr_zero hf17a
  set u4 := u3.setPC (u3.getReg .x7 &&& ~~~1#64) with hu4
  have hbase_even : ∀ k : Nat, (base + BitVec.ofNat 64 (4 * k)).toNat % 2 = 0 := fun k => by
    have h4 : base.toNat % 4 = 0 := hcode.2.1
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hand_not1 : ∀ {x : Word}, x.toNat % 2 = 0 → x &&& ~~~1#64 = x := fun {x} hx => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases i with
    | zero =>
      have h0 : x.getLsbD 0 = false := by simp [BitVec.getLsbD, Nat.testBit_zero, hx]
      rw [h0]; rfl
    | succ i' =>
      have h1 : (1#64 : Word).getLsbD (i' + 1) = false := by simp [BitVec.getLsbD, Nat.testBit_succ]
      rw [h1]; simp
  have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 4) := by
    change u3.getReg .x7 &&& ~~~1#64 = _
    rw [hregL1 .x7 (by decide), hu2_7, hand_not1 (hbase_even 4)]
  have hreg4 : RegsPreserved loadLe15Clob s u4 :=
    fun r hr => by rw [hu4, MachineState.getReg_setPC, (hregL1.mono (by decide)) r hr, hreg3 r hr, hreg0 r hr]
  have hmem4 : ∀ a, u4.getMem a = s.getMem a := fun a => by
    rw [hu4, MachineState.getMem_setPC, hmemL1, hmem3]
  have hu4_5 : u4.getReg .x5 = BitVec.ofNat 64 (∑ i ∈ Finset.range 7, (s.getByte (BitVec.ofNat 64 (ptr.toNat + 8 + i))).toNat * 2 ^ (8 * i)) := by
    rw [hu4, MachineState.getReg_setPC, hu3_5, hu1_5]
    have hbyte2 : ∀ a, u2.getByte a = s.getByte a := fun a => by unfold MachineState.getByte; rw [hmem3]
    simp_rw [hbyte2]
    have hb_lt6 : (∑ i ∈ Finset.range 6, (s.getByte (BitVec.ofNat 64 (ptr.toNat + 8 + i))).toNat * 2 ^ (8 * i)) < 2 ^ 48 := by
      simpa using readBytesVal_lt s (ptr.toNat + 8) 6
    have hb14_lt : (s.getByte (BitVec.ofNat 64 (ptr.toNat + 14))).toNat * 2 ^ 48 < 2 ^ 64 := by
      have := (s.getByte (BitVec.ofNat 64 (ptr.toNat + 14))).isLt; omega
    rw [byte_zeroExtend_eq, show 16 * (2 + 1) = 48 by rfl, BitVec.or_comm,
      bv_or_shift_eq_add hb_lt6 (by decide) hb14_lt]
    apply congrArg (BitVec.ofNat 64)
    conv_rhs => rw [show (7 : Nat) = 6 + 1 by rfl, Finset.sum_range_succ,
      show ptr.toNat + 8 + 6 = ptr.toNat + 14 by omega, show 8 * 6 = 48 by rfl]
  have hu4_10 : u4.getReg .x10 = BitVec.ofNat 64 (ptr.toNat + 8) := by
    rw [hu4, MachineState.getReg_setPC, hu3_10]
  -- `[4..5]` llb15Mid
  have hsubM : CodeAt image (base + BitVec.ofNat 64 (4 * 4)) llb15Mid := by
    simpa [llb15Mid] using CodeAt.sub hcode 4 2 (by decide)
  have hstM := symRun_reloc llb15MidSym llb15IndepM hsubM u4 hu4pc
    (by simp [Result.obligs, llb15MidSym.res, Oblig.all])
  set u5 := llb15MidSym.res.st.toState u4 _ with hu5
  have hu5pc : u5.pc = base + BitVec.ofNat 64 (4 * 6) := by
    simp only [hu5, SymState.toState_pc, llb15MidSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregM : RegsPreserved loadLe15Clob u4 u5 := SymState.regsPreserved llb15PresM u4 _
  have hmemM : ∀ a, u5.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil llb15MemM, hmem4]
  have hu5_11 : u5.getReg .x11 = BitVec.ofNat 64 (∑ i ∈ Finset.range 7, (s.getByte (BitVec.ofNat 64 (ptr.toNat + 8 + i))).toNat * 2 ^ (8 * i)) := by
    simp only [hu5, SymState.toState_getReg, llb15MidSym.res, RegFile.get, E.eval, BinOp.eval, hu4_5, BitVec.add_zero]
  have hu5_28 : u5.getReg .x28 = BitVec.ofNat 64 ptr.toNat := by
    simp only [hu5, SymState.toState_getReg, llb15MidSym.res, RegFile.get, E.eval, BinOp.eval, hu4_10,
      show (18446744073709551608#64 : Word) = signExtend12 (-8#12) from rfl,
      show signExtend12 (-8#12) = BitVec.ofNat 64 (2 ^ 64 - 8) from rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; simp [Nat.add_assoc]; omega
  -- `[6]` jal t2, 12 -> [9]
  have hf6 : fetch image u5 = some (.base (.JAL .x7 12#21)) := by
    rw [CodeAt.fetch_at hcode 6 0x00c003ef#32 rfl u5 hu5pc]; rfl
  have hst6 := Steps.of_jal_reg hf6
  set u6 := (u5.setReg .x7 (u5.pc + 4#64)).setPC (u5.pc + signExtend21 12#21) with hu6
  have hu6pc : u6.pc = base + BitVec.ofNat 64 (4 * 9) := by
    rw [hu6, show ((u5.setReg .x7 (u5.pc + 4#64)).setPC (u5.pc + signExtend21 12#21)).pc = u5.pc + signExtend21 12#21 from rfl,
      hu5pc, BitVec.add_assoc]; rfl
  have hu6_7 : u6.getReg .x7 = base + BitVec.ofNat 64 (4 * 7) := by
    rw [hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu5pc, BitVec.add_assoc]; rfl
  have hreg6 : RegsPreserved loadLe15Clob u5 u6 := fun r hr => by
    have hne : Reg.x7 ≠ r := fun h => hr (by subst h; decide)
    rw [hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne]
  have hmem6 : ∀ a, u6.getMem a = s.getMem a := fun a => by
    rw [hu6, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemM]
  -- `[9..16]` loop (m = 4 iters for lo8) + `[17]` jalr zero, t2
  obtain ⟨u7, hstL2, hu7pc, hu7_5, _, hregL2, hmemL2⟩ :=
    llb15_r2_loop hcode ptr.toNat 4 le_rfl (by omega) 3 (by decide)
      (u5.getReg .x5) u6 hu6pc
      (by rw [hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)])
      (by rw [hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              show u5.getReg .x10 = u4.getReg .x10 from by
                simp only [hu5, SymState.toState_getReg, llb15MidSym.res, RegFile.get, E.eval],
              hu4_10, show ptr.toNat + 2 * 4 = ptr.toNat + 8 by omega])
      (by rw [hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu5_28])
  have hf17b : fetch image u7 = some (.base (.JALR .x0 .x7 0#12)) := by
    rw [CodeAt.fetch_at hcode 17 0x00038067#32 rfl u7 hu7pc]; rfl
  have hst17b := Steps.of_jalr_zero hf17b
  set u8 := u7.setPC (u7.getReg .x7 &&& ~~~1#64) with hu8
  have hu8pc : u8.pc = base + BitVec.ofNat 64 (4 * 7) := by
    change u7.getReg .x7 &&& ~~~1#64 = _
    rw [hregL2 .x7 (by decide), hu6_7, hand_not1 (hbase_even 7)]
  have hreg8 : RegsPreserved loadLe15Clob s u8 := fun r hr => by
    rw [hu8, MachineState.getReg_setPC, (hregL2.mono (by decide)) r hr, hreg6 r hr, hregM r hr, hreg4 r hr]
  have hmem8 : ∀ a, u8.getMem a = s.getMem a := fun a => by
    rw [hu8, MachineState.getMem_setPC, hmemL2, hmem6]
  have hbyte6 : ∀ a, u6.getByte a = s.getByte a := fun a => by unfold MachineState.getByte; rw [hmem6]
  have hu8_5 : u8.getReg .x5 = BitVec.ofNat 64 (∑ i ∈ Finset.range 8, (s.getByte (BitVec.ofNat 64 (ptr.toNat + i))).toNat * 2 ^ (8 * i)) := by
    rw [hu8, MachineState.getReg_setPC, hu7_5]
    simp_rw [hbyte6]
    have hsh64 : (u5.getReg .x5) <<< (16 * (3 + 1)) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_shiftLeft, show ¬ (64 ≤ i) by omega]
    rw [hsh64, BitVec.zero_or]
  have hu8_11 : u8.getReg .x11 = BitVec.ofNat 64 (∑ i ∈ Finset.range 7, (s.getByte (BitVec.ofNat 64 (ptr.toNat + 8 + i))).toNat * 2 ^ (8 * i)) := by
    rw [hu8, MachineState.getReg_setPC, hregL2 .x11 (by decide),
      hu6, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu5_11]
  -- `[7]` addi a0, t0, 0 + `[8]` ret
  have hf7 : fetch image u8 = some (.base (.ADDI .x10 .x5 0#12)) := by
    rw [CodeAt.fetch_at hcode 7 0x00028513#32 rfl u8 hu8pc]; rfl
  have hst7 := Steps.of_addi hf7
  set u9 := (u8.setReg .x10 (u8.getReg .x5 + signExtend12 0#12)).setPC (u8.pc + 4#64) with hu9
  have hu9pc : u9.pc = base + BitVec.ofNat 64 (4 * 8) := by
    rw [hu9, show ((u8.setReg .x10 _).setPC (u8.pc + 4#64)).pc = u8.pc + 4#64 from rfl,
      hu8pc, BitVec.add_assoc]; rfl
  have hret := Steps.of_ret hcode 8 rfl u9 hu9pc
  have hsteps := hs0.trans (hst0.trans (hst3.trans (hstL1.trans (hst17a.trans (hstM.trans (hst6.trans (hstL2.trans (hst17b.trans (hst7.trans hret)))))))))
  obtain ⟨hsplitLo, hsplitHi⟩ := readBuffer15_split s ptr.toNat
  refine ⟨_, Steps.of_eq hsteps
      (by simp [llb15Init0Sym.res, llb15MidSym.res])
      (by simp [llb15Init0Sym.res, llb15MidSym.res]), ?_, ?_, ?_, ?_, ?_⟩
  · change u9.getReg .x1 &&& ~~~1#64 = _
    rw [hu9, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hreg8 .x1 (by decide)]
  · rw [MachineState.getReg_setPC, hu9, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
      hu8_5, hsplitLo]; simp [signExtend12]
  · rw [MachineState.getReg_setPC, hu9, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hu8_11, hsplitHi]
  · intro r hr
    have hne10 : Reg.x10 ≠ r := fun h => hr (by subst h; decide)
    rw [MachineState.getReg_setPC, hu9, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne10, hreg8 r hr]
  · intro a; rw [MachineState.getMem_setPC, hu9, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem8]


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
