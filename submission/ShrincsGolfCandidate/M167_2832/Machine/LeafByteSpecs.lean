import ShrincsGolfCandidate.M167_2832.Machine.Base

/-!
# `M167_2832` Unaligned Byte-I/O Subroutine Specifications (`LeafByteSpecs.lean`)

1. `loadLeBytes_spec` — `load_le_bytes` (11 insns, `5 + 6*n` cyc): unaligned 1..8 B LE load.
2. `loadLe15_spec` — `load_le_15` (10 insns, 110 cyc): 15 B LE load via two `load_le_bytes` calls.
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
        (∀ a, t.getMem a = s.getMem a) ∧
        t.getReg .x7 = BitVec.ofNat 64 (ptr0 + n) := by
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
      fun a => by rw [SymState.memEq_of_nil llbMemBody, hmem1],
      by simp [hu2, llbBodySym.res, RegFile.get, E.eval, hu1_7]⟩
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
    obtain ⟨t, hstT, htpc, ht5, hregT, hmemT, ht7⟩ := ih (k + 1) (by omega) u2 hu2pc hu2_5 hu2_6
      (by simp [hu2, llbBodySym.res, RegFile.get, E.eval, hu1_7])
      (by simp [hu2, llbBodySym.res, RegFile.get, E.eval, BinOp.eval, hu1_10, hadd1])
    refine ⟨t, Steps.of_eq (hstLbu.trans (hstB.trans hstT))
        (by simp [llbBodySym.res]; omega) (by simp [llbBodySym.res]; omega),
      htpc, by simpa [hbyte2] using ht5,
      hreg1.trans (hreg2.trans hregT (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [hmemT, hmem2], ht7⟩

theorem loadLeBytes_spec' {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_load_le_bytes) (s : MachineState) (hpc : s.pc = base)
    (ptr : Word) (n : Nat) (hn1 : 1 ≤ n) (hn8 : n ≤ 8) (hmem : ptr.toNat + n ≤ 0x1000000)
    (ha0 : s.getReg .x10 = ptr) (ha1 : s.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ t : MachineState,
      Steps image s (5 + 6 * n) (5 + 6 * n) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (readBuffer s ptr.toNat n).toNat ∧
      RegsPreserved loadLeBytesClob s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x7 = BitVec.ofNat 64 (ptr.toNat + n) := by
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
  obtain ⟨u2, hstL, hu2pc, hu2_5, hregL, hmemL, hu2_7⟩ :=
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
      (by simp [llbInitSym.res, llbFinSym.res]; omega), ?_, ?_, ?_, ?_, ?_⟩
  · change u3.getReg .x1 &&& ~~~1#64 = _; rw [hregAll .x1 (by decide)]
  · rw [MachineState.getReg_setPC]
    simp only [hu3, SymState.toState_getReg, llbFinSym.res, RegFile.get, E.eval, hu2_5, hbyteI, readBuffer_toNat]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregAll r hr
  · intro a; rw [MachineState.getMem_setPC, SymState.memEq_of_nil llbMemFin, hmemL, hmemI]
  · rw [MachineState.getReg_setPC]
    simp only [hu3, SymState.toState_getReg, llbFinSym.res, RegFile.get, E.eval, hu2_7]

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
  obtain ⟨t, h1, h2, h3, h4, h5, _⟩ := loadLeBytes_spec' hcode s hpc ptr n hn1 hn8 hmem ha0 ha1
  exact ⟨t, h1, h2, h3, h4, h5⟩

/-! ### 2. `load_le_15` (10 insns: two calls into `load_le_bytes` (8 B, then 7 B); 110 cyc) -/

def loadLe15Clob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30, .x31]

private def l15A : List (BitVec 32) := CODE_load_le_15.take 2
private def l15B : List (BitVec 32) := (CODE_load_le_15.drop 3).take 3
private def l15C : List (BitVec 32) := (CODE_load_le_15.drop 7).take 2

shrincs_block l15ASym := symRun {} l15A 0x1000#64 4
shrincs_block l15BSym := symRun {} l15B 0x1000#64 6
shrincs_block l15CSym := symRun {} l15C 0x1000#64 4

private theorem l15IndepA : allPcIndep l15A = true := rfl
private theorem l15IndepB : allPcIndep l15B = true := rfl
private theorem l15IndepC : allPcIndep l15C = true := rfl
private theorem l15PresA : regFilePreserved loadLe15Clob l15ASym.res.st.regs = true := rfl
private theorem l15PresB : regFilePreserved loadLe15Clob l15BSym.res.st.regs = true := rfl
private theorem l15PresC : regFilePreserved loadLe15Clob l15CSym.res.st.regs = true := rfl
private theorem l15MemA : l15ASym.res.st.mem = [] := rfl
private theorem l15MemB : l15BSym.res.st.mem = [] := rfl
private theorem l15MemC : l15CSym.res.st.mem = [] := rfl

private theorem Steps.of_jalr0' {image : Image} {s : MachineState} {rs : Reg}
    (hf : fetch image s = some (.base (.JALR .x0 rs 0#12))) :
    Steps image s 1 1 (s.setPC (s.getReg rs &&& ~~~1#64)) := by
  have hs : ordinaryStep s (.base (.JALR .x0 rs 0#12)) =
      some (s.setPC (s.getReg rs &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

private theorem l15_and_not_one_of_even {w : Word} (h : w.toNat % 2 = 0) : w &&& ~~~1#64 = w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (~~~1#64 : Word).toNat = 2 ^ 64 - 2 from rfl]
  have hlt := w.isLt
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 64
  · by_cases hi0 : i = 0
    · subst hi0; simp [Nat.testBit_zero, h]
    · have hmask : (2 ^ 64 - 2 : Nat).testBit i = true := by
        have h64 : (2 ^ 64 - 2 : Nat) = ((2 ^ 63 - 1) <<< 1) := by decide
        rw [h64, Nat.testBit_shiftLeft]
        simp only [show 1 ≤ i by omega, decide_true, Bool.true_and]
        have : (2 ^ 63 - 1 : Nat) = 2 ^ 63 - 1 := rfl
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
      rw [hmask, Bool.and_true]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))),
        Bool.false_and]

private theorem l15_ret_align {base : Word} (hba : base.toNat % 4 = 0) (k : Nat) :
    (base + BitVec.ofNat 64 (4 * k)) &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * k) := by
  apply l15_and_not_one_of_even
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 : (base.toNat + 4 * k % 2 ^ 64) % 2 ^ 64 % 2 = (base.toNat + 4 * k % 2 ^ 64) % 2 :=
    Nat.mod_mod_of_dvd _ (by decide)
  have h2 : 4 * k % 2 ^ 64 % 2 = 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide)]; omega
  rw [h1]; omega

private theorem rb15_lo (s : MachineState) (p : Nat) :
    (readBuffer s p 15).extractLsb' 0 64 = BitVec.ofNat 64 (readBuffer s p 8).toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, readBuffer_toNat, readBuffer_toNat, Nat.shiftRight_zero,
    show (15 : Nat) = 8 + 7 from rfl, Finset.sum_range_add]
  have hlo : (∑ i ∈ Finset.range 8, (s.getByte (BitVec.ofNat 64 (p + i))).toNat * 2 ^ (8 * i)) < 2 ^ 64 :=
    readBytesVal_lt s p 8
  have hq : (∑ i ∈ Finset.range 7, (s.getByte (BitVec.ofNat 64 (p + (8 + i)))).toNat * 2 ^ (8 * (8 + i))) =
      (∑ i ∈ Finset.range 7, (s.getByte (BitVec.ofNat 64 (p + (8 + i)))).toNat * 2 ^ (8 * i)) * 2 ^ 64 := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
    rw [show 8 * (8 + i) = 8 * i + 64 by omega, pow_add]; ring
  rw [hq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]

private theorem rb15_hi (s : MachineState) (p : Nat) :
    ((readBuffer s p 15).extractLsb' 64 56).zeroExtend 64 = BitVec.ofNat 64 (readBuffer s (p + 8) 7).toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, readBuffer_toNat, readBuffer_toNat,
    Nat.shiftRight_eq_div_pow, show (15 : Nat) = 8 + 7 from rfl, Finset.sum_range_add]
  have hlo : (∑ i ∈ Finset.range 8, (s.getByte (BitVec.ofNat 64 (p + i))).toNat * 2 ^ (8 * i)) < 2 ^ 64 :=
    readBytesVal_lt s p 8
  have hhi : (∑ i ∈ Finset.range 7, (s.getByte (BitVec.ofNat 64 (p + 8 + i))).toNat * 2 ^ (8 * i)) < 2 ^ 56 :=
    readBytesVal_lt s (p + 8) 7
  have hq : (∑ i ∈ Finset.range 7, (s.getByte (BitVec.ofNat 64 (p + (8 + i)))).toNat * 2 ^ (8 * (8 + i))) =
      (∑ i ∈ Finset.range 7, (s.getByte (BitVec.ofNat 64 (p + 8 + i))).toNat * 2 ^ (8 * i)) * 2 ^ 64 := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
    rw [show p + (8 + i) = p + 8 + i by omega, show 8 * (8 + i) = 8 * i + 64 by omega, pow_add]; ring
  rw [hq, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add,
    Nat.mod_eq_of_lt hhi, Nat.mod_eq_of_lt (lt_trans hhi (by norm_num))]

theorem loadLe15_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_load_le_15) (hllb : CodeAt image (base - 0x2c#64) CODE_load_le_bytes)
    (s : MachineState) (hpc : s.pc = base)
    (ptr : Word) (hmem : ptr.toNat + 15 ≤ 0x1000000)
    (ha0 : s.getReg .x10 = ptr) :
    ∃ t : MachineState,
      Steps image s 110 110 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (readBuffer s ptr.toNat 15).extractLsb' 0 64 ∧
      t.getReg .x11 = ((readBuffer s ptr.toNat 15).extractLsb' 64 56).zeroExtend 64 ∧
      RegsPreserved loadLe15Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hba : base.toNat % 4 = 0 := hcode.2.1
  -- `[0..1]` t4 = ra ; a1 = 8
  have hsubA : CodeAt image base l15A := by simpa [l15A] using CodeAt.sub hcode 0 2 (by decide)
  have hstA := symRun_reloc l15ASym l15IndepA hsubA s hpc (by simp [Result.obligs, l15ASym.res, Oblig.all])
  set u1 := l15ASym.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 2) := by
    simp only [hu1, SymState.toState_pc, l15ASym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregA : RegsPreserved loadLe15Clob s u1 := SymState.regsPreserved l15PresA s _
  have hmemA : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil l15MemA s _
  have hu1_29 : u1.getReg .x29 = s.getReg .x1 := by simp [hu1, l15ASym.res, RegFile.get, E.eval]
  have hu1_11 : u1.getReg .x11 = BitVec.ofNat 64 8 := by simp [hu1, l15ASym.res, RegFile.get, E.eval]
  have hu1_10 : u1.getReg .x10 = ptr := by simp [hu1, l15ASym.res, RegFile.get, E.eval, ha0]
  -- `[2]` jal ra, load_le_bytes (8 B at ptr)
  have hj1 := Steps.of_jal_ra (by rw [CodeAt.fetch_at hcode 2 0xfcdff0ef#32 rfl u1 hu1pc]; rfl :
    fetch image u1 = some (.base (.JAL .x1 0x1fffcc#21)))
  set v1 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 0x1fffcc#21) with hv1
  have hv1pc : v1.pc = base - 0x2c#64 := by
    change u1.pc + signExtend21 0x1fffcc#21 = base - 0x2c#64
    rw [hu1pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 2) + signExtend21 0x1fffcc#21 = -0x2c#64 by decide,
      ← sub_eq_add_neg]
  obtain ⟨w1, hstL1, hw1pc, hw1_10, hregL1, hmemL1, hw1_7⟩ :=
    loadLeBytes_spec' hllb v1 hv1pc ptr 8 (by decide) (by decide) (by omega)
      (by rw [hv1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1_10])
      (by rw [hv1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1_11])
  have hw1pc' : w1.pc = base + BitVec.ofNat 64 (4 * 3) := by
    rw [hw1pc, hv1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1pc,
      BitVec.add_assoc, show BitVec.ofNat 64 (4 * 2) + 4#64 = BitVec.ofNat 64 (4 * 3) from rfl]
    exact l15_ret_align hba 3
  have hmemV1 : ∀ a, v1.getMem a = s.getMem a := fun a => by
    rw [hv1, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemA]
  have hbyteV1 : ∀ a, v1.getByte a = s.getByte a := fun a => by unfold MachineState.getByte; rw [hmemV1]
  have hw1_29 : w1.getReg .x29 = s.getReg .x1 := by
    rw [hregL1 .x29 (by decide), hv1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu1_29]
  -- `[3..5]` t5 = a0 ; a0 = t2 ; a1 = 7
  have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 3)) l15B := by
    simpa [l15B] using CodeAt.sub hcode 3 3 (by decide)
  have hstB := symRun_reloc l15BSym l15IndepB hsubB w1 hw1pc' (by simp [Result.obligs, l15BSym.res, Oblig.all])
  set u2 := l15BSym.res.st.toState w1 _ with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 6) := by
    simp only [hu2, SymState.toState_pc, l15BSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregB : RegsPreserved loadLe15Clob w1 u2 := SymState.regsPreserved l15PresB w1 _
  have hmemB : ∀ a, u2.getMem a = w1.getMem a := SymState.memEq_of_nil l15MemB w1 _
  have hu2_30 : u2.getReg .x30 = BitVec.ofNat 64 (readBuffer v1 ptr.toNat 8).toNat := by
    simp [hu2, l15BSym.res, RegFile.get, E.eval, hw1_10]
  have hu2_10 : u2.getReg .x10 = BitVec.ofNat 64 (ptr.toNat + 8) := by
    simp [hu2, l15BSym.res, RegFile.get, E.eval, hw1_7]
  have hu2_11 : u2.getReg .x11 = BitVec.ofNat 64 7 := by simp [hu2, l15BSym.res, RegFile.get, E.eval]
  have hu2_29 : u2.getReg .x29 = s.getReg .x1 := by simp [hu2, l15BSym.res, RegFile.get, E.eval, hw1_29]
  -- `[6]` jal ra, load_le_bytes (7 B at ptr + 8)
  have hj2 := Steps.of_jal_ra (by rw [CodeAt.fetch_at hcode 6 0xfbdff0ef#32 rfl u2 hu2pc]; rfl :
    fetch image u2 = some (.base (.JAL .x1 0x1fffbc#21)))
  set v2 := (u2.setReg .x1 (u2.pc + 4#64)).setPC (u2.pc + signExtend21 0x1fffbc#21) with hv2
  have hv2pc : v2.pc = base - 0x2c#64 := by
    change u2.pc + signExtend21 0x1fffbc#21 = base - 0x2c#64
    rw [hu2pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 6) + signExtend21 0x1fffbc#21 = -0x2c#64 by decide,
      ← sub_eq_add_neg]
  have hp8 : (BitVec.ofNat 64 (ptr.toNat + 8)).toNat = ptr.toNat + 8 :=
    bv_ofNat_toNat_of_lt (by omega)
  obtain ⟨w2, hstL2, hw2pc, hw2_10, hregL2, hmemL2⟩ :=
    loadLeBytes_spec hllb v2 hv2pc (BitVec.ofNat 64 (ptr.toNat + 8)) 7 (by decide) (by decide) (by rw [hp8]; omega)
      (by rw [hv2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu2_10])
      (by rw [hv2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu2_11])
  have hw2pc' : w2.pc = base + BitVec.ofNat 64 (4 * 7) := by
    rw [hw2pc, hv2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu2pc,
      BitVec.add_assoc, show BitVec.ofNat 64 (4 * 6) + 4#64 = BitVec.ofNat 64 (4 * 7) from rfl]
    exact l15_ret_align hba 7
  have hmemV2 : ∀ a, v2.getMem a = s.getMem a := fun a => by
    rw [hv2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemB, hmemL1, hmemV1]
  have hbyteV2 : ∀ a, v2.getByte a = s.getByte a := fun a => by unfold MachineState.getByte; rw [hmemV2]
  -- `[7..8]` a1 = a0 ; a0 = t5
  have hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) l15C := by
    simpa [l15C] using CodeAt.sub hcode 7 2 (by decide)
  have hstC := symRun_reloc l15CSym l15IndepC hsubC w2 hw2pc' (by simp [Result.obligs, l15CSym.res, Oblig.all])
  set u3 := l15CSym.res.st.toState w2 _ with hu3
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 9) := by
    simp only [hu3, SymState.toState_pc, l15CSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregC : RegsPreserved loadLe15Clob w2 u3 := SymState.regsPreserved l15PresC w2 _
  have hmemC : ∀ a, u3.getMem a = w2.getMem a := SymState.memEq_of_nil l15MemC w2 _
  have hw2_30 : w2.getReg .x30 = u2.getReg .x30 := by
    rw [hregL2 .x30 (by decide), hv2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
  have hw2_29 : w2.getReg .x29 = s.getReg .x1 := by
    rw [hregL2 .x29 (by decide), hv2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu2_29]
  have hu3_29 : u3.getReg .x29 = s.getReg .x1 := by simp [hu3, l15CSym.res, RegFile.get, E.eval, hw2_29]
  -- `[9]` jalr x0, 0(t4)
  have hj3 := Steps.of_jalr0' (by rw [CodeAt.fetch_at hcode 9 0x000e8067#32 rfl u3 hu3pc]; rfl :
    fetch image u3 = some (.base (.JALR .x0 .x29 0#12)))
  have hsubc : ∀ r, r ∉ loadLe15Clob → r ∉ loadLeBytesClob := fun r hr h => by
    apply hr; simp only [loadLeBytesClob, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
  have hne1 : ∀ r, r ∉ loadLe15Clob → Reg.x1 ≠ r := fun r hr h => hr (h ▸ by decide)
  have hregAll : RegsPreserved loadLe15Clob s u3 := fun r hr => by
    rw [hregC r hr, hregL2 r (hsubc r hr),
      hv2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (hne1 r hr),
      hregB r hr, hregL1 r (hsubc r hr),
      hv1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (hne1 r hr),
      hregA r hr]
  refine ⟨_, Steps.of_eq (hstA.trans (hj1.trans (hstL1.trans (hstB.trans (hj2.trans (hstL2.trans (hstC.trans hj3)))))))
      (by simp [l15ASym.res, l15BSym.res, l15CSym.res]) (by simp [l15ASym.res, l15BSym.res, l15CSym.res]),
      ?_, ?_, ?_, ?_, ?_⟩
  · rw [pc_setPC', hu3_29]
  · rw [MachineState.getReg_setPC, rb15_lo]
    simp only [hu3, SymState.toState_getReg, l15CSym.res, RegFile.get, E.eval, BinOp.eval, hw2_30, hu2_30]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, readBuffer_toNat, hbyteV1]
  · rw [MachineState.getReg_setPC, rb15_hi]
    simp only [hu3, SymState.toState_getReg, l15CSym.res, RegFile.get, E.eval, BinOp.eval, hw2_10, hp8]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, readBuffer_toNat, hbyteV2]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregAll r hr
  · intro a; rw [MachineState.getMem_setPC, hmemC, hmemL2, hmemV2]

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
