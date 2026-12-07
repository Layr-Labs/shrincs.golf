import ShrincsGolfCandidate.M167_2832.Machine.Base

/-!
# `M167_2832` Unaligned Byte-I/O Subroutine Specifications (`LeafByteSpecs.lean`)

1. `loadLeBytes_spec` — `load_le_bytes` (11 insns, `5 + 6*n` cyc): unaligned 1..8 B LE load.
2. `loadLe15_spec` — `load_le_15` (16 insns, 83 cyc): two-pass looped unaligned 15 B LE load.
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

/-! ### 2. `load_le_15` (16 insns: two 7-byte passes of a 5-insn loop, then byte 0; 83 cyc) -/

def loadLe15Clob : List Reg := [.x5, .x6, .x10, .x11]

private def l15Init : List (BitVec 32) := CODE_load_le_15.take 1
private def l15P : List (BitVec 32) := (CODE_load_le_15.drop 1).take 1
private def l15B : List (BitVec 32) := (CODE_load_le_15.drop 3).take 4
private def l15M1 : List (BitVec 32) := (CODE_load_le_15.drop 7).take 1
private def l15M2 : List (BitVec 32) := (CODE_load_le_15.drop 8).take 2
private def l15Fin : List (BitVec 32) := (CODE_load_le_15.drop 11).take 4

shrincs_block l15InitSym := symRun {} l15Init 0x1000#64 4
shrincs_block l15PSym := symRun {} l15P 0x1000#64 4
shrincs_block l15BSym := symRun {} l15B 0x1000#64 7
shrincs_block l15M1Sym := symRun {} l15M1 0x1000#64 4
shrincs_block l15M2Sym := symRun {} l15M2 0x1000#64 5
shrincs_block l15FinSym := symRun {} l15Fin 0x1000#64 7

private theorem l15IndepInit : allPcIndep l15Init = true := rfl
private theorem l15IndepP : allPcIndep l15P = true := rfl
private theorem l15IndepB : allPcIndep l15B = true := rfl
private theorem l15IndepM1 : allPcIndep l15M1 = true := rfl
private theorem l15IndepM2 : allPcIndep l15M2 = true := rfl
private theorem l15IndepFin : allPcIndep l15Fin = true := rfl
private theorem l15PresInit : regFilePreserved loadLe15Clob l15InitSym.res.st.regs = true := rfl
private theorem l15PresP : regFilePreserved loadLe15Clob l15PSym.res.st.regs = true := rfl
private theorem l15PresB : regFilePreserved loadLe15Clob l15BSym.res.st.regs = true := rfl
private theorem l15PresM1 : regFilePreserved loadLe15Clob l15M1Sym.res.st.regs = true := rfl
private theorem l15PresM2 : regFilePreserved loadLe15Clob l15M2Sym.res.st.regs = true := rfl
private theorem l15PresFin : regFilePreserved loadLe15Clob l15FinSym.res.st.regs = true := rfl
private theorem l15MemInit : l15InitSym.res.st.mem = [] := rfl
private theorem l15MemP : l15PSym.res.st.mem = [] := rfl
private theorem l15MemB : l15BSym.res.st.mem = [] := rfl
private theorem l15MemM1 : l15M1Sym.res.st.mem = [] := rfl
private theorem l15MemM2 : l15M2Sym.res.st.mem = [] := rfl
private theorem l15MemFin : l15FinSym.res.st.mem = [] := rfl

private theorem l15_lo_step (V b : Nat) (hb : b < 256) :
    (BitVec.ofNat 64 V <<< ((8#64 : Word).toNat % 64)) ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (256 * V + b) := by
  have h8 : ((8#64 : Word).toNat % 64) = 8 := by decide
  rw [h8]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.or_comm, Nat.mod_eq_of_lt (show b < 2^64 by omega)]
  rw [Nat.shiftLeft_eq]
  have hx : (V % 2 ^ 64 * 2 ^ 8) % 2 ^ 64 = ((V % 2^56) * 2^8) := by omega
  rw [hx, ← Nat.shiftLeft_eq, nat_lor_eq_add_of_shift (show b < 2^8 by omega)]
  omega

/-- The sentinel (`0x80` shifted up with the bytes) reaches bit 63 exactly when 7 bytes are in. -/
private theorem l15_sign (W : Nat) (hW : W < 2 ^ 64) :
    (BitVec.ofNat 64 W).slt 0#64 = decide (2 ^ 63 ≤ W) := by
  rw [BitVec.slt_zero_eq_msb, BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW]

private theorem l15_hi_fin (H : Nat) (hH : H < 2 ^ 56) :
    (BitVec.ofNat 64 (2 ^ 63 + H) <<< ((8#64 : Word).toNat % 64)) >>> ((8#64 : Word).toNat % 64) =
      BitVec.ofNat 64 H := by
  have h8 : ((8#64 : Word).toNat % 64) = 8 := by decide
  rw [h8]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

private theorem l15_dec (X c : Word) (q : Nat) (hc : 1#64 + c = 0#64)
    (h : X + 14#64 = BitVec.ofNat 64 (q + 1)) : X + c + 14#64 = BitVec.ofNat 64 q := by
  have e : X + c + 14#64 = (X + 14#64) + c := by
    rw [BitVec.add_assoc, BitVec.add_comm c, ← BitVec.add_assoc]
  rw [e, h, ← bv_ofNat_add q 1, BitVec.add_assoc, show BitVec.ofNat 64 1 = 1#64 from rfl, hc, BitVec.add_zero]

/-- Little-endian value of `n` bytes at `p`. -/
private def l15R (s : MachineState) (p n : Nat) : Nat :=
  ∑ i ∈ Finset.range n, (s.getByte (BitVec.ofNat 64 (p + i))).toNat * 2 ^ (8 * i)

private theorem l15R_succ (s : MachineState) (p n : Nat) :
    l15R s p (n + 1) = (s.getByte (BitVec.ofNat 64 p)).toNat + 256 * l15R s (p + 1) n := by
  unfold l15R
  rw [Finset.sum_range_succ', Finset.mul_sum, Nat.add_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl; intro i _
    rw [show p + (i + 1) = p + 1 + i by omega, show 8 * (i + 1) = 8 * i + 8 by omega, pow_add]; ring

private theorem l15R_add (s : MachineState) (p n m : Nat) :
    l15R s p (n + m) = l15R s p n + 2 ^ (8 * n) * l15R s (p + n) m := by
  unfold l15R
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  rw [show p + (n + i) = p + n + i by omega, show 8 * (n + i) = 8 * n + 8 * i by omega, pow_add]; ring

private theorem l15R_lt (s : MachineState) (p n : Nat) : l15R s p n < 2 ^ (8 * n) := readBytesVal_lt s p n

private theorem l15R_split (s : MachineState) (p : Nat) :
    l15R s p 15 = (s.getByte (BitVec.ofNat 64 p)).toNat + 256 * l15R s (p + 1) 7 +
      2 ^ 64 * l15R s (p + 7 + 1) 7 := by
  have h1 := l15R_add s p 8 7
  have h2 := l15R_succ s p 7
  have e15 : l15R s p 15 = l15R s p (8 + 7) := rfl
  have e8 : l15R s p 8 = l15R s p (7 + 1) := rfl
  rw [e15, h1, e8, h2]

set_option maxRecDepth 100000 in
/-- One loop iteration: `lbu t1, 14(a0) ; addi a0, a0, -1 ; slli a1, a1, 8 ; or a1, a1, t1 ; bgez a1, loop`. -/
private theorem l15_body {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_load_le_15) (q V : Nat) (hq : q + 1 < 0x1000000) (hV : V < 2 ^ 56)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 2))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 V)
    (hx10 : s.getReg .x10 + 14#64 = BitVec.ofNat 64 (q + 1)) :
    ∃ t : MachineState,
      Steps image s 5 5 t ∧
      t.pc = (if 256 * V + (s.getByte (BitVec.ofNat 64 (q + 1))).toNat < 2 ^ 63
        then base + BitVec.ofNat 64 (4 * 2) else base + BitVec.ofNat 64 (4 * 7)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (256 * V + (s.getByte (BitVec.ofNat 64 (q + 1))).toNat) ∧
      t.getReg .x10 + 14#64 = BitVec.ofNat 64 q ∧
      t.getReg .x5 = s.getReg .x5 ∧
      RegsPreserved loadLe15Clob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hf_lbu : fetch image s = some (.base (.LBU .x6 .x10 14#12)) := by
    rw [CodeAt.fetch_at hcode 2 0x00e54303#32 rfl s hpc]; rfl
  have h14 : signExtend12 14#12 = 14#64 := by decide
  have haddr : s.getReg .x10 + signExtend12 14#12 = BitVec.ofNat 64 (q + 1) := by rw [h14, hx10]
  have hstL := Steps.of_lbu hf_lbu (by rw [haddr]; exact accessValid_byte (by omega))
  set u1 := (s.setReg .x6 ((s.getByte (s.getReg .x10 + signExtend12 14#12)).zeroExtend 64)).setPC (s.pc + 4#64) with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 3) := by
    rw [hu1, pc_setPC', hpc, BitVec.add_assoc]; rfl
  have hu1_6 : u1.getReg .x6 = BitVec.ofNat 64 (s.getByte (BitVec.ofNat 64 (q + 1))).toNat := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr, byte_zeroExtend_eq]
  have hu1_11 : u1.getReg .x11 = BitVec.ofNat 64 V := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx11]
  have hu1_10 : u1.getReg .x10 = s.getReg .x10 := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
  have hu1_5 : u1.getReg .x5 = s.getReg .x5 := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
  have hregL : RegsPreserved loadLe15Clob s u1 := fun r hr => by
    have hne : Reg.x6 ≠ r := fun h => hr (by subst h; decide)
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne]
  have hmemL : ∀ a, u1.getMem a = s.getMem a := fun a => by
    rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 3)) l15B := by
    simpa [l15B] using CodeAt.sub hcode 3 4 (by decide)
  have hstB := symRun_reloc l15BSym l15IndepB hsubB u1 hu1pc (by simp [Result.obligs, l15BSym.res, Oblig.all])
  set u2 := l15BSym.res.st.toState u1 _ with hu2
  have hregB : RegsPreserved loadLe15Clob u1 u2 := SymState.regsPreserved l15PresB u1 _
  have hmemB : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil l15MemB u1 _
  have hlo := l15_lo_step V _ (s.getByte (BitVec.ofNat 64 (q + 1))).isLt
  have hVlt : 256 * V + (s.getByte (BitVec.ofNat 64 (q + 1))).toNat < 2 ^ 64 := by
    have h1 := (s.getByte (BitVec.ofNat 64 (q + 1))).isLt
    norm_num at h1 hV ⊢; omega
  refine ⟨u2, Steps.of_eq (hstL.trans hstB) (by simp [l15BSym.res]) (by simp [l15BSym.res]), ?_, ?_, ?_, ?_,
    hregL.trans hregB (fun _ h => h) (fun _ h => h), fun a => by rw [hmemB, hmemL]⟩
  · simp only [hu2, SymState.toState_pc, l15BSym.res, E.eval, BinOp.eval, CmpOp.eval, RegFile.get, hu1_11, hu1_6,
      hlo, l15_sign _ hVlt]
    by_cases h : 256 * V + (s.getByte (BitVec.ofNat 64 (q + 1))).toNat < 2 ^ 63
    · have h' : ¬ (2 ^ 63 ≤ 256 * V + (s.getByte (BitVec.ofNat 64 (q + 1))).toNat) := by omega
      simp only [h, h', decide_false, Bool.not_false, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    · have h' : 2 ^ 63 ≤ 256 * V + (s.getByte (BitVec.ofNat 64 (q + 1))).toNat := by omega
      simp only [h, h', decide_true, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
      exact bv_reloc_off base _ _ _ rfl
  · simp only [hu2, SymState.toState_getReg, l15BSym.res, RegFile.get, E.eval, BinOp.eval, hu1_11, hu1_6]
    exact hlo
  · simp only [hu2, SymState.toState_getReg, l15BSym.res, RegFile.get, E.eval, BinOp.eval, hu1_10]
    exact l15_dec _ _ q (by decide) hx10
  · simp only [hu2, SymState.toState_getReg, l15BSym.res, RegFile.get, E.eval, hu1_5]

/-- The loop from `k` bytes in: reads bytes `lo + rem + 1` down to `lo + 1`. -/
private theorem l15_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_load_le_15) (s0 : MachineState) (lo : Nat) (hmem : lo + 8 ≤ 0x1000000) :
    ∀ (rem k : Nat) (_hk : k + rem + 1 = 7) (s : MachineState),
      (∀ a, s.getMem a = s0.getMem a) →
      s.pc = base + BitVec.ofNat 64 (4 * 2) →
      s.getReg .x11 = BitVec.ofNat 64 (128 * 2 ^ (8 * k) + l15R s0 (lo + rem + 1 + 1) k) →
      s.getReg .x10 + 14#64 = BitVec.ofNat 64 (lo + rem + 1) →
      ∃ t : MachineState,
        Steps image s (5 * (rem + 1)) (5 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 7) ∧
        t.getReg .x11 = BitVec.ofNat 64 (2 ^ 63 + l15R s0 (lo + 1) 7) ∧
        t.getReg .x10 + 14#64 = BitVec.ofNat 64 lo ∧
        t.getReg .x5 = s.getReg .x5 ∧
        RegsPreserved loadLe15Clob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  intro rem
  induction rem with
  | zero =>
    intro k hk s hm hpc hx11 hx10
    have hk6 : k = 6 := by omega
    subst hk6
    have hVlt : 128 * 2 ^ (8 * 6) + l15R s0 (lo + 0 + 1 + 1) 6 < 2 ^ 56 := by
      have := l15R_lt s0 (lo + 0 + 1 + 1) 6; norm_num at this ⊢; omega
    obtain ⟨t, hst, htpc, ht11, ht10, ht5, hreg, hmt⟩ :=
      l15_body hcode lo _ (by omega) hVlt s hpc hx11 (by simpa using hx10)
    have hbyte : s.getByte (BitVec.ofNat 64 (lo + 1)) = s0.getByte (BitVec.ofNat 64 (lo + 1)) := by
      unfold MachineState.getByte; rw [hm]
    have hV' : 256 * (128 * 2 ^ (8 * 6) + l15R s0 (lo + 0 + 1 + 1) 6) + (s.getByte (BitVec.ofNat 64 (lo + 1))).toNat =
        2 ^ 63 + l15R s0 (lo + 1) 7 := by
      rw [hbyte, show l15R s0 (lo + 1) 7 = l15R s0 (lo + 1) (6 + 1) from rfl, l15R_succ s0 (lo + 1) 6]
      simp only [Nat.add_zero]; ring
    rw [hV'] at htpc ht11
    refine ⟨t, hst, by rw [htpc, if_neg (by omega)], ht11, ht10, ht5, hreg, hmt⟩
  | succ r ih =>
    intro k hk s hm hpc hx11 hx10
    have hVlt : 128 * 2 ^ (8 * k) + l15R s0 (lo + (r + 1) + 1 + 1) k < 2 ^ 56 := by
      have h1 := l15R_lt s0 (lo + (r + 1) + 1 + 1) k
      have h2 : 2 ^ (8 * k) ≤ 2 ^ 40 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    obtain ⟨u, hst, hupc, hu11, hu10, hu5, hreg, hmu⟩ :=
      l15_body hcode (lo + r + 1) _ (by omega) hVlt s hpc hx11 (by simpa [Nat.add_assoc] using hx10)
    have hbyte : s.getByte (BitVec.ofNat 64 (lo + r + 1 + 1)) = s0.getByte (BitVec.ofNat 64 (lo + r + 1 + 1)) := by
      unfold MachineState.getByte; rw [hm]
    have hV' : 256 * (128 * 2 ^ (8 * k) + l15R s0 (lo + (r + 1) + 1 + 1) k) +
        (s.getByte (BitVec.ofNat 64 (lo + r + 1 + 1))).toNat =
        128 * 2 ^ (8 * (k + 1)) + l15R s0 (lo + r + 1 + 1) (k + 1) := by
      rw [hbyte, l15R_succ s0 (lo + r + 1 + 1) k, show lo + (r + 1) + 1 + 1 = lo + r + 1 + 1 + 1 by omega,
        show 8 * (k + 1) = 8 * k + 8 by omega, pow_add]; ring
    rw [hV'] at hupc hu11
    have hlt2 : 128 * 2 ^ (8 * (k + 1)) + l15R s0 (lo + r + 1 + 1) (k + 1) < 2 ^ 63 := by
      have h1 := l15R_lt s0 (lo + r + 1 + 1) (k + 1)
      have h2 : 2 ^ (8 * (k + 1)) ≤ 2 ^ 48 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [if_pos hlt2] at hupc
    obtain ⟨t, hstT, htpc, ht11, ht10, ht5, hregT, hmT⟩ :=
      ih (k + 1) (by omega) u (fun a => by rw [hmu, hm]) hupc hu11 hu10
    refine ⟨t, Steps.of_eq (hst.trans hstT) (by ring) (by ring), htpc, ht11, ht10, ht5.trans hu5,
      hreg.trans hregT (fun _ h => h) (fun _ h => h), fun a => by rw [hmT, hmu]⟩

/-- One pass from `pass:` — `li a1, 0x80`, then 7 bytes `lo + 7 .. lo + 1` into `a1` under the sentinel. -/
private theorem l15_pass {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_load_le_15) (s0 : MachineState) (lo : Nat) (hmem : lo + 8 ≤ 0x1000000)
    (s : MachineState) (hm : ∀ a, s.getMem a = s0.getMem a)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 1))
    (hx10 : s.getReg .x10 + 14#64 = BitVec.ofNat 64 (lo + 6 + 1)) :
    ∃ t : MachineState,
      Steps image s 36 36 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 7) ∧
      t.getReg .x11 = BitVec.ofNat 64 (2 ^ 63 + l15R s0 (lo + 1) 7) ∧
      t.getReg .x10 + 14#64 = BitVec.ofNat 64 lo ∧
      t.getReg .x5 = s.getReg .x5 ∧
      RegsPreserved loadLe15Clob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hsubP : CodeAt image (base + BitVec.ofNat 64 (4 * 1)) l15P := by
    simpa [l15P] using CodeAt.sub hcode 1 1 (by decide)
  have hstP := symRun_reloc l15PSym l15IndepP hsubP s hpc (by simp [Result.obligs, l15PSym.res, Oblig.all])
  set u1 := l15PSym.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 2) := by
    simp only [hu1, SymState.toState_pc, l15PSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregP : RegsPreserved loadLe15Clob s u1 := SymState.regsPreserved l15PresP s _
  have hmemP : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil l15MemP s _
  have hu1_10 : u1.getReg .x10 = s.getReg .x10 := by
    simp only [hu1, SymState.toState_getReg, l15PSym.res, RegFile.get, E.eval]
  have hu1_5 : u1.getReg .x5 = s.getReg .x5 := by
    simp only [hu1, SymState.toState_getReg, l15PSym.res, RegFile.get, E.eval]
  obtain ⟨t, hstL, htpc, ht11, ht10, ht5, hregL, hmemL⟩ :=
    l15_loop hcode s0 lo hmem 6 0 (by decide) u1 (fun a => by rw [hmemP, hm]) hu1pc
      (by simp [hu1, l15PSym.res, RegFile.get, E.eval, l15R])
      (by rw [hu1_10]; exact hx10)
  exact ⟨t, Steps.of_eq (hstP.trans hstL) (by simp [l15PSym.res]) (by simp [l15PSym.res]), htpc, ht11, ht10,
    ht5.trans hu1_5, hregP.trans hregL (fun _ h => h) (fun _ h => h), fun a => by rw [hmemL, hmemP]⟩

set_option maxRecDepth 100000 in
theorem loadLe15_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_load_le_15) (s : MachineState) (hpc : s.pc = base)
    (ptr : Word) (hmem : ptr.toNat + 15 ≤ 0x1000000)
    (ha0 : s.getReg .x10 = ptr) :
    ∃ t : MachineState,
      Steps image s 83 83 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (readBuffer s ptr.toNat 15).extractLsb' 0 64 ∧
      t.getReg .x11 = ((readBuffer s ptr.toNat 15).extractLsb' 64 56).zeroExtend 64 ∧
      RegsPreserved loadLe15Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  -- `li t0, 0`
  have hsubI : CodeAt image base l15Init := by
    simpa [l15Init] using CodeAt.sub hcode 0 1 (by decide)
  have hstI := symRun_reloc l15InitSym l15IndepInit hsubI s hpc
    (by simp [Result.obligs, l15InitSym.res, Oblig.all])
  set u1 := l15InitSym.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 1) := by
    simp only [hu1, SymState.toState_pc, l15InitSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregI : RegsPreserved loadLe15Clob s u1 := SymState.regsPreserved l15PresInit s _
  have hmemI : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil l15MemInit s _
  have hu1_5 : u1.getReg .x5 = 0#64 := by
    simp [hu1, l15InitSym.res, RegFile.get, E.eval]
  have hu1_10 : u1.getReg .x10 = ptr := by
    simp only [hu1, SymState.toState_getReg, l15InitSym.res, RegFile.get, E.eval, ha0]
  have h14 : ptr + 14#64 = BitVec.ofNat 64 (ptr.toNat + 14) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; rfl
  -- first pass: bytes 14..8
  obtain ⟨u2, hst1, hu2pc, hu2_11, hu2_10, hu2_5, hreg1, hmem1⟩ :=
    l15_pass hcode s (ptr.toNat + 7) (by omega) u1 hmemI hu1pc
      (by rw [hu1_10, h14])
  have hHlt : l15R s (ptr.toNat + 7 + 1) 7 < 2 ^ 56 := l15R_lt s (ptr.toNat + 7 + 1) 7
  -- `bnez t0, done` falls through; `mv t0, a1 ; bltz t0, pass` goes back
  have hsubM1 : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) l15M1 := by
    simpa [l15M1] using CodeAt.sub hcode 7 1 (by decide)
  have hstM1 := symRun_reloc l15M1Sym l15IndepM1 hsubM1 u2 hu2pc
    (by simp [Result.obligs, l15M1Sym.res, Oblig.all])
  set u3 := l15M1Sym.res.st.toState u2 _ with hu3
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 8) := by
    simp only [hu3, SymState.toState_pc, l15M1Sym.res, E.eval, BinOp.eval, CmpOp.eval, RegFile.get, hu2_5, hu1_5]
    exact bv_reloc_off base _ _ _ rfl
  have hreg2 : RegsPreserved loadLe15Clob u2 u3 := SymState.regsPreserved l15PresM1 u2 _
  have hmem2 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil l15MemM1 u2 _
  have hu3_11 : u3.getReg .x11 = u2.getReg .x11 := by
    simp only [hu3, SymState.toState_getReg, l15M1Sym.res, RegFile.get, E.eval]
  have hu3_10 : u3.getReg .x10 = u2.getReg .x10 := by
    simp only [hu3, SymState.toState_getReg, l15M1Sym.res, RegFile.get, E.eval]
  have hsubM2 : CodeAt image (base + BitVec.ofNat 64 (4 * 8)) l15M2 := by
    simpa [l15M2] using CodeAt.sub hcode 8 2 (by decide)
  have hstM2 := symRun_reloc l15M2Sym l15IndepM2 hsubM2 u3 hu3pc
    (by simp [Result.obligs, l15M2Sym.res, Oblig.all])
  set u4 := l15M2Sym.res.st.toState u3 _ with hu4
  have hsgn : (BitVec.ofNat 64 (2 ^ 63 + l15R s (ptr.toNat + 7 + 1) 7)).slt 0#64 = true := by
    rw [l15_sign _ (by omega)]; exact decide_eq_true (by omega)
  have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 1) := by
    simp only [hu4, SymState.toState_pc, l15M2Sym.res, E.eval, BinOp.eval, CmpOp.eval, RegFile.get, hu3_11, hu2_11,
      hsgn]
    exact bv_reloc_off base _ _ _ rfl
  have hreg3 : RegsPreserved loadLe15Clob u3 u4 := SymState.regsPreserved l15PresM2 u3 _
  have hmem3 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil l15MemM2 u3 _
  have hu4_5 : u4.getReg .x5 = BitVec.ofNat 64 (2 ^ 63 + l15R s (ptr.toNat + 7 + 1) 7) := by
    simp only [hu4, SymState.toState_getReg, l15M2Sym.res, RegFile.get, E.eval, BinOp.eval, hu3_11, hu2_11]
  have hu4_10 : u4.getReg .x10 = u2.getReg .x10 := by
    simp only [hu4, SymState.toState_getReg, l15M2Sym.res, RegFile.get, E.eval, hu3_10]
  -- second pass: bytes 7..1
  obtain ⟨u5, hst4, hu5pc, hu5_11, hu5_10, hu5_5, hreg4, hmem4⟩ :=
    l15_pass hcode s ptr.toNat (by omega) u4 (fun a => by rw [hmem3, hmem2, hmem1, hmemI]) hu4pc
      (by rw [hu4_10, hu2_10])
  -- `bnez t0, done` is taken
  have hstM1' := symRun_reloc l15M1Sym l15IndepM1 hsubM1 u5 hu5pc
    (by simp [Result.obligs, l15M1Sym.res, Oblig.all])
  set u6 := l15M1Sym.res.st.toState u5 _ with hu6
  have hne : (BitVec.ofNat 64 (2 ^ 63 + l15R s (ptr.toNat + 7 + 1) 7) != 0#64) = true := by
    rw [bne_iff_ne]; intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat] at this; simp at this; omega
  have hu6pc : u6.pc = base + BitVec.ofNat 64 (4 * 10) := by
    simp only [hu6, SymState.toState_pc, l15M1Sym.res, E.eval, BinOp.eval, CmpOp.eval, RegFile.get, hu5_5, hu4_5,
      hne]
    exact bv_reloc_off base _ _ _ rfl
  have hreg5 : RegsPreserved loadLe15Clob u5 u6 := SymState.regsPreserved l15PresM1 u5 _
  have hmem5 : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil l15MemM1 u5 _
  have hu6_11 : u6.getReg .x11 = BitVec.ofNat 64 (2 ^ 63 + l15R s (ptr.toNat + 1) 7) := by
    simp only [hu6, SymState.toState_getReg, l15M1Sym.res, RegFile.get, E.eval, hu5_11]
  have hu6_10 : u6.getReg .x10 + 14#64 = BitVec.ofNat 64 ptr.toNat := by
    simp only [hu6, SymState.toState_getReg, l15M1Sym.res, RegFile.get, E.eval]; exact hu5_10
  have hu6_5 : u6.getReg .x5 = BitVec.ofNat 64 (2 ^ 63 + l15R s (ptr.toNat + 7 + 1) 7) := by
    simp only [hu6, SymState.toState_getReg, l15M1Sym.res, RegFile.get, E.eval, hu5_5, hu4_5]
  have hmem06 : ∀ a, u6.getMem a = s.getMem a := fun a => by
    rw [hmem5, hmem4, hmem3, hmem2, hmem1, hmemI]
  -- `lbu t1, 14(a0)`: byte 0
  have hf_lbu : fetch image u6 = some (.base (.LBU .x6 .x10 14#12)) := by
    rw [CodeAt.fetch_at hcode 10 0x00e54303#32 rfl u6 hu6pc]; rfl
  have hse : signExtend12 14#12 = 14#64 := by decide
  have haddr : u6.getReg .x10 + signExtend12 14#12 = BitVec.ofNat 64 ptr.toNat := by rw [hse, hu6_10]
  have hstT := Steps.of_lbu hf_lbu (by rw [haddr]; exact accessValid_byte (by omega))
  set u7 := (u6.setReg .x6 ((u6.getByte (u6.getReg .x10 + signExtend12 14#12)).zeroExtend 64)).setPC (u6.pc + 4#64) with hu7
  have hu7pc : u7.pc = base + BitVec.ofNat 64 (4 * 11) := by
    rw [hu7, pc_setPC', hu6pc, BitVec.add_assoc]; rfl
  have hbyte6 : u6.getByte (BitVec.ofNat 64 ptr.toNat) = s.getByte (BitVec.ofNat 64 ptr.toNat) := by
    unfold MachineState.getByte; rw [hmem06]
  have hu7_6 : u7.getReg .x6 = BitVec.ofNat 64 (s.getByte (BitVec.ofNat 64 ptr.toNat)).toNat := by
    rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr, hbyte6,
      byte_zeroExtend_eq]
  have hu7_11 : u7.getReg .x11 = BitVec.ofNat 64 (2 ^ 63 + l15R s (ptr.toNat + 1) 7) := by
    rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu6_11]
  have hu7_5 : u7.getReg .x5 = BitVec.ofNat 64 (2 ^ 63 + l15R s (ptr.toNat + 7 + 1) 7) := by
    rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu6_5]
  have hreg6 : RegsPreserved loadLe15Clob u6 u7 := fun r hr => by
    have hne : Reg.x6 ≠ r := fun h => hr (by subst h; decide)
    rw [hu7, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne]
  have hmem6 : ∀ a, u7.getMem a = u6.getMem a := fun a => by
    rw [hu7, MachineState.getMem_setPC, MachineState.getMem_setReg]
  -- `slli a0, a1, 8 ; or a0, a0, t1 ; slli a1, t0, 8 ; srli a1, a1, 8 ; ret`
  have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) l15Fin := by
    simpa [l15Fin] using CodeAt.sub hcode 11 4 (by decide)
  have hstF := symRun_reloc l15FinSym l15IndepFin hsubF u7 hu7pc
    (by simp [Result.obligs, l15FinSym.res, Oblig.all])
  set u8 := l15FinSym.res.st.toState u7 _ with hu8
  have hu8pc : u8.pc = base + BitVec.ofNat 64 (4 * 15) := by
    simp only [hu8, SymState.toState_pc, l15FinSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hret := Steps.of_ret hcode 15 rfl u8 hu8pc
  have hreg7 : RegsPreserved loadLe15Clob u7 u8 := SymState.regsPreserved l15PresFin u7 _
  have hregAll : RegsPreserved loadLe15Clob s u8 := fun r hr => by
    rw [hreg7 r hr, hreg6 r hr, hreg5 r hr, hreg4 r hr, hreg3 r hr, hreg2 r hr, hreg1 r hr, hregI r hr]
  have hR : (readBuffer s ptr.toNat 15).toNat = l15R s ptr.toNat 15 := by rw [readBuffer_toNat]; rfl
  have hsplit := l15R_split s ptr.toNat
  have hLlt : l15R s (ptr.toNat + 1) 7 < 2 ^ 56 := l15R_lt s (ptr.toNat + 1) 7
  have hb := (s.getByte (BitVec.ofNat 64 ptr.toNat)).isLt
  refine ⟨_, Steps.of_eq
      (hstI.trans (hst1.trans (hstM1.trans (hstM2.trans (hst4.trans (hstM1'.trans (hstT.trans (hstF.trans hret))))))))
      (by simp [l15InitSym.res, l15M1Sym.res, l15M2Sym.res, l15FinSym.res])
      (by simp [l15InitSym.res, l15M1Sym.res, l15M2Sym.res, l15FinSym.res]), ?_, ?_, ?_, ?_, ?_⟩
  · change u8.getReg .x1 &&& ~~~1#64 = _; rw [hregAll .x1 (by decide)]
  · rw [MachineState.getReg_setPC]
    simp only [hu8, SymState.toState_getReg, l15FinSym.res, RegFile.get, E.eval, BinOp.eval, hu7_11, hu7_6]
    rw [l15_lo_step _ _ hb]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, hR, hsplit, BitVec.toNat_ofNat]
    simp only [Nat.shiftRight_zero]
    norm_num at hb hLlt hHlt ⊢; omega
  · rw [MachineState.getReg_setPC]
    simp only [hu8, SymState.toState_getReg, l15FinSym.res, RegFile.get, E.eval, BinOp.eval, hu7_5]
    rw [l15_hi_fin _ hHlt]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, hR, hsplit, BitVec.toNat_ofNat]
    simp only [Nat.shiftRight_eq_div_pow]
    norm_num at hb hLlt hHlt ⊢; omega
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregAll r hr
  · intro a; rw [MachineState.getMem_setPC, SymState.memEq_of_nil l15MemFin, hmem6, hmem06]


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
