import ShrincsGolfCandidate.S2795.Machine.Base

/-!
# 2,790 Unaligned Byte-I/O Subroutine Specifications (`LeafByteSpecs.lean`)

1. `loadLeBytes_spec` — `load_le_bytes` (11 insns, `5 + 6*n` cyc): unaligned 1..8 B LE load.
2. `loadLe15_spec` — `load_le_15` (43 insns, 43 cyc): straight-line unaligned 15 B LE load.
3. `storeLeBytes_spec` — `store_le_bytes` (6 insns, `2 + 4*n` cyc): unaligned 1..8 B LE store.
-/

namespace ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base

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

/-! ### 2. `load_le_15` (43 insns straight-line, 43 cyc) -/

def loadLe15Clob : List Reg := [.x5, .x6, .x10, .x11]

/-- One 3-insn byte-accumulate gadget: `lbu x6, off(x10); slli x6, x6, sh; or acc, acc, x6`. -/
private theorem step_lbu_slli_or {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code)
    (idx : Nat) (w0 w1 w2 : BitVec 32)
    (h0 : code[idx]? = some w0) (h1 : code[idx + 1]? = some w1) (h2 : code[idx + 2]? = some w2)
    (acc : Reg) (off : BitVec 12) (sh : BitVec 6)
    (hd0 : decodeInstruction w0 = some (.base (.LBU .x6 .x10 off)))
    (hd1 : decodeInstruction w1 = some (.base (.SLLI .x6 .x6 sh)))
    (hd2 : decodeInstruction w2 = some (.base (.OR acc acc .x6)))
    (hacc_ne0 : acc ≠ .x0) (hacc_ne6 : acc ≠ .x6)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx))
    (hval : accessValid (s.getReg .x10 + signExtend12 off) 1 = true) :
    let b := (s.getByte (s.getReg .x10 + signExtend12 off)).zeroExtend 64
    ∃ t : MachineState,
      Steps image s 3 3 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (idx + 3)) ∧
      t.getReg acc = s.getReg acc ||| (b <<< sh.toNat) ∧
      (∀ r, r ≠ .x6 → r ≠ acc → t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro b
  have hf0 : fetch image s = some (.base (.LBU .x6 .x10 off)) := by
    rw [CodeAt.fetch_at hcode idx w0 h0 s hpc, hd0]
  have hs0 := Steps.of_lbu hf0 hval
  set u1 := (s.setReg .x6 b).setPC (s.pc + 4#64) with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * (idx + 1)) := by
    rw [hu1, pc_setPC', hpc, BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl,
      bv_ofNat_add, show 4 * idx + 4 = 4 * (idx + 1) by omega]
  have hf1 : fetch image u1 = some (.base (.SLLI .x6 .x6 sh)) := by
    rw [CodeAt.fetch_at hcode (idx + 1) w1 h1 u1 hu1pc, hd1]
  have hs1 := Steps.of_slli hf1
  set u2 := (u1.setReg .x6 (u1.getReg .x6 <<< sh.toNat)).setPC (u1.pc + 4#64) with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * (idx + 2)) := by
    rw [hu2, pc_setPC', hu1pc, BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl,
      bv_ofNat_add, show 4 * (idx + 1) + 4 = 4 * (idx + 2) by omega]
  have hf2 : fetch image u2 = some (.base (.OR acc acc .x6)) := by
    rw [CodeAt.fetch_at hcode (idx + 2) w2 h2 u2 hu2pc, hd2]
  have hs2 := Steps.of_or hf2
  set u3 := (u2.setReg acc (u2.getReg acc ||| u2.getReg .x6)).setPC (u2.pc + 4#64) with hu3
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * (idx + 3)) := by
    rw [hu3, pc_setPC', hu2pc, BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl,
      bv_ofNat_add, show 4 * (idx + 2) + 4 = 4 * (idx + 3) by omega]
  have hu1_6 : u1.getReg .x6 = b := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have hu2_6 : u2.getReg .x6 = b <<< sh.toNat := by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu1_6]
  have hu2_acc : u2.getReg acc = s.getReg acc := by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hacc_ne6.symm,
      hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hacc_ne6.symm]
  refine ⟨u3, Steps.of_eq (hs0.trans (hs1.trans hs2)) rfl rfl, hu3pc, ?_, ?_, ?_⟩
  · rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hacc_ne0, hu2_acc, hu2_6]
  · intro r hr6 hra
    rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hra.symm,
      hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr6.symm,
      hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr6.symm]
  · intro a
    rw [hu3, MachineState.getMem_setPC, MachineState.getMem_setReg,
      hu2, MachineState.getMem_setPC, MachineState.getMem_setReg,
      hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]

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

theorem loadLe15_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_load_le_15) (s : MachineState) (hpc : s.pc = base)
    (ptr : Word) (hmem : ptr.toNat + 15 ≤ 0x1000000)
    (ha0 : s.getReg .x10 = ptr) :
    ∃ t : MachineState,
      Steps image s 43 43 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (readBuffer s ptr.toNat 15).extractLsb' 0 64 ∧
      t.getReg .x11 = ((readBuffer s ptr.toNat 15).extractLsb' 64 56).zeroExtend 64 ∧
      RegsPreserved loadLe15Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have haddr_off : ∀ (k : Nat) (hk : k < 15),
      ptr + signExtend12 (BitVec.ofNat 12 k) = BitVec.ofNat 64 (ptr.toNat + k) := by
    intro k hk
    have hse : signExtend12 (BitVec.ofNat 12 k) = BitVec.ofNat 64 k := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
        k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hse]
    conv_lhs => rw [show ptr = BitVec.ofNat 64 ptr.toNat from BitVec.eq_of_toNat_eq (by simp)]
    exact bv_ofNat_add _ _
  have hval_k : ∀ (k : Nat) (hk : k < 15),
      accessValid (ptr + signExtend12 (BitVec.ofNat 12 k)) 1 = true := by
    intro k hk; rw [haddr_off k hk]; exact accessValid_byte (by omega)
  -- Step 0: lbu x5, 0(x10)
  have hf0 : fetch image s = some (.base (.LBU .x5 .x10 0#12)) := by
    rw [CodeAt.fetch_at hcode 0 0x00054283#32 rfl s (by simpa using hpc)]; rfl
  have hs0 := Steps.of_lbu hf0 (by rw [ha0]; exact hval_k 0 (by decide))
  set u0 := (s.setReg .x5 ((s.getByte (s.getReg .x10 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64) with hu0
  have hu0_pc : u0.pc = base + BitVec.ofNat 64 (4 * 1) := by rw [hu0, pc_setPC', hpc]
  have hu0_10 : u0.getReg .x10 = ptr := by
    rw [hu0, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), ha0]
  have hu0_mem : ∀ a, u0.getMem a = s.getMem a := fun a => by
    rw [hu0, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hu0_5 : u0.getReg .x5 = BitVec.ofNat 64 (s.getByte (BitVec.ofNat 64 (ptr.toNat + 0))).toNat := by
    rw [hu0, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
      ha0, haddr_off 0 (by decide), byte_zeroExtend_eq]
  have hu0_reg : RegsPreserved loadLe15Clob s u0 := fun r hr => by
    have hne : Reg.x5 ≠ r := fun h => hr (by subst h; decide)
    rw [hu0, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne]
  -- Helper for chaining one byte into x5 or x11
  have hchain : ∀ (idx : Nat) (w0 w1 w2 : BitVec 32)
      (h0 : CODE_load_le_15[idx]? = some w0)
      (h1 : CODE_load_le_15[idx + 1]? = some w1)
      (h2 : CODE_load_le_15[idx + 2]? = some w2)
      (acc : Reg) (off_n : Nat) (k : Nat) (hoff : off_n < 15) (hk : k < 8)
      (hd0 : decodeInstruction w0 = some (.base (.LBU .x6 .x10 (BitVec.ofNat 12 off_n))))
      (hd1 : decodeInstruction w1 = some (.base (.SLLI .x6 .x6 (BitVec.ofNat 6 (8 * k)))))
      (hd2 : decodeInstruction w2 = some (.base (.OR acc acc .x6)))
      (hacc_ne0 : acc ≠ .x0) (hacc_ne6 : acc ≠ .x6) (hacc_ne10 : acc ≠ .x10) (hacc_in : acc ∈ loadLe15Clob)
      (st : MachineState) (accN : Nat) (haccLt : accN < 2 ^ (8 * k))
      (hst_pc : st.pc = base + BitVec.ofNat 64 (4 * idx))
      (hst_10 : st.getReg .x10 = ptr)
      (hst_acc : st.getReg acc = BitVec.ofNat 64 accN)
      (hst_mem : ∀ a, st.getMem a = s.getMem a)
      (hst_reg : RegsPreserved loadLe15Clob s st),
      ∃ st' : MachineState,
        Steps image st 3 3 st' ∧
        st'.pc = base + BitVec.ofNat 64 (4 * (idx + 3)) ∧
        st'.getReg .x10 = ptr ∧
        st'.getReg acc = BitVec.ofNat 64 (accN + (s.getByte (BitVec.ofNat 64 (ptr.toNat + off_n))).toNat * 2 ^ (8 * k)) ∧
        (∀ r, r ≠ .x6 → r ≠ acc → st'.getReg r = st.getReg r) ∧
        (∀ a, st'.getMem a = s.getMem a) ∧
        RegsPreserved loadLe15Clob s st' := by
    intro idx w0 w1 w2 h0 h1 h2 acc off_n k hoff hk hd0 hd1 hd2 hacc_ne0 hacc_ne6 hacc_ne10 hacc_in
      st accN haccLt hst_pc hst_10 hst_acc hst_mem hst_reg
    obtain ⟨st', hst3, hpc', hacc', hoth, hmem'⟩ :=
      step_lbu_slli_or hcode idx w0 w1 w2 h0 h1 h2 acc (BitVec.ofNat 12 off_n) (BitVec.ofNat 6 (8 * k))
        hd0 hd1 hd2 hacc_ne0 hacc_ne6 st hst_pc (by rw [hst_10]; exact hval_k off_n hoff)
    have hsh : (BitVec.ofNat 6 (8 * k)).toNat = 8 * k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hbyte_st : st.getByte (st.getReg .x10 + signExtend12 (BitVec.ofNat 12 off_n)) =
        s.getByte (BitVec.ofNat 64 (ptr.toNat + off_n)) := by
      rw [hst_10, haddr_off off_n hoff]; unfold MachineState.getByte; rw [hst_mem]
    refine ⟨st', hst3, hpc', by rw [hoth .x10 (by decide) hacc_ne10.symm, hst_10], ?_, hoth,
      fun a => (hmem' a).trans (hst_mem a), fun r hr => ?_⟩
    · rw [hacc', hst_acc, hsh, hbyte_st]
      exact or_byte_shift_eq haccLt hk
    · have hr6 : r ≠ .x6 := fun h => hr (by subst h; decide)
      have hra : r ≠ acc := fun h => hr (h ▸ hacc_in)
      rw [hoth r hr6 hra, hst_reg r hr]
  -- Chain bytes 1..7 into x5
  have hb_lt : ∀ m, (∑ i ∈ Finset.range m, (s.getByte (BitVec.ofNat 64 (ptr.toNat + i))).toNat * 2 ^ (8 * i)) < 2 ^ (8 * m) :=
    readBytesVal_lt s ptr.toNat
  have hu0_5' : u0.getReg .x5 = BitVec.ofNat 64 (∑ i ∈ Finset.range 1, (s.getByte (BitVec.ofNat 64 (ptr.toNat + i))).toNat * 2 ^ (8 * i)) := by
    simpa using hu0_5
  obtain ⟨u1, hs1, hp1, h10_1, h5_1, _, hm1, hr1⟩ :=
    hchain 1 _ _ _ rfl rfl rfl .x5 1 1 (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      u0 _ (hb_lt 1) hu0_pc hu0_10 hu0_5' hu0_mem hu0_reg
  have h5_1' : u1.getReg .x5 = BitVec.ofNat 64 (∑ i ∈ Finset.range 2, (s.getByte (BitVec.ofNat 64 (ptr.toNat + i))).toNat * 2 ^ (8 * i)) := by
    rw [Finset.sum_range_succ]; exact h5_1
  obtain ⟨u2, hs2, hp2, h10_2, h5_2, _, hm2, hr2⟩ :=
    hchain 4 _ _ _ rfl rfl rfl .x5 2 2 (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      u1 _ (hb_lt 2) hp1 h10_1 h5_1' hm1 hr1
  have h5_2' : u2.getReg .x5 = BitVec.ofNat 64 (∑ i ∈ Finset.range 3, (s.getByte (BitVec.ofNat 64 (ptr.toNat + i))).toNat * 2 ^ (8 * i)) := by
    rw [Finset.sum_range_succ]; exact h5_2
  obtain ⟨u3, hs3, hp3, h10_3, h5_3, _, hm3, hr3⟩ :=
    hchain 7 _ _ _ rfl rfl rfl .x5 3 3 (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      u2 _ (hb_lt 3) hp2 h10_2 h5_2' hm2 hr2
  have h5_3' : u3.getReg .x5 = BitVec.ofNat 64 (∑ i ∈ Finset.range 4, (s.getByte (BitVec.ofNat 64 (ptr.toNat + i))).toNat * 2 ^ (8 * i)) := by
    rw [Finset.sum_range_succ]; exact h5_3
  obtain ⟨u4, hs4, hp4, h10_4, h5_4, _, hm4, hr4⟩ :=
    hchain 10 _ _ _ rfl rfl rfl .x5 4 4 (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      u3 _ (hb_lt 4) hp3 h10_3 h5_3' hm3 hr3
  have h5_4' : u4.getReg .x5 = BitVec.ofNat 64 (∑ i ∈ Finset.range 5, (s.getByte (BitVec.ofNat 64 (ptr.toNat + i))).toNat * 2 ^ (8 * i)) := by
    rw [Finset.sum_range_succ]; exact h5_4
  obtain ⟨u5, hs5, hp5, h10_5, h5_5, _, hm5, hr5⟩ :=
    hchain 13 _ _ _ rfl rfl rfl .x5 5 5 (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      u4 _ (hb_lt 5) hp4 h10_4 h5_4' hm4 hr4
  have h5_5' : u5.getReg .x5 = BitVec.ofNat 64 (∑ i ∈ Finset.range 6, (s.getByte (BitVec.ofNat 64 (ptr.toNat + i))).toNat * 2 ^ (8 * i)) := by
    rw [Finset.sum_range_succ]; exact h5_5
  obtain ⟨u6, hs6, hp6, h10_6, h5_6, _, hm6, hr6⟩ :=
    hchain 16 _ _ _ rfl rfl rfl .x5 6 6 (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      u5 _ (hb_lt 6) hp5 h10_5 h5_5' hm5 hr5
  have h5_6' : u6.getReg .x5 = BitVec.ofNat 64 (∑ i ∈ Finset.range 7, (s.getByte (BitVec.ofNat 64 (ptr.toNat + i))).toNat * 2 ^ (8 * i)) := by
    rw [Finset.sum_range_succ]; exact h5_6
  obtain ⟨u7, hs7, hp7, h10_7, h5_7, _, hm7, hr7⟩ :=
    hchain 19 _ _ _ rfl rfl rfl .x5 7 7 (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      u6 _ (hb_lt 7) hp6 h10_6 h5_6' hm6 hr6
  have h5_lo : u7.getReg .x5 = BitVec.ofNat 64 (∑ i ∈ Finset.range 8, (s.getByte (BitVec.ofNat 64 (ptr.toNat + i))).toNat * 2 ^ (8 * i)) := by
    rw [Finset.sum_range_succ]; exact h5_7
  -- Step 22: lbu x11, 8(x10)
  have hf8 : fetch image u7 = some (.base (.LBU .x11 .x10 8#12)) := by
    rw [CodeAt.fetch_at hcode 22 0x00854583#32 rfl u7 hp7]; rfl
  have hs8 := Steps.of_lbu hf8 (by rw [h10_7]; exact hval_k 8 (by decide))
  set u8 := (u7.setReg .x11 ((u7.getByte (u7.getReg .x10 + signExtend12 8#12)).zeroExtend 64)).setPC (u7.pc + 4#64) with hu8
  have hp8 : u8.pc = base + BitVec.ofNat 64 (4 * 23) := by
    rw [hu8, pc_setPC', hp7, BitVec.add_assoc]; rfl
  have h10_8 : u8.getReg .x10 = ptr := by
    rw [hu8, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), h10_7]
  have h5_8 : u8.getReg .x5 = u7.getReg .x5 := by
    rw [hu8, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
  have hm8 : ∀ a, u8.getMem a = s.getMem a := fun a => by
    rw [hu8, MachineState.getMem_setPC, MachineState.getMem_setReg, hm7]
  have hr8 : RegsPreserved loadLe15Clob s u8 := fun r hr => by
    have hne : Reg.x11 ≠ r := fun h => hr (by subst h; decide)
    rw [hu8, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne, hr7 r hr]
  have h11_8 : u8.getReg .x11 = BitVec.ofNat 64 (∑ i ∈ Finset.range 1, (s.getByte (BitVec.ofNat 64 (ptr.toNat + 8 + i))).toNat * 2 ^ (8 * i)) := by
    simp only [Finset.sum_range_one, Nat.add_zero, Nat.mul_zero, pow_zero, Nat.mul_one]
    rw [hu8, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
      h10_7, haddr_off 8 (by decide)]
    have hb8 : u7.getByte (BitVec.ofNat 64 (ptr.toNat + 8)) = s.getByte (BitVec.ofNat 64 (ptr.toNat + 8)) := by
      unfold MachineState.getByte; rw [hm7]
    rw [hb8, byte_zeroExtend_eq]
  -- Chain bytes 9..14 into x11
  have hbh_lt : ∀ m, (∑ i ∈ Finset.range m, (s.getByte (BitVec.ofNat 64 (ptr.toNat + 8 + i))).toNat * 2 ^ (8 * i)) < 2 ^ (8 * m) :=
    readBytesVal_lt s (ptr.toNat + 8)
  obtain ⟨u9, hs9, hp9, h10_9, h11_9, ho9, hm9, hr9⟩ :=
    hchain 23 _ _ _ rfl rfl rfl .x11 9 1 (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      u8 _ (hbh_lt 1) hp8 h10_8 h11_8 hm8 hr8
  have h11_9' : u9.getReg .x11 = BitVec.ofNat 64 (∑ i ∈ Finset.range 2, (s.getByte (BitVec.ofNat 64 (ptr.toNat + 8 + i))).toNat * 2 ^ (8 * i)) := by
    rw [Finset.sum_range_succ, Nat.add_assoc]; exact h11_9
  obtain ⟨u10, hs10, hp10, h10_10, h11_10, ho10, hm10, hr10⟩ :=
    hchain 26 _ _ _ rfl rfl rfl .x11 10 2 (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      u9 _ (hbh_lt 2) hp9 h10_9 h11_9' hm9 hr9
  have h11_10' : u10.getReg .x11 = BitVec.ofNat 64 (∑ i ∈ Finset.range 3, (s.getByte (BitVec.ofNat 64 (ptr.toNat + 8 + i))).toNat * 2 ^ (8 * i)) := by
    rw [Finset.sum_range_succ, Nat.add_assoc]; exact h11_10
  obtain ⟨u11, hs11, hp11, h10_11, h11_11, ho11, hm11, hr11⟩ :=
    hchain 29 _ _ _ rfl rfl rfl .x11 11 3 (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      u10 _ (hbh_lt 3) hp10 h10_10 h11_10' hm10 hr10
  have h11_11' : u11.getReg .x11 = BitVec.ofNat 64 (∑ i ∈ Finset.range 4, (s.getByte (BitVec.ofNat 64 (ptr.toNat + 8 + i))).toNat * 2 ^ (8 * i)) := by
    rw [Finset.sum_range_succ, Nat.add_assoc]; exact h11_11
  obtain ⟨u12, hs12, hp12, h10_12, h11_12, ho12, hm12, hr12⟩ :=
    hchain 32 _ _ _ rfl rfl rfl .x11 12 4 (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      u11 _ (hbh_lt 4) hp11 h10_11 h11_11' hm11 hr11
  have h11_12' : u12.getReg .x11 = BitVec.ofNat 64 (∑ i ∈ Finset.range 5, (s.getByte (BitVec.ofNat 64 (ptr.toNat + 8 + i))).toNat * 2 ^ (8 * i)) := by
    rw [Finset.sum_range_succ, Nat.add_assoc]; exact h11_12
  obtain ⟨u13, hs13, hp13, h10_13, h11_13, ho13, hm13, hr13⟩ :=
    hchain 35 _ _ _ rfl rfl rfl .x11 13 5 (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      u12 _ (hbh_lt 5) hp12 h10_12 h11_12' hm12 hr12
  have h11_13' : u13.getReg .x11 = BitVec.ofNat 64 (∑ i ∈ Finset.range 6, (s.getByte (BitVec.ofNat 64 (ptr.toNat + 8 + i))).toNat * 2 ^ (8 * i)) := by
    rw [Finset.sum_range_succ, Nat.add_assoc]; exact h11_13
  obtain ⟨u14, hs14, hp14, _, h11_14, ho14, hm14, hr14⟩ :=
    hchain 38 _ _ _ rfl rfl rfl .x11 14 6 (by decide) (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      u13 _ (hbh_lt 6) hp13 h10_13 h11_13' hm13 hr13
  have h11_hi : u14.getReg .x11 = BitVec.ofNat 64 (∑ i ∈ Finset.range 7, (s.getByte (BitVec.ofNat 64 (ptr.toNat + 8 + i))).toNat * 2 ^ (8 * i)) := by
    rw [Finset.sum_range_succ, Nat.add_assoc]; exact h11_14
  have h5_14 : u14.getReg .x5 = u7.getReg .x5 := by
    rw [ho14 .x5 (by decide) (by decide), ho13 .x5 (by decide) (by decide),
      ho12 .x5 (by decide) (by decide), ho11 .x5 (by decide) (by decide),
      ho10 .x5 (by decide) (by decide), ho9 .x5 (by decide) (by decide), h5_8]
  -- Step 41: mv x10, x5 (`ADDI x10, x5, 0`) + Step 42: ret
  have hf41 : fetch image u14 = some (.base (.ADDI .x10 .x5 0#12)) := by
    rw [CodeAt.fetch_at hcode 41 0x00028513#32 rfl u14 hp14]; rfl
  have hs41 := Steps.of_addi hf41
  set u15 := (u14.setReg .x10 (u14.getReg .x5 + signExtend12 0#12)).setPC (u14.pc + 4#64) with hu15
  have hp15 : u15.pc = base + BitVec.ofNat 64 (4 * 42) := by
    rw [hu15, pc_setPC', hp14, BitVec.add_assoc]; rfl
  have hret := Steps.of_ret hcode 42 rfl u15 hp15
  have hsteps := hs0.trans (hs1.trans (hs2.trans (hs3.trans (hs4.trans (hs5.trans (hs6.trans (hs7.trans
    (hs8.trans (hs9.trans (hs10.trans (hs11.trans (hs12.trans (hs13.trans (hs14.trans (hs41.trans hret)))))))))))))))
  obtain ⟨hsplitLo, hsplitHi⟩ := readBuffer15_split s ptr.toNat
  refine ⟨_, Steps.of_eq hsteps rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · change u15.getReg .x1 &&& ~~~1#64 = _
    rw [hu15, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hr14 .x1 (by decide)]
  · rw [MachineState.getReg_setPC, hu15, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
      h5_14, h5_lo, hsplitLo]; simp [signExtend12]
  · rw [MachineState.getReg_setPC, hu15, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      h11_hi, hsplitHi]
  · intro r hr
    have hne10 : Reg.x10 ≠ r := fun h => hr (by subst h; decide)
    rw [MachineState.getReg_setPC, hu15, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne10, hr14 r hr]
  · intro a; rw [MachineState.getMem_setPC, hu15, MachineState.getMem_setPC, MachineState.getMem_setReg, hm14]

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

end ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
