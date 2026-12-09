import ShrincsGolfCandidate.M167_2832.Machine.Base

/-!
# `M167_2832` Unaligned Byte-I/O Subroutine Specifications (`LeafByteSpecs.lean`)

1. `loadLeBytes_spec` — `load_le_bytes` (11 insns, `5 + 6*n` cyc): unaligned 1..8 B LE load.
2. `loadLe15_spec` — `load_le_15` (43 insns, 43 cyc): straight-line unaligned 15 B LE load.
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

/-! ### 1. `load_le_bytes` (9 insns: 2 init + 5 backwards loop + 2 fin) -/

private def llbInit : List (BitVec 32) := CODE_load_le_bytes.take 2
private def llbDec  : List (BitVec 32) := (CODE_load_le_bytes.drop 2).take 1
private def llbBody : List (BitVec 32) := (CODE_load_le_bytes.drop 4).take 3
private def llbFin  : List (BitVec 32) := (CODE_load_le_bytes.drop 7).take 1

shrincs_block llbInitSym := symRun {} llbInit 0x1000#64 6
shrincs_block llbDecSym  := symRun {} llbDec  0x1000#64 4
shrincs_block llbBodySym := symRun {} llbBody 0x1000#64 8
shrincs_block llbFinSym  := symRun {} llbFin  0x1000#64 4

private theorem llbIndepInit : allPcIndep llbInit = true := rfl
private theorem llbIndepDec  : allPcIndep llbDec  = true := rfl
private theorem llbIndepBody : allPcIndep llbBody = true := rfl
private theorem llbIndepFin  : allPcIndep llbFin  = true := rfl

def loadLeBytesClob : List Reg := [.x5, .x6, .x7, .x10, .x28]
private theorem llbPresInit : regFilePreserved loadLeBytesClob llbInitSym.res.st.regs = true := rfl
private theorem llbPresDec  : regFilePreserved loadLeBytesClob llbDecSym.res.st.regs  = true := rfl
private theorem llbPresBody : regFilePreserved loadLeBytesClob llbBodySym.res.st.regs = true := rfl
private theorem llbPresFin  : regFilePreserved loadLeBytesClob llbFinSym.res.st.regs  = true := rfl
private theorem llbMemInit  : llbInitSym.res.st.mem = [] := rfl
private theorem llbMemDec   : llbDecSym.res.st.mem  = [] := rfl
private theorem llbMemBody  : llbBodySym.res.st.mem = [] := rfl
private theorem llbMemFin   : llbFinSym.res.st.mem  = [] := rfl

/-- Prepend a low byte `b` to an accumulator `acc < 2^(8*m)` shifted left by 8 bits. -/
private theorem shl8_or_byte_eq {acc : Nat} {b : BitVec 8} {m : Nat}
    (hacc : acc < 2 ^ (8 * m)) (hm : m < 8) :
    (BitVec.ofNat 64 acc <<< 8) ||| b.zeroExtend 64 =
      BitVec.ofNat 64 (b.toNat + acc * 2 ^ 8) := by
  have hacc64 : acc < 2 ^ 64 := lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by decide) (by omega))
  have hmul64 : acc * 2 ^ 8 < 2 ^ 64 := by
    have h1 : acc * 2 ^ 8 < 2 ^ (8 * m) * 2 ^ 8 := Nat.mul_lt_mul_of_pos_right hacc (by decide)
    have h2 : (2 : Nat) ^ (8 * m) * 2 ^ 8 ≤ 2 ^ 64 := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_lt_of_le h1 h2
  rw [byte_zeroExtend_eq, BitVec.or_comm]
  have hsh : BitVec.ofNat 64 acc <<< 8 = BitVec.ofNat 64 acc <<< (8 * 1) := rfl
  rw [hsh]
  exact bv_or_shift_eq_add b.isLt (by decide) hmul64

private theorem sum_prepend_byte (s : MachineState) (p m : Nat) :
    (s.getByte (BitVec.ofNat 64 p)).toNat +
      (∑ i ∈ Finset.range m, (s.getByte (BitVec.ofNat 64 (p + 1 + i))).toNat * 2 ^ (8 * i)) * 2 ^ 8 =
    ∑ i ∈ Finset.range (m + 1), (s.getByte (BitVec.ofNat 64 (p + i))).toNat * 2 ^ (8 * i) := by
  rw [Finset.sum_range_succ', Nat.add_zero, Nat.mul_zero, pow_zero, Nat.mul_one, Nat.add_comm]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [show p + (i + 1) = p + 1 + i by omega, show 8 * (i + 1) = 8 * i + 8 by omega,
    pow_add, Nat.mul_assoc]

private theorem llb_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_load_le_bytes)
    (ptr0 : Nat) (n : Nat) (hn8 : n ≤ 8) (hmem : ptr0 + n ≤ 0x1000000) :
    ∀ (rem : Nat) (_hrem : rem + 1 ≤ n) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 2) →
      s.getReg .x5 = BitVec.ofNat 64
        (∑ i ∈ Finset.range (n - (rem + 1)),
          (s.getByte (BitVec.ofNat 64 (ptr0 + (rem + 1) + i))).toNat * 2 ^ (8 * i)) →
      s.getReg .x7 = BitVec.ofNat 64 (ptr0 + (rem + 1)) →
      s.getReg .x10 = BitVec.ofNat 64 ptr0 →
      ∃ t : MachineState,
        Steps image s (5 * (rem + 1)) (5 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 7) ∧
        t.getReg .x5 = BitVec.ofNat 64
          (∑ i ∈ Finset.range n, (s.getByte (BitVec.ofNat 64 (ptr0 + i))).toNat * 2 ^ (8 * i)) ∧
        RegsPreserved loadLeBytesClob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  have hstep1 : ∀ (rem : Nat) (hrem : rem + 1 ≤ n) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 2) →
      s.getReg .x5 = BitVec.ofNat 64
        (∑ i ∈ Finset.range (n - (rem + 1)),
          (s.getByte (BitVec.ofNat 64 (ptr0 + (rem + 1) + i))).toNat * 2 ^ (8 * i)) →
      s.getReg .x7 = BitVec.ofNat 64 (ptr0 + (rem + 1)) →
      s.getReg .x10 = BitVec.ofNat 64 ptr0 →
      ∃ u : MachineState,
        Steps image s 5 5 u ∧
        u.pc = base + BitVec.ofNat 64 (4 * (if rem = 0 then 7 else 2)) ∧
        u.getReg .x5 = BitVec.ofNat 64
          (∑ i ∈ Finset.range (n - rem),
            (s.getByte (BitVec.ofNat 64 (ptr0 + rem + i))).toNat * 2 ^ (8 * i)) ∧
        u.getReg .x7 = BitVec.ofNat 64 (ptr0 + rem) ∧
        u.getReg .x10 = BitVec.ofNat 64 ptr0 ∧
        RegsPreserved loadLeBytesClob s u ∧
        (∀ a, u.getMem a = s.getMem a) := by
    intro rem hrem s hpc hx5 hx7 hx10
    have hsubD : CodeAt image (base + BitVec.ofNat 64 (4 * 2)) llbDec := by
      simpa [llbDec] using CodeAt.sub hcode 2 1 (by decide)
    have hstD := symRun_reloc llbDecSym llbIndepDec hsubD s hpc
      (by simp [Result.obligs, llbDecSym.res, Oblig.all])
    set u0 := llbDecSym.res.st.toState s _ with hu0
    have hregD : RegsPreserved loadLeBytesClob s u0 := SymState.regsPreserved llbPresDec s _
    have hmemD : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil llbMemDec s _
    have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 3) := by
      simp only [hu0, SymState.toState_pc, llbDecSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hdec7 : BitVec.ofNat 64 (ptr0 + (rem + 1)) + (-1#64 : Word) = BitVec.ofNat 64 (ptr0 + rem) := by
      have h1 : BitVec.ofNat 64 (ptr0 + rem) + 1#64 = BitVec.ofNat 64 (ptr0 + (rem + 1)) := by
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      rw [← h1, BitVec.add_assoc]; simp
    have hu0_7 : u0.getReg .x7 = BitVec.ofNat 64 (ptr0 + rem) := by
      simp only [hu0, SymState.toState_getReg, llbDecSym.res, RegFile.get, E.eval, BinOp.eval, hx7]
      exact hdec7
    have hu0_5 : u0.getReg .x5 = s.getReg .x5 := by
      simp only [hu0, SymState.toState_getReg, llbDecSym.res, RegFile.get, E.eval]
    have hu0_10 : u0.getReg .x10 = BitVec.ofNat 64 ptr0 := by
      simp only [hu0, SymState.toState_getReg, llbDecSym.res, RegFile.get, E.eval, hx10]
    have hf_lbu : fetch image u0 = some (.base (.LBU .x28 .x7 0#12)) := by
      rw [CodeAt.fetch_at hcode 3 0x0003ce03#32 rfl u0 hu0pc]; rfl
    have haddr : u0.getReg .x7 + signExtend12 0#12 = BitVec.ofNat 64 (ptr0 + rem) := by
      rw [hu0_7]; simp [signExtend12]
    have hval : accessValid (u0.getReg .x7 + signExtend12 0#12) 1 = true := by
      rw [haddr]; exact accessValid_byte (by omega)
    have hstLbu := Steps.of_lbu hf_lbu hval
    set u1 := (u0.setReg .x28 ((u0.getByte (u0.getReg .x7 + signExtend12 0#12)).zeroExtend 64)).setPC (u0.pc + 4#64) with hu1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 4) := by
      rw [hu1, pc_setPC', hu0pc, BitVec.add_assoc]; rfl
    have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 4)) llbBody := by
      simpa [llbBody] using CodeAt.sub hcode 4 3 (by decide)
    have hstB := symRun_reloc llbBodySym llbIndepBody hsubB u1 hu1pc
      (by simp [Result.obligs, llbBodySym.res, Oblig.all])
    set u2 := llbBodySym.res.st.toState u1 _ with hu2
    have hreg1 : RegsPreserved loadLeBytesClob u0 u1 := fun r hr => by
      have hne : Reg.x28 ≠ r := fun h => hr (by subst h; decide)
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne]
    have hreg2 : RegsPreserved loadLeBytesClob u1 u2 := SymState.regsPreserved llbPresBody u1 _
    have hmem1 : ∀ a, u1.getMem a = s.getMem a := fun a => by
      rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemD]
    have hu1_5 : u1.getReg .x5 = s.getReg .x5 := by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu0_5]
    have hu1_7 : u1.getReg .x7 = BitVec.ofNat 64 (ptr0 + rem) := by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu0_7]
    have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 ptr0 := by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu0_10]
    have hu1_28 : u1.getReg .x28 = (s.getByte (BitVec.ofNat 64 (ptr0 + rem))).zeroExtend 64 := by
      rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr]
      unfold MachineState.getByte; rw [hmemD]
    have hne_eq : (BitVec.ofNat 64 (ptr0 + rem) != BitVec.ofNat 64 ptr0) = decide (rem ≠ 0) := by
      by_cases hr0 : rem = 0
      · subst hr0; simp
      · have hne : BitVec.ofNat 64 (ptr0 + rem) ≠ BitVec.ofNat 64 ptr0 := by
          intro h; have h1 := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1; omega
        simp [hr0, hne]
    refine ⟨u2, Steps.of_eq (hstD.trans (hstLbu.trans hstB))
        (by simp [llbDecSym.res, llbBodySym.res]) (by simp [llbDecSym.res, llbBodySym.res]),
      ?_, ?_,
      by simp only [hu2, SymState.toState_getReg, llbBodySym.res, RegFile.get, E.eval, hu1_7],
      by simp only [hu2, SymState.toState_getReg, llbBodySym.res, RegFile.get, E.eval, hu1_10],
      hregD.trans (hreg1.trans hreg2 (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [SymState.memEq_of_nil llbMemBody, hmem1]⟩
    · simp only [hu2, SymState.toState_pc, llbBodySym.res, E.eval, CmpOp.eval, hu1_7, hu1_10, hne_eq]
      by_cases hr0 : rem = 0
      · simp only [hr0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      · simp only [hr0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
    · simp only [hu2, SymState.toState_getReg, llbBodySym.res, RegFile.get, E.eval, BinOp.eval,
        hu1_5, hu1_28, hx5, show (8#64 : Word).toNat % 64 = 8 from rfl]
      rw [shl8_or_byte_eq (readBytesVal_lt s (ptr0 + (rem + 1)) (n - (rem + 1))) (by omega)]
      have hsucc : n - rem = (n - (rem + 1)) + 1 := by omega
      rw [hsucc, show ptr0 + (rem + 1) = ptr0 + rem + 1 by omega, sum_prepend_byte]
  intro rem
  induction rem with
  | zero =>
    intro hrem s hpc hx5 hx7 hx10
    obtain ⟨u, hst, hpc', hx5', _, _, hreg, hmem⟩ := hstep1 0 hrem s hpc hx5 hx7 hx10
    exact ⟨u, hst, by simpa using hpc', by simpa using hx5', hreg, hmem⟩
  | succ r ih =>
    intro hrem s hpc hx5 hx7 hx10
    obtain ⟨u, hst1, hupc, hu5, hu7, hu10, hreg1, hmem1⟩ := hstep1 (r + 1) hrem s hpc hx5 hx7 hx10
    have hbyte1 : ∀ a, u.getByte a = s.getByte a := fun a => by unfold MachineState.getByte; rw [hmem1]
    obtain ⟨t, hstT, htpc, ht5, hregT, hmemT⟩ :=
      ih (by omega) u (by simpa using hupc) (by simpa [hbyte1] using hu5) hu7 hu10
    exact ⟨t, Steps.of_eq (hst1.trans hstT) (by omega) (by omega),
      htpc, by simpa [hbyte1] using ht5,
      hreg1.trans hregT (fun _ h => h) (fun _ h => h),
      fun a => by rw [hmemT, hmem1]⟩

theorem loadLeBytes_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_load_le_bytes) (s : MachineState) (hpc : s.pc = base)
    (ptr : Word) (n : Nat) (hn1 : 1 ≤ n) (hn8 : n ≤ 8) (hmem : ptr.toNat + n ≤ 0x1000000)
    (ha0 : s.getReg .x10 = ptr) (ha1 : s.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ t : MachineState,
      Steps image s (4 + 5 * n) (4 + 5 * n) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (readBuffer s ptr.toNat n).toNat ∧
      RegsPreserved loadLeBytesClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsubI : CodeAt image base llbInit := by
    simpa [llbInit] using CodeAt.sub hcode 0 2 (by decide)
  have hstI := symRun_reloc llbInitSym llbIndepInit hsubI s hpc
    (by simp [Result.obligs, llbInitSym.res, Oblig.all])
  set u1 := llbInitSym.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 2) := by
    simp only [hu1, SymState.toState_pc, llbInitSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregI : RegsPreserved loadLeBytesClob s u1 := SymState.regsPreserved llbPresInit s _
  have hmemI : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil llbMemInit s _
  have hbyteI : ∀ a, u1.getByte a = s.getByte a := fun a => by unfold MachineState.getByte; rw [hmemI]
  have hptr_eq : ptr = BitVec.ofNat 64 ptr.toNat := BitVec.eq_of_toNat_eq (by simp)
  obtain ⟨u2, hstL, hu2pc, hu2_5, hregL, hmemL⟩ :=
    llb_loop hcode ptr.toNat n hn8 hmem (n - 1) (by omega) u1 hu1pc
      (by simp only [show n - (n - 1 + 1) = 0 by omega, Finset.range_zero, Finset.sum_empty]
          simp [hu1, llbInitSym.res, RegFile.get, E.eval])
      (by simp only [show n - 1 + 1 = n by omega, hu1, SymState.toState_getReg, llbInitSym.res,
            RegFile.get, E.eval, BinOp.eval, ha0, ha1]
          conv_lhs => rw [hptr_eq]
          exact bv_ofNat_add _ _)
      (by simp only [hu1, SymState.toState_getReg, llbInitSym.res, RegFile.get, E.eval, ha0]
          exact hptr_eq)
  have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) llbFin := by
    simpa [llbFin] using CodeAt.sub hcode 7 1 (by decide)
  have hstF := symRun_reloc llbFinSym llbIndepFin hsubF u2 hu2pc
    (by simp [Result.obligs, llbFinSym.res, Oblig.all])
  set u3 := llbFinSym.res.st.toState u2 _ with hu3
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 8) := by
    simp only [hu3, SymState.toState_pc, llbFinSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hret := Steps.of_ret hcode 8 rfl u3 hu3pc
  have hregF : RegsPreserved loadLeBytesClob u2 u3 := SymState.regsPreserved llbPresFin u2 _
  have hregAll := hregI.trans (hregL.trans hregF (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
  refine ⟨_, Steps.of_eq (hstI.trans (hstL.trans (hstF.trans hret)))
      (by simp [llbInitSym.res, llbFinSym.res]; omega)
      (by simp [llbInitSym.res, llbFinSym.res]; omega), ?_, ?_, ?_, ?_⟩
  · change u3.getReg .x1 &&& ~~~1#64 = _; rw [hregAll .x1 (by decide)]
  · rw [MachineState.getReg_setPC]
    simp only [hu3, SymState.toState_getReg, llbFinSym.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero,
      hu2_5, hbyteI, readBuffer_toNat]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregAll r hr
  · intro a; rw [MachineState.getMem_setPC, SymState.memEq_of_nil llbMemFin, hmemL, hmemI]

/-! ### 2. `load_le_15` (17 insns aligned 3-`ld`, 8 or 17 cyc) -/

def loadLe15Clob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x28]

private def ll15Head : List (BitVec 32) := CODE_load_le_15.take 5
private def ll15Unal : List (BitVec 32) := (CODE_load_le_15.drop 5).take 9
private def ll15Mask : List (BitVec 32) := (CODE_load_le_15.drop 14).take 2

shrincs_block ll15HeadSym := symRun {} ll15Head 0x1000#64 8
shrincs_block ll15UnalSym := symRun {} ll15Unal 0x1000#64 12
shrincs_block ll15MaskSym := symRun {} ll15Mask 0x1000#64 6

private theorem ll15IndepHead : allPcIndep ll15Head = true := rfl
private theorem ll15IndepUnal : allPcIndep ll15Unal = true := rfl
private theorem ll15IndepMask : allPcIndep ll15Mask = true := rfl

private theorem ll15PresHead : regFilePreserved loadLe15Clob ll15HeadSym.res.st.regs = true := rfl
private theorem ll15PresUnal : regFilePreserved loadLe15Clob ll15UnalSym.res.st.regs = true := rfl
private theorem ll15PresMask : regFilePreserved loadLe15Clob ll15MaskSym.res.st.regs = true := rfl

private theorem ll15MemHead : ll15HeadSym.res.st.mem = [] := rfl
private theorem ll15MemUnal : ll15UnalSym.res.st.mem = [] := rfl
private theorem ll15MemMask : ll15MaskSym.res.st.mem = [] := rfl

private theorem bv_and_neg8_toNat (x : Word) :
    (x &&& 18446744073709551608#64).toNat = x.toNat - x.toNat % 8 := by
  have h : x &&& 18446744073709551608#64 = alignToDword x := rfl
  rw [h, alignToDword_toNat]

private theorem bv_and_7_toNat (x : Word) :
    (x &&& 7#64).toNat = x.toNat % 8 := by
  have h : (x &&& 7#64) = BitVec.ofNat 64 (x.toNat % 8) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    have h7 : Nat.testBit 7 i = decide (i < 3) := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | rfl | h3
      · rfl
      · rfl
      · rfl
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) h3))]
        simp [show ¬(i < 3) by omega]
    simp only [hi, decide_true, Bool.true_and, h7]
    by_cases h3 : i < 3
    · simp only [h3, decide_true, Bool.and_true]
      have hdiv : (x.toNat % 8) / 2 ^ i % 2 = x.toNat / 2 ^ i % 2 := by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> omega
      simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    · simp only [h3, decide_false, Bool.and_false]
      exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt x.toNat (by decide : 0 < 2 ^ 3))
        (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  rw [h, bv_ofNat_toNat_of_lt (by omega)]

private theorem readBuffer15_bit_eq (s : MachineState) (ptr : Word)
    (hmem : ptr.toNat + 24 ≤ 0x1000000) (b : Nat) (hb : b < 120) :
    let a := ptr &&& 18446744073709551608#64
    let r := ptr.toNat % 8
    (readBuffer s ptr.toNat 15).getLsbD b =
      (s.getMem (a + BitVec.ofNat 64 (8 * ((8 * r + b) / 64)))).getLsbD ((8 * r + b) % 64) := by
  intro a r
  have ha_toNat : a.toNat = ptr.toNat - r := bv_and_neg8_toNat ptr
  have hal : a.toNat % 8 = 0 := by omega
  have hlt8 : r < 8 := Nat.mod_lt _ (by decide)
  rw [readBuffer_getLsbD s ptr.toNat 15 b hb]
  have hptr_eq : ptr.toNat + b / 8 = a.toNat + (8 * ((8 * r + b) / 64) + ((8 * r + b) % 64) / 8) := by omega
  rw [hptr_eq, getByte_aligned_eq s a hal ((8 * r + b) / 64) (((8 * r + b) % 64) / 8) (by omega) (by omega),
      extractByte_getLsbD]
  have hlt_b8 : b % 8 < 8 := Nat.mod_lt _ (by decide)
  simp only [hlt_b8, decide_true, Bool.true_and]
  congr 1; omega

private theorem shl_shr_mask56_getLsbD (w : Word) (i : Nat) (hi : i < 64) :
    ((w <<< 8) >>> 8).getLsbD i = (decide (i < 56) && w.getLsbD i) := by
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases h56 : i < 56
  · simp [h56, show 8 + i < 64 by omega, show ¬(8 + i < 8) by omega]
  · simp [h56, show ¬(8 + i < 64) by omega]

theorem loadLe15_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_load_le_15) (s : MachineState) (hpc : s.pc = base)
    (ptr : Word) (hmem : ptr.toNat + 24 ≤ 0x1000000)
    (ha0 : s.getReg .x10 = ptr) :
    ∃ t : MachineState, ∃ k : Nat,
      k ≤ 17 ∧
      Steps image s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (readBuffer s ptr.toNat 15).extractLsb' 0 64 ∧
      t.getReg .x11 = ((readBuffer s ptr.toNat 15).extractLsb' 64 56).zeroExtend 64 ∧
      RegsPreserved loadLe15Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  set a : Word := ptr &&& 18446744073709551608#64 with ha_def
  set r : Nat := ptr.toNat % 8 with hr_def
  have ha_toNat : a.toNat = ptr.toNat - r := bv_and_neg8_toNat ptr
  have hr_lt : r < 8 := Nat.mod_lt _ (by decide)
  have ha_mod8 : a.toNat % 8 = 0 := by omega
  have ha0_valid : accessValid a 8 = true :=
    accessValid_of_nat a 8 (by unfold MEMORY_BYTES; omega) ha_mod8
  have ha8_toNat : (a + 8#64).toNat = a.toNat + 8 := by
    rw [BitVec.toNat_add, show (8#64 : Word).toNat = 8 from rfl]; omega
  have ha8_valid : accessValid (a + 8#64) 8 = true :=
    accessValid_of_nat (a + 8#64) 8 (by rw [ha8_toNat]; unfold MEMORY_BYTES; omega) (by rw [ha8_toNat]; omega)
  have ha16_toNat : (a + 16#64).toNat = a.toNat + 16 := by
    rw [BitVec.toNat_add, show (16#64 : Word).toNat = 16 from rfl]; omega
  have ha16_valid : accessValid (a + 16#64) 8 = true :=
    accessValid_of_nat (a + 16#64) 8 (by rw [ha16_toNat]; unfold MEMORY_BYTES; omega) (by rw [ha16_toNat]; omega)
  have hand7 : ptr &&& 7#64 = BitVec.ofNat 64 r := by
    apply BitVec.eq_of_toNat_eq; rw [bv_and_7_toNat, bv_ofNat_toNat_of_lt (by omega)]
  have hsubH : CodeAt image base ll15Head := by
    simpa [ll15Head] using CodeAt.sub hcode 0 5 (by decide)
  have hstH := symRun_reloc ll15HeadSym ll15IndepHead hsubH s hpc
    (by simp only [Result.obligs, ll15HeadSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          ha0, BitVec.add_zero, and_true]
        exact ⟨ha8_valid, ha0_valid⟩)
  set u1 := ll15HeadSym.res.st.toState s _ with hu1
  have hregH : RegsPreserved loadLe15Clob s u1 := SymState.regsPreserved ll15PresHead s _
  have hmemH : ∀ addr, u1.getMem addr = s.getMem addr := SymState.memEq_of_nil ll15MemHead s _
  have hu1_5 : u1.getReg .x5 = a := by
    simp only [hu1, SymState.toState_getReg, ll15HeadSym.res, RegFile.get, E.eval, BinOp.eval, ha0, ha_def]
  have hu1_6 : u1.getReg .x6 = BitVec.ofNat 64 r := by
    simp only [hu1, SymState.toState_getReg, ll15HeadSym.res, RegFile.get, E.eval, BinOp.eval, ha0, hand7]
  have hu1_10 : u1.getReg .x10 = s.getMem a := by
    simp only [hu1, SymState.toState_getReg, ll15HeadSym.res, RegFile.get, E.eval, BinOp.eval,
      Addr.eval, ha0, BitVec.add_zero, ha_def]
  have hu1_11 : u1.getReg .x11 = s.getMem (a + 8#64) := by
    simp only [hu1, SymState.toState_getReg, ll15HeadSym.res, RegFile.get, E.eval, BinOp.eval,
      Addr.eval, ha0, ha_def]
  have hsubM : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) ll15Mask := by
    simpa [ll15Mask] using CodeAt.sub hcode 14 2 (by decide)
  by_cases hr0 : r = 0
  · -- Aligned fast path (`ptr % 8 = 0`): 5 + 2 + 1 = 8 cycles
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 14) := by
      simp only [hu1, SymState.toState_pc, ll15HeadSym.res, E.eval, BinOp.eval, CmpOp.eval, ha0, hand7, hr0]
      exact bv_reloc_eq base _ _ rfl
    have hstM := symRun_reloc ll15MaskSym ll15IndepMask hsubM u1 hu1pc
      (by simp [Result.obligs, ll15MaskSym.res, Oblig.all])
    set u2 := ll15MaskSym.res.st.toState u1 _ with hu2
    have hregM : RegsPreserved loadLe15Clob u1 u2 := SymState.regsPreserved ll15PresMask u1 _
    have hmemM : ∀ addr, u2.getMem addr = s.getMem addr := fun addr => by
      rw [SymState.memEq_of_nil ll15MemMask, hmemH]
    have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 16) := by
      simp only [hu2, SymState.toState_pc, ll15MaskSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hret := Steps.of_ret hcode 16 rfl u2 hu2pc
    have hregAll := hregH.trans hregM (fun _ h => h) (fun _ h => h)
    refine ⟨_, 8, by decide, Steps.of_eq (hstH.trans (hstM.trans hret))
        (by simp [ll15HeadSym.res, ll15MaskSym.res]) (by simp [ll15HeadSym.res, ll15MaskSym.res]),
      ?_, ?_, ?_, fun reg hr => by rw [MachineState.getReg_setPC]; exact hregAll reg hr,
      fun addr => by rw [MachineState.getMem_setPC, hmemM]⟩
    · change u2.getReg .x1 &&& ~~~1#64 = _; rw [hregAll .x1 (by decide)]
    · rw [MachineState.getReg_setPC]
      simp only [hu2, SymState.toState_getReg, ll15MaskSym.res, RegFile.get, E.eval, hu1_10]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_extractLsb', Nat.zero_add, readBuffer15_bit_eq s ptr hmem i (by omega)]
      simp only [hi, decide_true, Bool.true_and, ← hr_def, hr0, Nat.mul_zero, Nat.zero_add,
        Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, BitVec.ofNat_eq_ofNat, BitVec.add_zero, ha_def]
    · rw [MachineState.getReg_setPC]
      simp only [hu2, SymState.toState_getReg, ll15MaskSym.res, RegFile.get, E.eval, BinOp.eval,
        hu1_11, show (8#64 : Word).toNat % 64 = 8 from rfl]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [shl_shr_mask56_getLsbD _ i hi, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
      by_cases h56 : i < 56
      · simp only [hi, h56, decide_true, Bool.true_and]
        rw [readBuffer15_bit_eq s ptr hmem (64 + i) (by omega)]
        simp only [← hr_def, hr0, Nat.mul_zero, Nat.zero_add,
          show (64 + i) / 64 = 1 by omega, show (64 + i) % 64 = i by omega, ha_def]
      · simp [h56]
  · -- Unaligned path (`1 ≤ ptr % 8 < 8`): 5 + 9 + 2 + 1 = 17 cycles
    have hr_ne : (BitVec.ofNat 64 r == 0#64) = false := by
      have h : BitVec.ofNat 64 r ≠ 0#64 := fun heq => by
        have h1 := congrArg BitVec.toNat heq; rw [bv_ofNat_toNat_of_lt (by omega)] at h1; exact hr0 h1
      exact beq_false_of_ne h
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 5) := by
      simp only [hu1, SymState.toState_pc, ll15HeadSym.res, E.eval, BinOp.eval, CmpOp.eval, ha0, hand7,
        hr_ne, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    have hsubU : CodeAt image (base + BitVec.ofNat 64 (4 * 5)) ll15Unal := by
      simpa [ll15Unal] using CodeAt.sub hcode 5 9 (by decide)
    have hstU := symRun_reloc ll15UnalSym ll15IndepUnal hsubU u1 hu1pc
      (by simp only [Result.obligs, ll15UnalSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hu1_5, and_true]; exact ha16_valid)
    set u2 := ll15UnalSym.res.st.toState u1 _ with hu2
    have hregU : RegsPreserved loadLe15Clob u1 u2 := SymState.regsPreserved ll15PresUnal u1 _
    have hmemU : ∀ addr, u2.getMem addr = s.getMem addr := fun addr => by
      rw [SymState.memEq_of_nil ll15MemUnal, hmemH]
    have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 14) := by
      simp only [hu2, SymState.toState_pc, ll15UnalSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hstM := symRun_reloc ll15MaskSym ll15IndepMask hsubM u2 hu2pc
      (by simp [Result.obligs, ll15MaskSym.res, Oblig.all])
    set u3 := ll15MaskSym.res.st.toState u2 _ with hu3
    have hregM : RegsPreserved loadLe15Clob u2 u3 := SymState.regsPreserved ll15PresMask u2 _
    have hmemM : ∀ addr, u3.getMem addr = s.getMem addr := fun addr => by
      rw [SymState.memEq_of_nil ll15MemMask, hmemU]
    have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 16) := by
      simp only [hu3, SymState.toState_pc, ll15MaskSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hret := Steps.of_ret hcode 16 rfl u3 hu3pc
    have hregAll := hregH.trans (hregU.trans hregM (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
    have hsh1 : ((BitVec.ofNat 64 r) <<< ((3#64 : Word).toNat % 64)).toNat % 64 = 8 * r := by
      rcases (show r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 by omega) with
        h | h | h | h | h | h | h <;> (rw [h]; rfl)
    have hsh2 : ((0#64 : Word) - ((BitVec.ofNat 64 r) <<< ((3#64 : Word).toNat % 64))).toNat % 64 = 64 - 8 * r := by
      rcases (show r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 by omega) with
        h | h | h | h | h | h | h <;> (rw [h]; rfl)
    refine ⟨_, 17, le_rfl, Steps.of_eq (hstH.trans (hstU.trans (hstM.trans hret)))
        (by simp [ll15HeadSym.res, ll15UnalSym.res, ll15MaskSym.res])
        (by simp [ll15HeadSym.res, ll15UnalSym.res, ll15MaskSym.res]),
      ?_, ?_, ?_, fun reg hr => by rw [MachineState.getReg_setPC]; exact hregAll reg hr,
      fun addr => by rw [MachineState.getMem_setPC, hmemM]⟩
    · change u3.getReg .x1 &&& ~~~1#64 = _; rw [hregAll .x1 (by decide)]
    · rw [MachineState.getReg_setPC]
      simp only [hu3, SymState.toState_getReg, ll15MaskSym.res, RegFile.get, E.eval,
        hu2, ll15UnalSym.res, BinOp.eval, hu1_6, hu1_10, hu1_11, hsh1, hsh2]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_extractLsb', Nat.zero_add, readBuffer15_bit_eq s ptr hmem i (by omega)]
      simp only [hi, decide_true, Bool.true_and, ← hr_def, ← ha_def]
      by_cases hlt : 8 * r + i < 64
      · have h1 : (8 * r + i) / 64 = 0 := by omega
        have h2 : (8 * r + i) % 64 = 8 * r + i := by omega
        have h3 : i < 64 - 8 * r := by omega
        simp [h1, h2, h3]
      · have h1 : (8 * r + i) / 64 = 1 := by omega
        have h2 : (8 * r + i) % 64 = i - (64 - 8 * r) := by omega
        have h3 : ¬(i < 64 - 8 * r) := by omega
        have hge : (s.getMem a).getLsbD (8 * r + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
        simp [h1, h2, h3, hge, show (8 : Nat) * 1 = 8 from rfl]
    · rw [MachineState.getReg_setPC]
      simp only [hu3, SymState.toState_getReg, ll15MaskSym.res, RegFile.get, E.eval, BinOp.eval,
        hu2, ll15UnalSym.res, Addr.eval, hu1_5, hu1_6, hu1_11, hmemH, hsh1, hsh2,
        show (8#64 : Word).toNat % 64 = 8 from rfl]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [shl_shr_mask56_getLsbD _ i hi, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
      by_cases h56 : i < 56
      · simp only [hi, h56, decide_true, Bool.true_and]
        rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
          readBuffer15_bit_eq s ptr hmem (64 + i) (by omega)]
        simp only [← hr_def, ← ha_def]
        by_cases hlt : 8 * r + i < 64
        · have h1 : (8 * r + (64 + i)) / 64 = 1 := by omega
          have h2 : (8 * r + (64 + i)) % 64 = 8 * r + i := by omega
          have h3 : i < 64 - 8 * r := by omega
          simp [h1, h2, h3, show (8 : Nat) * 1 = 8 from rfl]
        · have h1 : (8 * r + (64 + i)) / 64 = 2 := by omega
          have h2 : (8 * r + (64 + i)) % 64 = i - (64 - 8 * r) := by omega
          have h3 : ¬(i < 64 - 8 * r) := by omega
          have hge : (s.getMem (a + 8#64)).getLsbD (8 * r + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
          simp [hi, h1, h2, h3, hge, show (8 : Nat) * 2 = 16 from rfl]
      · simp [h56]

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
