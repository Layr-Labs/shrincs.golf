/-
M.Lib.Bytes (MLIB). Sub-doubleword memory: the symbolic executor (`pathRun`) cannot follow a byte or
halfword access whose base register is not 8-aligned (its `align8` obligation), as in DECODE
(`sb a3, XD(a1)`), UTUPLE (`lhu`, `sb`) and UNRANK (`lbu`, `sb`). Those instructions are stepped by hand:
`Steps.micro` (any instruction through `classify`), `Steps.sb`, `Steps.lbu`, `Steps.lhu`; and the byte
algebra of `setByte` / `getByte` (`getByte_setByte`, `getMem_setByte`).
-/
import ShrincsGolfCandidate.BigRung.M.Lib.Block

namespace ShrincsGolfCandidate.BigRung.M.Lib

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv

theorem byteOffset_eq (a : Word) : byteOffset a = a.toNat % 8 := by
  unfold byteOffset
  rw [BitVec.toNat_and, show (7#64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem align_eq (a : Word) : alignToDword a = BitVec.ofNat 64 (a.toNat / 8 * 8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold alignToDword
  rw [show a.toNat / 8 * 8 = a.toNat / 2 ^ 3 * 2 ^ 3 from rfl]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow, BitVec.testBit_toNat]
  by_cases h3 : i < 3
  · interval_cases i <;> simp [show Nat.testBit 7 1 = true from by decide,
      show Nat.testBit 7 2 = true from by decide, show Nat.testBit 7 0 = true from by decide]
  · have : Nat.testBit 7 i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 7 < 2 ^ 3)
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [this, show i - 3 + 3 = i by omega]
    simp [show 3 ≤ i by omega]

theorem ff_bit (k : ℕ) : (0xFF#64).getLsbD k = decide (k < 8 ∧ k < 64) := by
  rw [BitVec.getLsbD_ofNat, show (0xFF : ℕ) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  by_cases h : k < 8 <;> simp [h]
theorem extract_replace (w : Word) (p q : ℕ) (b : BitVec 8) (hp : p < 8) (hq : q < 8) :
    extractByte (replaceByte w p b) q = if p = q then b else extractByte w q := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  split
  · subst p
    simp only [extractByte, replaceByte, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, ff_bit, hi, decide_true, Bool.true_and]
    have h1 : q * 8 + i < 64 := by omega
    simp [h1, show ¬ q * 8 + i < q * 8 by omega, show q * 8 + i - q * 8 = i by omega, hi, show i < 64 by omega]
  · simp only [extractByte, replaceByte, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, ff_bit, hi, decide_true, Bool.true_and]
    have h1 : q * 8 + i < 64 := by omega
    by_cases h2 : q * 8 + i < p * 8
    · simp [h1, h2]
    · have h3 : ¬ (q * 8 + i - p * 8 < 8) := by omega
      have h4 : b.getLsbD (q * 8 + i - p * 8) = false := BitVec.getLsbD_of_ge b _ (by omega)
      simp [h1, h2, h3, h4]


/-- Byte algebra: reading a byte after writing one. -/
theorem getByte_setByte (s : MachineState) (a a' : Word) (b : BitVec 8) :
    (s.setByte a b).getByte a' = if a.toNat = a'.toNat then b else s.getByte a' := by
  simp only [MachineState.getByte, MachineState.setByte, MachineState.getMem, MachineState.setMem]
  have ho : ∀ x : Word, byteOffset x < 8 := fun x => by rw [byteOffset_eq]; omega
  by_cases hal : alignToDword a' = alignToDword a
  · simp only [hal, beq_self_eq_true, if_true]
    rw [extract_replace _ _ _ _ (ho a) (ho a')]
    have e : (byteOffset a = byteOffset a') ↔ a.toNat = a'.toNat := by
      rw [byteOffset_eq, byteOffset_eq]
      have := congrArg BitVec.toNat hal
      rw [align_eq, align_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      have h1 := a.isLt; have h2 := a'.isLt
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    by_cases h : a.toNat = a'.toNat
    · rw [if_pos (e.2 h), if_pos h]
    · rw [if_neg (fun h' => h (e.1 h')), if_neg h]
  · have hne : a.toNat ≠ a'.toNat := fun h => hal (by rw [BitVec.eq_of_toNat_eq h])
    simp only [show (alignToDword a' == alignToDword a) = false from by simpa using hal, if_false, if_neg hne]
    rfl

/-- Writing a byte changes only its doubleword. -/
theorem getMem_setByte (s : MachineState) (a x : Word) (b : BitVec 8) (h : x ≠ alignToDword a) :
    (s.setByte a b).getMem x = s.getMem x := by
  simp [MachineState.setByte, MachineState.getMem, MachineState.setMem, h]

@[simp] theorem getReg_setByte (s : MachineState) (a : Word) (b : BitVec 8) (r : Reg) :
    (s.setByte a b).getReg r = s.getReg r := by
  cases r <;> rfl

/-- One instruction through the executor's classification. -/
theorem Steps.micro {image : Image} {s t : MachineState} {i : Instr} {m : Micro}
    (hf : fetch image s = some (.base i)) (hc : classify (.base i) = some m) (hx : m.exec s = some t) :
    Steps image s 1 (instructionCycles (.base i)) t := by
  have := Steps.step hf (by rw [classify_sound hc]; exact hx) (Steps.refl _)
  simpa using this

/-- `sb rs2, off(rs1)`. -/
theorem Steps.sb {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.SB rs1 rs2 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps image s 1 1
      ((s.setByte (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 8)).setPC (s.pc + 4)) :=
  Steps.micro hf rfl (by simp [Micro.exec, hv, StoreKind.write, StoreKind.width])

/-- `lbu rd, off(rs1)`. -/
theorem Steps.lbu {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LBU rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4)) :=
  Steps.micro hf rfl (by simp [Micro.exec, hv, LoadKind.read, LoadKind.width])

/-- `lhu rd, off(rs1)`. -/
theorem Steps.lhu {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LHU rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 2 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getHalfword (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4)) :=
  Steps.micro hf rfl (by simp [Micro.exec, hv, LoadKind.read, LoadKind.width])

end ShrincsGolfCandidate.BigRung.M.Lib

#print axioms ShrincsGolfCandidate.BigRung.M.Lib.getByte_setByte
