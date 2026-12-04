import ShrincsGolf.Riscv

/-!
# RV64IM Instruction Encoders and Exact Decode Round-Trip Theorems

Clean-room Wave 3 encoder layer. Encodes RV64IM instructions by bitfield
concatenation and proves exact `decodeInstruction (enc ...) = some ...`
round-trips using only standard kernel axioms (`propext`, `Quot.sound`).
-/

namespace ShrincsGolfCandidate.W3.Asm
open ShrincsGolf.Riscv RiscvZkvm.Rv64 RiscvZkvm.Interpreter

/-! ### Register ABI aliases -/

abbrev zero : Reg := .x0
abbrev ra   : Reg := .x1
abbrev sp   : Reg := .x2
abbrev gp   : Reg := .x3
abbrev tp   : Reg := .x4
abbrev t0   : Reg := .x5
abbrev t1   : Reg := .x6
abbrev t2   : Reg := .x7
abbrev s0   : Reg := .x8
abbrev s1   : Reg := .x9
abbrev a0   : Reg := .x10
abbrev a1   : Reg := .x11
abbrev a2   : Reg := .x12
abbrev a3   : Reg := .x13
abbrev a4   : Reg := .x14
abbrev a5   : Reg := .x15
abbrev a6   : Reg := .x16
abbrev a7   : Reg := .x17
abbrev s2   : Reg := .x18
abbrev s3   : Reg := .x19
abbrev s4   : Reg := .x20
abbrev s5   : Reg := .x21
abbrev s6   : Reg := .x22
abbrev s7   : Reg := .x23
abbrev s8   : Reg := .x24
abbrev s9   : Reg := .x25
abbrev s10  : Reg := .x26
abbrev s11  : Reg := .x27
abbrev t3   : Reg := .x28
abbrev t4   : Reg := .x29
abbrev t5   : Reg := .x30
abbrev t6   : Reg := .x31

/-! ### Register bitfield round-trip -/

def regBits (r : Reg) : BitVec 5 := BitVec.ofNat 5 r.toNat

@[simp] theorem regOfBits_regBits (r : Reg) : regOfBits (regBits r) = r := by
  cases r <;> rfl

/-! ### Bit-extraction helpers for concatenated fields -/

private theorem bit_eq_getLsbD {w : Nat} (x : BitVec w) {i : Nat} (hi : i < w) : x[i] = x.getLsbD i := by rw [BitVec.getElem_eq_testBit_toNat, BitVec.getLsbD]

private theorem extractLsb'_append_low {m n : Nat} (a : BitVec m) (b : BitVec n)
    {start len : Nat} (h : start + len ≤ n) :
    (a ++ b).extractLsb' start len = b.extractLsb' start len := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [bit_eq_getLsbD, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have hlt : start + i < n := by omega
  simp [hi, hlt]

private theorem extractLsb'_append_high {m n : Nat} (a : BitVec m) (b : BitVec n)
    {start len : Nat} (h : n ≤ start) :
    (a ++ b).extractLsb' start len = a.extractLsb' (start - n) len := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [bit_eq_getLsbD, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  have hge : ¬ (start + i < n) := by omega
  simp only [hi, decide_true, Bool.true_and, hge, ↓reduceIte]
  exact congrArg a.getLsbD (by omega)

private theorem extractLsb'_self {n : Nat} (a : BitVec n) : a.extractLsb' 0 n = a := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [bit_eq_getLsbD, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]

/-! ### Format encoders -/

/-- R-type: `funct7[31:25] | rs2[24:20] | rs1[19:15] | funct3[14:12] | rd[11:7] | opcode[6:0]`. -/
def encR (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) : BitVec 32 :=
  f7 ++ regBits rs2 ++ regBits rs1 ++ f3 ++ regBits rd ++ op

/-- I-type: `imm[31:20] | rs1[19:15] | funct3[14:12] | rd[11:7] | opcode[6:0]`. -/
def encI (imm : BitVec 12) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) : BitVec 32 :=
  imm ++ regBits rs1 ++ f3 ++ regBits rd ++ op

/-- RV64 shift-immediate: `funct6[31:26] | shamt[25:20] | rs1[19:15] | funct3[14:12] | rd[11:7] | opcode[6:0]`. -/
def encShI (f6 : BitVec 6) (sh : BitVec 6) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    BitVec 32 :=
  f6 ++ sh ++ regBits rs1 ++ f3 ++ regBits rd ++ op

/-- S-type: `imm[11:5] | rs2 | rs1 | funct3 | imm[4:0] | opcode`. -/
def encS (imm : BitVec 12) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) : BitVec 32 :=
  imm.extractLsb' 5 7 ++ regBits rs2 ++ regBits rs1 ++ f3 ++ imm.extractLsb' 0 5 ++ op

/-- B-type: `imm[12] | imm[10:5] | rs2 | rs1 | funct3 | imm[4:1] | imm[11] | opcode`. -/
def encB (imm : BitVec 13) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) : BitVec 32 :=
  imm.extractLsb' 12 1 ++ imm.extractLsb' 5 6 ++ regBits rs2 ++ regBits rs1 ++ f3 ++
  imm.extractLsb' 1 4 ++ imm.extractLsb' 11 1 ++ op

/-- U-type: `imm[31:12] | rd[11:7] | opcode[6:0]`. -/
def encU (imm : BitVec 20) (rd : Reg) (op : BitVec 7) : BitVec 32 :=
  imm ++ regBits rd ++ op

/-- J-type: `imm[20] | imm[10:1] | imm[11] | imm[19:12] | rd[11:7] | opcode[6:0]`. -/
def encJ (imm : BitVec 21) (rd : Reg) (op : BitVec 7) : BitVec 32 :=
  imm.extractLsb' 20 1 ++ imm.extractLsb' 1 10 ++ imm.extractLsb' 11 1 ++
  imm.extractLsb' 12 8 ++ regBits rd ++ op

/-! ### Field extraction theorems for each format -/

section FieldLemmas

private theorem encR_opcode (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encR f7 rs2 rs1 f3 rd op).extractLsb' 0 7 = op := by
  unfold encR; rw [extractLsb'_append_low _ _ (by omega), extractLsb'_self]

private theorem encR_rd (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encR f7 rs2 rs1 f3 rd op).extractLsb' 7 5 = regBits rd := by
  unfold encR
  rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_low _ _ (by omega), extractLsb'_self]

private theorem encR_f3 (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encR f7 rs2 rs1 f3 rd op).extractLsb' 12 3 = f3 := by
  unfold encR
  rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
    extractLsb'_append_low _ _ (by omega), extractLsb'_self]

private theorem encR_rs1 (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encR f7 rs2 rs1 f3 rd op).extractLsb' 15 5 = regBits rs1 := by
  unfold encR
  rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
    extractLsb'_append_high _ _ (by omega), extractLsb'_append_low _ _ (by omega), extractLsb'_self]

private theorem encR_rs2 (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encR f7 rs2 rs1 f3 rd op).extractLsb' 20 5 = regBits rs2 := by
  unfold encR
  rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
    extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
    extractLsb'_append_low _ _ (by omega), extractLsb'_self]

private theorem encR_f7 (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encR f7 rs2 rs1 f3 rd op).extractLsb' 25 7 = f7 := by
  unfold encR
  rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
    extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
    extractLsb'_append_high _ _ (by omega), extractLsb'_self]

private theorem encI_opcode (imm : BitVec 12) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encI imm rs1 f3 rd op).extractLsb' 0 7 = op := by
  unfold encI; rw [extractLsb'_append_low _ _ (by omega), extractLsb'_self]

private theorem encI_rd (imm : BitVec 12) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encI imm rs1 f3 rd op).extractLsb' 7 5 = regBits rd := by
  unfold encI
  rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_low _ _ (by omega), extractLsb'_self]

private theorem encI_f3 (imm : BitVec 12) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encI imm rs1 f3 rd op).extractLsb' 12 3 = f3 := by
  unfold encI
  rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
    extractLsb'_append_low _ _ (by omega), extractLsb'_self]

private theorem encI_rs1 (imm : BitVec 12) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encI imm rs1 f3 rd op).extractLsb' 15 5 = regBits rs1 := by
  unfold encI
  rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
    extractLsb'_append_high _ _ (by omega), extractLsb'_append_low _ _ (by omega), extractLsb'_self]

private theorem encI_imm (imm : BitVec 12) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    immI (encI imm rs1 f3 rd op) = imm := by
  unfold immI encI
  rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
    extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
    extractLsb'_self]

private theorem encShI_opcode (f6 sh : BitVec 6) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encShI f6 sh rs1 f3 rd op).extractLsb' 0 7 = op := by
  unfold encShI; rw [extractLsb'_append_low _ _ (by omega), extractLsb'_self]

private theorem encShI_rd (f6 sh : BitVec 6) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encShI f6 sh rs1 f3 rd op).extractLsb' 7 5 = regBits rd := by
  unfold encShI
  rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_low _ _ (by omega), extractLsb'_self]

private theorem encShI_f3 (f6 sh : BitVec 6) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encShI f6 sh rs1 f3 rd op).extractLsb' 12 3 = f3 := by
  unfold encShI
  rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
    extractLsb'_append_low _ _ (by omega), extractLsb'_self]

private theorem encShI_rs1 (f6 sh : BitVec 6) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encShI f6 sh rs1 f3 rd op).extractLsb' 15 5 = regBits rs1 := by
  unfold encShI
  rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
    extractLsb'_append_high _ _ (by omega), extractLsb'_append_low _ _ (by omega), extractLsb'_self]

private theorem encShI_sh (f6 sh : BitVec 6) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encShI f6 sh rs1 f3 rd op).extractLsb' 20 6 = sh := by
  unfold encShI
  rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
    extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
    extractLsb'_append_low _ _ (by omega), extractLsb'_self]

private theorem encShI_f6 (f6 sh : BitVec 6) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    (encShI f6 sh rs1 f3 rd op).extractLsb' 26 6 = f6 := by
  unfold encShI
  rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
    extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
    extractLsb'_append_high _ _ (by omega), extractLsb'_self]

private theorem encS_opcode (imm : BitVec 12) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) :
    (encS imm rs2 rs1 f3 op).extractLsb' 0 7 = op := by
  unfold encS; rw [extractLsb'_append_low _ _ (by omega), extractLsb'_self]

private theorem encS_f3 (imm : BitVec 12) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) :
    (encS imm rs2 rs1 f3 op).extractLsb' 12 3 = f3 := by
  unfold encS
  rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
    extractLsb'_append_low _ _ (by omega), extractLsb'_self]

private theorem encS_rs1 (imm : BitVec 12) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) :
    (encS imm rs2 rs1 f3 op).extractLsb' 15 5 = regBits rs1 := by
  unfold encS
  rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
    extractLsb'_append_high _ _ (by omega), extractLsb'_append_low _ _ (by omega), extractLsb'_self]

private theorem encS_rs2 (imm : BitVec 12) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) :
    (encS imm rs2 rs1 f3 op).extractLsb' 20 5 = regBits rs2 := by
  unfold encS
  rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
    extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
    extractLsb'_append_low _ _ (by omega), extractLsb'_self]

private theorem encS_imm (imm : BitVec 12) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) :
    immS (encS imm rs2 rs1 f3 op) = imm := by
  have hlo : (encS imm rs2 rs1 f3 op).extractLsb' 7 5 = imm.extractLsb' 0 5 := by
    unfold encS
    rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_low _ _ (by omega),
      extractLsb'_self]
  have hhi : (encS imm rs2 rs1 f3 op).extractLsb' 25 7 = imm.extractLsb' 5 7 := by
    unfold encS
    rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
      extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
      extractLsb'_append_high _ _ (by omega), extractLsb'_self]
  unfold immS
  rw [hhi, hlo]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [bit_eq_getLsbD, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h5 : i < 5
  · simp [h5]
  · simp only [h5, ↓reduceIte, show i - 5 < 7 by omega, decide_true, Bool.true_and]
    exact congrArg imm.getLsbD (by omega)

private theorem encB_opcode (imm : BitVec 13) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) :
    (encB imm rs2 rs1 f3 op).extractLsb' 0 7 = op := by
  unfold encB; rw [extractLsb'_append_low _ _ (by omega), extractLsb'_self]

private theorem encB_f3 (imm : BitVec 13) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) :
    (encB imm rs2 rs1 f3 op).extractLsb' 12 3 = f3 := by
  unfold encB
  rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
    extractLsb'_append_high _ _ (by omega), extractLsb'_append_low _ _ (by omega), extractLsb'_self]

private theorem encB_rs1 (imm : BitVec 13) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) :
    (encB imm rs2 rs1 f3 op).extractLsb' 15 5 = regBits rs1 := by
  unfold encB
  rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
    extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
    extractLsb'_append_low _ _ (by omega), extractLsb'_self]

private theorem encB_rs2 (imm : BitVec 13) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7) :
    (encB imm rs2 rs1 f3 op).extractLsb' 20 5 = regBits rs2 := by
  unfold encB
  rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
    extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
    extractLsb'_append_high _ _ (by omega), extractLsb'_append_low _ _ (by omega), extractLsb'_self]

private theorem encB_imm (imm : BitVec 13) (rs2 rs1 : Reg) (f3 : BitVec 3) (op : BitVec 7)
    (heven : imm.getLsbD 0 = false) :
    immB (encB imm rs2 rs1 f3 op) = imm := by
  have hb11 : (encB imm rs2 rs1 f3 op).extractLsb' 7 1 = imm.extractLsb' 11 1 := by
    unfold encB
    rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_low _ _ (by omega),
      extractLsb'_self]
  have hb1 : (encB imm rs2 rs1 f3 op).extractLsb' 8 4 = imm.extractLsb' 1 4 := by
    unfold encB
    rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
      extractLsb'_append_low _ _ (by omega), extractLsb'_self]
  have hb5 : (encB imm rs2 rs1 f3 op).extractLsb' 25 6 = imm.extractLsb' 5 6 := by
    unfold encB
    rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
      extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
      extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
      extractLsb'_append_low _ _ (by omega), extractLsb'_self]
  have hb12 : (encB imm rs2 rs1 f3 op).extractLsb' 31 1 = imm.extractLsb' 12 1 := by
    unfold encB
    rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
      extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
      extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
      extractLsb'_append_high _ _ (by omega), extractLsb'_self]
  unfold immB
  rw [hb12, hb11, hb5, hb1]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [bit_eq_getLsbD, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h0 : i = 0
  · subst h0; simp only [show (0 : Nat) < 1 by omega, ↓reduceIte, BitVec.getLsbD_zero, heven]
  · by_cases h1 : i < 5
    · simp only [show ¬ (i < 1) by omega, show i - 1 < 4 by omega, ↓reduceIte, decide_true, Bool.true_and]
      exact congrArg imm.getLsbD (by omega)
    · by_cases h2 : i < 11
      · simp only [show ¬ (i < 1) by omega, show ¬ (i - 1 < 4) by omega,
          show i - 1 - 4 < 6 by omega, ↓reduceIte, decide_true, Bool.true_and]
        exact congrArg imm.getLsbD (by omega)
      · by_cases h3 : i < 12
        · simp only [show ¬ (i < 1) by omega, show ¬ (i - 1 < 4) by omega,
            show ¬ (i - 1 - 4 < 6) by omega, show i - 1 - 4 - 6 < 1 by omega, ↓reduceIte,
            decide_true, Bool.true_and]
          exact congrArg imm.getLsbD (by omega)
        · simp only [show ¬ (i < 1) by omega, show ¬ (i - 1 < 4) by omega,
            show ¬ (i - 1 - 4 < 6) by omega, show ¬ (i - 1 - 4 - 6 < 1) by omega,
            show i - 1 - 4 - 6 - 1 < 1 by omega, ↓reduceIte, decide_true, Bool.true_and]
          exact congrArg imm.getLsbD (by omega)

private theorem encU_opcode (imm : BitVec 20) (rd : Reg) (op : BitVec 7) :
    (encU imm rd op).extractLsb' 0 7 = op := by
  unfold encU; rw [extractLsb'_append_low _ _ (by omega), extractLsb'_self]

private theorem encU_rd (imm : BitVec 20) (rd : Reg) (op : BitVec 7) :
    (encU imm rd op).extractLsb' 7 5 = regBits rd := by
  unfold encU
  rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_low _ _ (by omega), extractLsb'_self]

private theorem encU_imm (imm : BitVec 20) (rd : Reg) (op : BitVec 7) :
    immU (encU imm rd op) = imm := by
  unfold immU encU
  rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
    extractLsb'_self]

private theorem encJ_opcode (imm : BitVec 21) (rd : Reg) (op : BitVec 7) :
    (encJ imm rd op).extractLsb' 0 7 = op := by
  unfold encJ; rw [extractLsb'_append_low _ _ (by omega), extractLsb'_self]

private theorem encJ_rd (imm : BitVec 21) (rd : Reg) (op : BitVec 7) :
    (encJ imm rd op).extractLsb' 7 5 = regBits rd := by
  unfold encJ
  rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_low _ _ (by omega), extractLsb'_self]

private theorem encJ_imm (imm : BitVec 21) (rd : Reg) (op : BitVec 7)
    (heven : imm.getLsbD 0 = false) :
    immJ (encJ imm rd op) = imm := by
  have hb12 : (encJ imm rd op).extractLsb' 12 8 = imm.extractLsb' 12 8 := by
    unfold encJ
    rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
      extractLsb'_append_low _ _ (by omega), extractLsb'_self]
  have hb11 : (encJ imm rd op).extractLsb' 20 1 = imm.extractLsb' 11 1 := by
    unfold encJ
    rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
      extractLsb'_append_high _ _ (by omega), extractLsb'_append_low _ _ (by omega),
      extractLsb'_self]
  have hb1 : (encJ imm rd op).extractLsb' 21 10 = imm.extractLsb' 1 10 := by
    unfold encJ
    rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
      extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
      extractLsb'_append_low _ _ (by omega), extractLsb'_self]
  have hb20 : (encJ imm rd op).extractLsb' 31 1 = imm.extractLsb' 20 1 := by
    unfold encJ
    rw [extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
      extractLsb'_append_high _ _ (by omega), extractLsb'_append_high _ _ (by omega),
      extractLsb'_append_high _ _ (by omega), extractLsb'_self]
  unfold immJ
  rw [hb20, hb12, hb11, hb1]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [bit_eq_getLsbD, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h0 : i = 0
  · subst h0; simp only [show (0 : Nat) < 1 by omega, ↓reduceIte, BitVec.getLsbD_zero, heven]
  · by_cases h1 : i < 11
    · simp only [show ¬ (i < 1) by omega, show i - 1 < 10 by omega, ↓reduceIte, decide_true, Bool.true_and]
      exact congrArg imm.getLsbD (by omega)
    · by_cases h2 : i < 12
      · simp only [show ¬ (i < 1) by omega, show ¬ (i - 1 < 10) by omega,
          show i - 1 - 10 < 1 by omega, ↓reduceIte, decide_true, Bool.true_and]
        exact congrArg imm.getLsbD (by omega)
      · by_cases h3 : i < 20
        · simp only [show ¬ (i < 1) by omega, show ¬ (i - 1 < 10) by omega,
            show ¬ (i - 1 - 10 < 1) by omega, show i - 1 - 10 - 1 < 8 by omega, ↓reduceIte,
            decide_true, Bool.true_and]
          exact congrArg imm.getLsbD (by omega)
        · simp only [show ¬ (i < 1) by omega, show ¬ (i - 1 < 10) by omega,
            show ¬ (i - 1 - 10 < 1) by omega, show ¬ (i - 1 - 10 - 1 < 8) by omega,
            show i - 1 - 10 - 1 - 8 < 1 by omega, ↓reduceIte, decide_true, Bool.true_and]
          exact congrArg imm.getLsbD (by omega)

end FieldLemmas

/-! ### Concrete RV64IM instruction constructors -/

-- R-type ALU (opcode 0x33)
def add  (rd rs1 rs2 : Reg) : BitVec 32 := encR 0x00#7 rs2 rs1 0#3 rd 0x33#7
def sub  (rd rs1 rs2 : Reg) : BitVec 32 := encR 0x20#7 rs2 rs1 0#3 rd 0x33#7
def sll  (rd rs1 rs2 : Reg) : BitVec 32 := encR 0x00#7 rs2 rs1 1#3 rd 0x33#7
def slt  (rd rs1 rs2 : Reg) : BitVec 32 := encR 0x00#7 rs2 rs1 2#3 rd 0x33#7
def sltu (rd rs1 rs2 : Reg) : BitVec 32 := encR 0x00#7 rs2 rs1 3#3 rd 0x33#7
def xor  (rd rs1 rs2 : Reg) : BitVec 32 := encR 0x00#7 rs2 rs1 4#3 rd 0x33#7
def srl  (rd rs1 rs2 : Reg) : BitVec 32 := encR 0x00#7 rs2 rs1 5#3 rd 0x33#7
def sra  (rd rs1 rs2 : Reg) : BitVec 32 := encR 0x20#7 rs2 rs1 5#3 rd 0x33#7
def or   (rd rs1 rs2 : Reg) : BitVec 32 := encR 0x00#7 rs2 rs1 6#3 rd 0x33#7
def and  (rd rs1 rs2 : Reg) : BitVec 32 := encR 0x00#7 rs2 rs1 7#3 rd 0x33#7
def mul  (rd rs1 rs2 : Reg) : BitVec 32 := encR 0x01#7 rs2 rs1 0#3 rd 0x33#7
def divu (rd rs1 rs2 : Reg) : BitVec 32 := encR 0x01#7 rs2 rs1 5#3 rd 0x33#7
def remu (rd rs1 rs2 : Reg) : BitVec 32 := encR 0x01#7 rs2 rs1 7#3 rd 0x33#7

-- I-type ALU (opcode 0x13)
def addi  (rd rs1 : Reg) (imm : BitVec 12) : BitVec 32 := encI imm rs1 0#3 rd 0x13#7
def slti  (rd rs1 : Reg) (imm : BitVec 12) : BitVec 32 := encI imm rs1 2#3 rd 0x13#7
def sltiu (rd rs1 : Reg) (imm : BitVec 12) : BitVec 32 := encI imm rs1 3#3 rd 0x13#7
def xori  (rd rs1 : Reg) (imm : BitVec 12) : BitVec 32 := encI imm rs1 4#3 rd 0x13#7
def ori   (rd rs1 : Reg) (imm : BitVec 12) : BitVec 32 := encI imm rs1 6#3 rd 0x13#7
def andi  (rd rs1 : Reg) (imm : BitVec 12) : BitVec 32 := encI imm rs1 7#3 rd 0x13#7

-- Shift-I (opcode 0x13)
def slli (rd rs1 : Reg) (sh : BitVec 6) : BitVec 32 := encShI 0x00#6 sh rs1 1#3 rd 0x13#7
def srli (rd rs1 : Reg) (sh : BitVec 6) : BitVec 32 := encShI 0x00#6 sh rs1 5#3 rd 0x13#7
def srai (rd rs1 : Reg) (sh : BitVec 6) : BitVec 32 := encShI 0x10#6 sh rs1 5#3 rd 0x13#7

-- Upper immediate
def lui   (rd : Reg) (imm : BitVec 20) : BitVec 32 := encU imm rd 0x37#7
def auipc (rd : Reg) (imm : BitVec 20) : BitVec 32 := encU imm rd 0x17#7

-- Loads (opcode 0x03)
def lb  (rd rs1 : Reg) (off : BitVec 12) : BitVec 32 := encI off rs1 0#3 rd 0x03#7
def lh  (rd rs1 : Reg) (off : BitVec 12) : BitVec 32 := encI off rs1 1#3 rd 0x03#7
def lw  (rd rs1 : Reg) (off : BitVec 12) : BitVec 32 := encI off rs1 2#3 rd 0x03#7
def ld  (rd rs1 : Reg) (off : BitVec 12) : BitVec 32 := encI off rs1 3#3 rd 0x03#7
def lbu (rd rs1 : Reg) (off : BitVec 12) : BitVec 32 := encI off rs1 4#3 rd 0x03#7
def lhu (rd rs1 : Reg) (off : BitVec 12) : BitVec 32 := encI off rs1 5#3 rd 0x03#7
def lwu (rd rs1 : Reg) (off : BitVec 12) : BitVec 32 := encI off rs1 6#3 rd 0x03#7

-- Stores (opcode 0x23): `sb base val off` matches `Instr.SB base val off`
def sb (rs1 rs2 : Reg) (off : BitVec 12) : BitVec 32 := encS off rs2 rs1 0#3 0x23#7
def sh (rs1 rs2 : Reg) (off : BitVec 12) : BitVec 32 := encS off rs2 rs1 1#3 0x23#7
def sw (rs1 rs2 : Reg) (off : BitVec 12) : BitVec 32 := encS off rs2 rs1 2#3 0x23#7
def sd (rs1 rs2 : Reg) (off : BitVec 12) : BitVec 32 := encS off rs2 rs1 3#3 0x23#7

-- Branches (opcode 0x63)
def beq  (rs1 rs2 : Reg) (off : BitVec 13) : BitVec 32 := encB off rs2 rs1 0#3 0x63#7
def bne  (rs1 rs2 : Reg) (off : BitVec 13) : BitVec 32 := encB off rs2 rs1 1#3 0x63#7
def blt  (rs1 rs2 : Reg) (off : BitVec 13) : BitVec 32 := encB off rs2 rs1 4#3 0x63#7
def bge  (rs1 rs2 : Reg) (off : BitVec 13) : BitVec 32 := encB off rs2 rs1 5#3 0x63#7
def bltu (rs1 rs2 : Reg) (off : BitVec 13) : BitVec 32 := encB off rs2 rs1 6#3 0x63#7
def bgeu (rs1 rs2 : Reg) (off : BitVec 13) : BitVec 32 := encB off rs2 rs1 7#3 0x63#7

-- Jumps
def jal  (rd : Reg) (off : BitVec 21) : BitVec 32 := encJ off rd 0x6f#7
def jalr (rd rs1 : Reg) (off : BitVec 12) : BitVec 32 := encI off rs1 0#3 rd 0x67#7

-- System
def ecall : BitVec 32 := 0x00000073#32

-- Common single-word pseudo-instructions
def mv   (rd rs : Reg) : BitVec 32 := addi rd rs 0#12
def nop  : BitVec 32 := addi zero zero 0#12
def ret  : BitVec 32 := jalr zero ra 0#12
def j    (off : BitVec 21) : BitVec 32 := jal zero off
def call (off : BitVec 21) : BitVec 32 := jal ra off

/-! ### Exact `decodeInstruction` round-trip theorems -/

section DecodeTheorems

@[simp] theorem decode_add (rd rs1 rs2 : Reg) :
    decodeInstruction (add rd rs1 rs2) = some (.base (.ADD rd rs1 rs2)) := by
  simp [decodeInstruction, decode, add, encR_opcode, encR_rd, encR_f3, encR_rs1, encR_rs2, encR_f7]

@[simp] theorem decode_sub (rd rs1 rs2 : Reg) :
    decodeInstruction (sub rd rs1 rs2) = some (.base (.SUB rd rs1 rs2)) := by
  simp [decodeInstruction, decode, sub, encR_opcode, encR_rd, encR_f3, encR_rs1, encR_rs2, encR_f7]

@[simp] theorem decode_sll (rd rs1 rs2 : Reg) :
    decodeInstruction (sll rd rs1 rs2) = some (.base (.SLL rd rs1 rs2)) := by
  simp [decodeInstruction, decode, sll, encR_opcode, encR_rd, encR_f3, encR_rs1, encR_rs2, encR_f7]

@[simp] theorem decode_slt (rd rs1 rs2 : Reg) :
    decodeInstruction (slt rd rs1 rs2) = some (.base (.SLT rd rs1 rs2)) := by
  simp [decodeInstruction, decode, slt, encR_opcode, encR_rd, encR_f3, encR_rs1, encR_rs2, encR_f7]

@[simp] theorem decode_sltu (rd rs1 rs2 : Reg) :
    decodeInstruction (sltu rd rs1 rs2) = some (.base (.SLTU rd rs1 rs2)) := by
  simp [decodeInstruction, decode, sltu, encR_opcode, encR_rd, encR_f3, encR_rs1, encR_rs2, encR_f7]

@[simp] theorem decode_xor (rd rs1 rs2 : Reg) :
    decodeInstruction (xor rd rs1 rs2) = some (.base (.XOR rd rs1 rs2)) := by
  simp [decodeInstruction, decode, xor, encR_opcode, encR_rd, encR_f3, encR_rs1, encR_rs2, encR_f7]

@[simp] theorem decode_srl (rd rs1 rs2 : Reg) :
    decodeInstruction (srl rd rs1 rs2) = some (.base (.SRL rd rs1 rs2)) := by
  simp [decodeInstruction, decode, srl, encR_opcode, encR_rd, encR_f3, encR_rs1, encR_rs2, encR_f7]

@[simp] theorem decode_sra (rd rs1 rs2 : Reg) :
    decodeInstruction (sra rd rs1 rs2) = some (.base (.SRA rd rs1 rs2)) := by
  simp [decodeInstruction, decode, sra, encR_opcode, encR_rd, encR_f3, encR_rs1, encR_rs2, encR_f7]

@[simp] theorem decode_or (rd rs1 rs2 : Reg) :
    decodeInstruction (or rd rs1 rs2) = some (.base (.OR rd rs1 rs2)) := by
  simp [decodeInstruction, decode, or, encR_opcode, encR_rd, encR_f3, encR_rs1, encR_rs2, encR_f7]

@[simp] theorem decode_and (rd rs1 rs2 : Reg) :
    decodeInstruction (and rd rs1 rs2) = some (.base (.AND rd rs1 rs2)) := by
  simp [decodeInstruction, decode, and, encR_opcode, encR_rd, encR_f3, encR_rs1, encR_rs2, encR_f7]

@[simp] theorem decode_mul (rd rs1 rs2 : Reg) :
    decodeInstruction (mul rd rs1 rs2) = some (.base (.MUL rd rs1 rs2)) := by
  simp [decodeInstruction, decode, mul, encR_opcode, encR_rd, encR_f3, encR_rs1, encR_rs2, encR_f7]

@[simp] theorem decode_divu (rd rs1 rs2 : Reg) :
    decodeInstruction (divu rd rs1 rs2) = some (.base (.DIVU rd rs1 rs2)) := by
  simp [decodeInstruction, decode, divu, encR_opcode, encR_rd, encR_f3, encR_rs1, encR_rs2, encR_f7]

@[simp] theorem decode_remu (rd rs1 rs2 : Reg) :
    decodeInstruction (remu rd rs1 rs2) = some (.base (.REMU rd rs1 rs2)) := by
  simp [decodeInstruction, decode, remu, encR_opcode, encR_rd, encR_f3, encR_rs1, encR_rs2, encR_f7]

@[simp] theorem decode_addi (rd rs1 : Reg) (imm : BitVec 12) :
    decodeInstruction (addi rd rs1 imm) = some (.base (.ADDI rd rs1 imm)) := by
  simp [decodeInstruction, decode, addi, encI_opcode, encI_rd, encI_f3, encI_rs1, encI_imm]

@[simp] theorem decode_slti (rd rs1 : Reg) (imm : BitVec 12) :
    decodeInstruction (slti rd rs1 imm) = some (.base (.SLTI rd rs1 imm)) := by
  simp [decodeInstruction, decode, slti, encI_opcode, encI_rd, encI_f3, encI_rs1, encI_imm]

@[simp] theorem decode_sltiu (rd rs1 : Reg) (imm : BitVec 12) :
    decodeInstruction (sltiu rd rs1 imm) = some (.base (.SLTIU rd rs1 imm)) := by
  simp [decodeInstruction, decode, sltiu, encI_opcode, encI_rd, encI_f3, encI_rs1, encI_imm]

@[simp] theorem decode_xori (rd rs1 : Reg) (imm : BitVec 12) :
    decodeInstruction (xori rd rs1 imm) = some (.base (.XORI rd rs1 imm)) := by
  simp [decodeInstruction, decode, xori, encI_opcode, encI_rd, encI_f3, encI_rs1, encI_imm]

@[simp] theorem decode_ori (rd rs1 : Reg) (imm : BitVec 12) :
    decodeInstruction (ori rd rs1 imm) = some (.base (.ORI rd rs1 imm)) := by
  simp [decodeInstruction, decode, ori, encI_opcode, encI_rd, encI_f3, encI_rs1, encI_imm]

@[simp] theorem decode_andi (rd rs1 : Reg) (imm : BitVec 12) :
    decodeInstruction (andi rd rs1 imm) = some (.base (.ANDI rd rs1 imm)) := by
  simp [decodeInstruction, decode, andi, encI_opcode, encI_rd, encI_f3, encI_rs1, encI_imm]

@[simp] theorem decode_slli (rd rs1 : Reg) (sh : BitVec 6) :
    decodeInstruction (slli rd rs1 sh) = some (.base (.SLLI rd rs1 sh)) := by
  simp [decodeInstruction, decode, slli, encShI_opcode, encShI_rd, encShI_f3, encShI_rs1,
    encShI_sh, encShI_f6]

@[simp] theorem decode_srli (rd rs1 : Reg) (sh : BitVec 6) :
    decodeInstruction (srli rd rs1 sh) = some (.base (.SRLI rd rs1 sh)) := by
  simp [decodeInstruction, decode, srli, encShI_opcode, encShI_rd, encShI_f3, encShI_rs1,
    encShI_sh, encShI_f6]

@[simp] theorem decode_srai (rd rs1 : Reg) (sh : BitVec 6) :
    decodeInstruction (srai rd rs1 sh) = some (.base (.SRAI rd rs1 sh)) := by
  simp [decodeInstruction, decode, srai, encShI_opcode, encShI_rd, encShI_f3, encShI_rs1,
    encShI_sh, encShI_f6]

@[simp] theorem decode_lui (rd : Reg) (imm : BitVec 20) :
    decodeInstruction (lui rd imm) = some (.base (.LUI rd imm)) := by
  simp [decodeInstruction, decode, lui, encU_opcode, encU_rd, encU_imm]

@[simp] theorem decode_auipc (rd : Reg) (imm : BitVec 20) :
    decodeInstruction (auipc rd imm) = some (.base (.AUIPC rd imm)) := by
  simp [decodeInstruction, decode, auipc, encU_opcode, encU_rd, encU_imm]

@[simp] theorem decode_lb (rd rs1 : Reg) (off : BitVec 12) :
    decodeInstruction (lb rd rs1 off) = some (.base (.LB rd rs1 off)) := by
  simp [decodeInstruction, decode, lb, encI_opcode, encI_rd, encI_f3, encI_rs1, encI_imm]

@[simp] theorem decode_lh (rd rs1 : Reg) (off : BitVec 12) :
    decodeInstruction (lh rd rs1 off) = some (.base (.LH rd rs1 off)) := by
  simp [decodeInstruction, decode, lh, encI_opcode, encI_rd, encI_f3, encI_rs1, encI_imm]

@[simp] theorem decode_lw (rd rs1 : Reg) (off : BitVec 12) :
    decodeInstruction (lw rd rs1 off) = some (.base (.LW rd rs1 off)) := by
  simp [decodeInstruction, decode, lw, encI_opcode, encI_rd, encI_f3, encI_rs1, encI_imm]

@[simp] theorem decode_ld (rd rs1 : Reg) (off : BitVec 12) :
    decodeInstruction (ld rd rs1 off) = some (.base (.LD rd rs1 off)) := by
  simp [decodeInstruction, decode, ld, encI_opcode, encI_rd, encI_f3, encI_rs1, encI_imm]

@[simp] theorem decode_lbu (rd rs1 : Reg) (off : BitVec 12) :
    decodeInstruction (lbu rd rs1 off) = some (.base (.LBU rd rs1 off)) := by
  simp [decodeInstruction, decode, lbu, encI_opcode, encI_rd, encI_f3, encI_rs1, encI_imm]

@[simp] theorem decode_lhu (rd rs1 : Reg) (off : BitVec 12) :
    decodeInstruction (lhu rd rs1 off) = some (.base (.LHU rd rs1 off)) := by
  simp [decodeInstruction, decode, lhu, encI_opcode, encI_rd, encI_f3, encI_rs1, encI_imm]

@[simp] theorem decode_lwu (rd rs1 : Reg) (off : BitVec 12) :
    decodeInstruction (lwu rd rs1 off) = some (.base (.LWU rd rs1 off)) := by
  simp [decodeInstruction, decode, lwu, encI_opcode, encI_rd, encI_f3, encI_rs1, encI_imm]

@[simp] theorem decode_sb (rs1 rs2 : Reg) (off : BitVec 12) :
    decodeInstruction (sb rs1 rs2 off) = some (.base (.SB rs1 rs2 off)) := by
  simp [decodeInstruction, decode, sb, encS_opcode, encS_f3, encS_rs1, encS_rs2, encS_imm]

@[simp] theorem decode_sh (rs1 rs2 : Reg) (off : BitVec 12) :
    decodeInstruction (sh rs1 rs2 off) = some (.base (.SH rs1 rs2 off)) := by
  simp [decodeInstruction, decode, sh, encS_opcode, encS_f3, encS_rs1, encS_rs2, encS_imm]

@[simp] theorem decode_sw (rs1 rs2 : Reg) (off : BitVec 12) :
    decodeInstruction (sw rs1 rs2 off) = some (.base (.SW rs1 rs2 off)) := by
  simp [decodeInstruction, decode, sw, encS_opcode, encS_f3, encS_rs1, encS_rs2, encS_imm]

@[simp] theorem decode_sd (rs1 rs2 : Reg) (off : BitVec 12) :
    decodeInstruction (sd rs1 rs2 off) = some (.base (.SD rs1 rs2 off)) := by
  simp [decodeInstruction, decode, sd, encS_opcode, encS_f3, encS_rs1, encS_rs2, encS_imm]

theorem decode_beq (rs1 rs2 : Reg) (off : BitVec 13) (h : off.getLsbD 0 = false) :
    decodeInstruction (beq rs1 rs2 off) = some (.base (.BEQ rs1 rs2 off)) := by
  simp [decodeInstruction, decode, beq, encB_opcode, encB_f3, encB_rs1, encB_rs2, encB_imm _ _ _ _ _ h]

theorem decode_bne (rs1 rs2 : Reg) (off : BitVec 13) (h : off.getLsbD 0 = false) :
    decodeInstruction (bne rs1 rs2 off) = some (.base (.BNE rs1 rs2 off)) := by
  simp [decodeInstruction, decode, bne, encB_opcode, encB_f3, encB_rs1, encB_rs2, encB_imm _ _ _ _ _ h]

theorem decode_blt (rs1 rs2 : Reg) (off : BitVec 13) (h : off.getLsbD 0 = false) :
    decodeInstruction (blt rs1 rs2 off) = some (.base (.BLT rs1 rs2 off)) := by
  simp [decodeInstruction, decode, blt, encB_opcode, encB_f3, encB_rs1, encB_rs2, encB_imm _ _ _ _ _ h]

theorem decode_bge (rs1 rs2 : Reg) (off : BitVec 13) (h : off.getLsbD 0 = false) :
    decodeInstruction (bge rs1 rs2 off) = some (.base (.BGE rs1 rs2 off)) := by
  simp [decodeInstruction, decode, bge, encB_opcode, encB_f3, encB_rs1, encB_rs2, encB_imm _ _ _ _ _ h]

theorem decode_bltu (rs1 rs2 : Reg) (off : BitVec 13) (h : off.getLsbD 0 = false) :
    decodeInstruction (bltu rs1 rs2 off) = some (.base (.BLTU rs1 rs2 off)) := by
  simp [decodeInstruction, decode, bltu, encB_opcode, encB_f3, encB_rs1, encB_rs2, encB_imm _ _ _ _ _ h]

theorem decode_bgeu (rs1 rs2 : Reg) (off : BitVec 13) (h : off.getLsbD 0 = false) :
    decodeInstruction (bgeu rs1 rs2 off) = some (.base (.BGEU rs1 rs2 off)) := by
  simp [decodeInstruction, decode, bgeu, encB_opcode, encB_f3, encB_rs1, encB_rs2, encB_imm _ _ _ _ _ h]

theorem decode_jal (rd : Reg) (off : BitVec 21) (h : off.getLsbD 0 = false) :
    decodeInstruction (jal rd off) = some (.base (.JAL rd off)) := by
  simp [decodeInstruction, decode, jal, encJ_opcode, encJ_rd, encJ_imm _ _ _ h]

@[simp] theorem decode_jalr (rd rs1 : Reg) (off : BitVec 12) :
    decodeInstruction (jalr rd rs1 off) = some (.base (.JALR rd rs1 off)) := by
  simp [decodeInstruction, decode, jalr, encI_opcode, encI_rd, encI_f3, encI_rs1, encI_imm]

@[simp] theorem decode_ecall : decodeInstruction ecall = some (.base .ECALL) := rfl

end DecodeTheorems

end ShrincsGolfCandidate.W3.Asm

#print axioms ShrincsGolfCandidate.W3.Asm.decode_beq
#print axioms ShrincsGolfCandidate.W3.Asm.decode_jal
#print axioms ShrincsGolfCandidate.W3.Asm.decode_sb
#print axioms ShrincsGolfCandidate.W3.Asm.decode_lbu
