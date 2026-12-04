import ShrincsGolf.Riscv

/-!
# Minimal RV64I Encoder and Exact Decode Round-Trip Lemmas

Encodes the 1-cycle RV64I subset used by our `keygen`, `sign`, and `verify` images
and proves that `ShrincsGolf.Riscv.decodeInstruction` recovers the exact `Instr`.
-/

namespace ShrincsGolfCandidate.RiscvAsm

open ShrincsGolf.Riscv RiscvZkvm.Rv64 RiscvZkvm.Interpreter

def regBits (r : Reg) : BitVec 5 := BitVec.ofNat 5 r.toNat

theorem regOfBits_regBits (r : Reg) : regOfBits (regBits r) = r := by
  cases r <;> rfl

def rType (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) : BitVec 32 :=
  f7 ++ regBits rs2 ++ regBits rs1 ++ f3 ++ regBits rd ++ op

def iType (imm : BitVec 12) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) : BitVec 32 :=
  imm ++ regBits rs1 ++ f3 ++ regBits rd ++ op

def shiftType (f6 : BitVec 6) (shamt : BitVec 6) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) : BitVec 32 :=
  f6 ++ shamt ++ regBits rs1 ++ f3 ++ regBits rd ++ 0x13#7

def sType (imm : BitVec 12) (rs2 rs1 : Reg) (f3 : BitVec 3) : BitVec 32 :=
  imm.extractLsb' 5 7 ++ regBits rs2 ++ regBits rs1 ++ f3 ++ imm.extractLsb' 0 5 ++ 0x23#7

def bType (imm : BitVec 13) (rs2 rs1 : Reg) (f3 : BitVec 3) : BitVec 32 :=
  imm.extractLsb' 12 1 ++ imm.extractLsb' 5 6 ++ regBits rs2 ++ regBits rs1 ++
  f3 ++ imm.extractLsb' 1 4 ++ imm.extractLsb' 11 1 ++ 0x63#7

def uType (imm : BitVec 20) (rd : Reg) (op : BitVec 7) : BitVec 32 :=
  imm ++ regBits rd ++ op

def jType (imm : BitVec 21) (rd : Reg) : BitVec 32 :=
  imm.extractLsb' 20 1 ++ imm.extractLsb' 1 10 ++ imm.extractLsb' 11 1 ++
  imm.extractLsb' 12 8 ++ regBits rd ++ 0x6f#7

/-- Encode the RV64I subset used by our programs. -/
def encode : Instr → BitVec 32
  | .ADD rd rs1 rs2  => rType 0x00#7 rs2 rs1 0#3 rd 0x33#7
  | .SUB rd rs1 rs2  => rType 0x20#7 rs2 rs1 0#3 rd 0x33#7
  | .SLL rd rs1 rs2  => rType 0x00#7 rs2 rs1 1#3 rd 0x33#7
  | .SLTU rd rs1 rs2 => rType 0x00#7 rs2 rs1 3#3 rd 0x33#7
  | .XOR rd rs1 rs2  => rType 0x00#7 rs2 rs1 4#3 rd 0x33#7
  | .SRL rd rs1 rs2  => rType 0x00#7 rs2 rs1 5#3 rd 0x33#7
  | .OR rd rs1 rs2   => rType 0x00#7 rs2 rs1 6#3 rd 0x33#7
  | .AND rd rs1 rs2  => rType 0x00#7 rs2 rs1 7#3 rd 0x33#7
  | .ADDI rd rs1 imm  => iType imm rs1 0#3 rd 0x13#7
  | .SLTIU rd rs1 imm => iType imm rs1 3#3 rd 0x13#7
  | .XORI rd rs1 imm  => iType imm rs1 4#3 rd 0x13#7
  | .ORI rd rs1 imm   => iType imm rs1 6#3 rd 0x13#7
  | .ANDI rd rs1 imm  => iType imm rs1 7#3 rd 0x13#7
  | .SLLI rd rs1 sh   => shiftType 0x00#6 sh rs1 1#3 rd
  | .SRLI rd rs1 sh   => shiftType 0x00#6 sh rs1 5#3 rd
  | .LUI rd imm       => uType imm rd 0x37#7
  | .LD rd rs1 imm    => iType imm rs1 3#3 rd 0x03#7
  | .LWU rd rs1 imm   => iType imm rs1 6#3 rd 0x03#7
  | .LHU rd rs1 imm   => iType imm rs1 5#3 rd 0x03#7
  | .LBU rd rs1 imm   => iType imm rs1 4#3 rd 0x03#7
  | .SD rs1 rs2 imm   => sType imm rs2 rs1 3#3
  | .SW rs1 rs2 imm   => sType imm rs2 rs1 2#3
  | .SH rs1 rs2 imm   => sType imm rs2 rs1 1#3
  | .SB rs1 rs2 imm   => sType imm rs2 rs1 0#3
  | .BEQ rs1 rs2 imm  => bType imm rs2 rs1 0#3
  | .BNE rs1 rs2 imm  => bType imm rs2 rs1 1#3
  | .BLTU rs1 rs2 imm => bType imm rs2 rs1 6#3
  | .BGEU rs1 rs2 imm => bType imm rs2 rs1 7#3
  | .JAL rd imm       => jType imm rd
  | .JALR rd rs1 imm  => iType imm rs1 0#3 rd 0x67#7
  | .ECALL            => 0x00000073#32
  | _                 => 0#32

/-- Convenience: assemble a list of `Instr` into a `ShrincsGolf.Riscv.Image` with empty data. -/
def assemble (prog : List Instr) : Image :=
  { code := prog.map encode, data := [] }

/-- Signed immediate helpers for cleaner assembly listings. -/
def imm12 (n : Int) : BitVec 12 := BitVec.ofInt 12 n
def imm13 (n : Int) : BitVec 13 := BitVec.ofInt 13 n
def imm20 (n : Nat) : BitVec 20 := BitVec.ofNat 20 n
def imm21 (n : Int) : BitVec 21 := BitVec.ofInt 21 n

/-- Helper predicate: instruction belongs to our 1-cycle RV64I subset with even branch/jump offsets. -/
def Supported : Instr → Prop
  | .ADD _ _ _ | .SUB _ _ _ | .SLL _ _ _ | .SLTU _ _ _ | .XOR _ _ _ | .SRL _ _ _
  | .OR _ _ _ | .AND _ _ _ | .ADDI _ _ _ | .SLTIU _ _ _ | .XORI _ _ _ | .ORI _ _ _
  | .ANDI _ _ _ | .SLLI _ _ _ | .SRLI _ _ _ | .LUI _ _ | .LD _ _ _ | .LWU _ _ _
  | .LHU _ _ _ | .LBU _ _ _ | .SD _ _ _ | .SW _ _ _ | .SH _ _ _ | .SB _ _ _
  | .JALR _ _ _ | .ECALL => True
  | .BEQ _ _ imm | .BNE _ _ imm | .BLTU _ _ imm | .BGEU _ _ imm => imm.toNat % 2 = 0
  | .JAL _ imm => imm.toNat % 2 = 0
  | _ => False

private theorem extract_rType (f7 : BitVec 7) (rs2 rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    let w := rType f7 rs2 rs1 f3 rd op
    w.extractLsb' 0 7 = op ∧
    w.extractLsb' 7 5 = regBits rd ∧
    w.extractLsb' 12 3 = f3 ∧
    w.extractLsb' 15 5 = regBits rs1 ∧
    w.extractLsb' 20 5 = regBits rs2 ∧
    w.extractLsb' 25 7 = f7 := by
  dsimp only [rType]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi
     simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
     split_ifs <;> first | omega | (congr 1; omega))

private theorem extract_iType (imm : BitVec 12) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) (op : BitVec 7) :
    let w := iType imm rs1 f3 rd op
    w.extractLsb' 0 7 = op ∧
    w.extractLsb' 7 5 = regBits rd ∧
    w.extractLsb' 12 3 = f3 ∧
    w.extractLsb' 15 5 = regBits rs1 ∧
    immI w = imm := by
  dsimp only [iType, immI]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi
     simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
     split_ifs <;> first | omega | (congr 1; omega))

private theorem extract_shiftType (f6 : BitVec 6) (sh : BitVec 6) (rs1 : Reg) (f3 : BitVec 3) (rd : Reg) :
    let w := shiftType f6 sh rs1 f3 rd
    w.extractLsb' 0 7 = 0x13#7 ∧
    w.extractLsb' 7 5 = regBits rd ∧
    w.extractLsb' 12 3 = f3 ∧
    w.extractLsb' 15 5 = regBits rs1 ∧
    w.extractLsb' 20 6 = sh ∧
    w.extractLsb' 26 6 = f6 := by
  dsimp only [shiftType]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi
     simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
     split_ifs <;> first | omega | (congr 1; omega))

private theorem extract_sType (imm : BitVec 12) (rs2 rs1 : Reg) (f3 : BitVec 3) :
    let w := sType imm rs2 rs1 f3
    w.extractLsb' 0 7 = 0x23#7 ∧
    w.extractLsb' 12 3 = f3 ∧
    w.extractLsb' 15 5 = regBits rs1 ∧
    w.extractLsb' 20 5 = regBits rs2 ∧
    immS w = imm := by
  dsimp only [sType, immS]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi
     simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
     split_ifs <;>
       (first | omega | (congr 1; omega) |
          (repeat (rw [decide_eq_true (by omega)]; simp only [Bool.true_and]); try (congr 1; omega))))

private theorem extract_bType (imm : BitVec 13) (rs2 rs1 : Reg) (f3 : BitVec 3)
    (heven : imm.toNat % 2 = 0) :
    let w := bType imm rs2 rs1 f3
    w.extractLsb' 0 7 = 0x63#7 ∧
    w.extractLsb' 12 3 = f3 ∧
    w.extractLsb' 15 5 = regBits rs1 ∧
    w.extractLsb' 20 5 = regBits rs2 ∧
    immB w = imm := by
  have hbit0 : imm[0] = false := by
    simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, heven]
  dsimp only [bType, immB]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    split_ifs <;> first | omega | (congr 1; omega)
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    split_ifs <;> first | omega | (congr 1; omega)
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    split_ifs <;> first | omega | (congr 1; omega)
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    split_ifs <;> first | omega | (congr 1; omega)
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]
    interval_cases i <;> simp [hbit0]

private theorem extract_uType (imm : BitVec 20) (rd : Reg) (op : BitVec 7) :
    let w := uType imm rd op
    w.extractLsb' 0 7 = op ∧
    w.extractLsb' 7 5 = regBits rd ∧
    immU w = imm := by
  dsimp only [uType, immU]
  refine ⟨?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi
     simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
     split_ifs <;> first | omega | (congr 1; omega))

private theorem extract_jType (imm : BitVec 21) (rd : Reg) (heven : imm.toNat % 2 = 0) :
    let w := jType imm rd
    w.extractLsb' 0 7 = 0x6f#7 ∧
    w.extractLsb' 7 5 = regBits rd ∧
    immJ w = imm := by
  have hbit0 : imm[0] = false := by
    simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, heven]
  dsimp only [jType, immJ]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    split_ifs <;> first | omega | (congr 1; omega)
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    split_ifs <;> first | omega | (congr 1; omega)
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]
    interval_cases i <;> simp [hbit0]

/-- Every supported instruction round-trips through `decodeInstruction`. -/
theorem decodeInstruction_encode {i : Instr} (hi : Supported i) :
    decodeInstruction (encode i) = some (.base i) := by
  cases i with
  | ADD rd rs1 rs2 =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := extract_rType 0x00#7 rs2 rs1 0#3 rd 0x33#7
    simp [encode, decodeInstruction, decode, h0, h1, h2, h3, h4, h5, regOfBits_regBits]
  | SUB rd rs1 rs2 =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := extract_rType 0x20#7 rs2 rs1 0#3 rd 0x33#7
    simp [encode, decodeInstruction, decode, h0, h1, h2, h3, h4, h5, regOfBits_regBits]
  | SLL rd rs1 rs2 =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := extract_rType 0x00#7 rs2 rs1 1#3 rd 0x33#7
    simp [encode, decodeInstruction, decode, h0, h1, h2, h3, h4, h5, regOfBits_regBits]
  | SLTU rd rs1 rs2 =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := extract_rType 0x00#7 rs2 rs1 3#3 rd 0x33#7
    simp [encode, decodeInstruction, decode, h0, h1, h2, h3, h4, h5, regOfBits_regBits]
  | XOR rd rs1 rs2 =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := extract_rType 0x00#7 rs2 rs1 4#3 rd 0x33#7
    simp [encode, decodeInstruction, decode, h0, h1, h2, h3, h4, h5, regOfBits_regBits]
  | SRL rd rs1 rs2 =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := extract_rType 0x00#7 rs2 rs1 5#3 rd 0x33#7
    simp [encode, decodeInstruction, decode, h0, h1, h2, h3, h4, h5, regOfBits_regBits]
  | OR rd rs1 rs2 =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := extract_rType 0x00#7 rs2 rs1 6#3 rd 0x33#7
    simp [encode, decodeInstruction, decode, h0, h1, h2, h3, h4, h5, regOfBits_regBits]
  | AND rd rs1 rs2 =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := extract_rType 0x00#7 rs2 rs1 7#3 rd 0x33#7
    simp [encode, decodeInstruction, decode, h0, h1, h2, h3, h4, h5, regOfBits_regBits]
  | ADDI rd rs1 imm =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := extract_iType imm rs1 0#3 rd 0x13#7
    simp [encode, decodeInstruction, decode, h0, h1, h2, h3, h4, regOfBits_regBits]
  | SLTIU rd rs1 imm =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := extract_iType imm rs1 3#3 rd 0x13#7
    simp [encode, decodeInstruction, decode, h0, h1, h2, h3, h4, regOfBits_regBits]
  | XORI rd rs1 imm =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := extract_iType imm rs1 4#3 rd 0x13#7
    simp [encode, decodeInstruction, decode, h0, h1, h2, h3, h4, regOfBits_regBits]
  | ORI rd rs1 imm =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := extract_iType imm rs1 6#3 rd 0x13#7
    simp [encode, decodeInstruction, decode, h0, h1, h2, h3, h4, regOfBits_regBits]
  | ANDI rd rs1 imm =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := extract_iType imm rs1 7#3 rd 0x13#7
    simp [encode, decodeInstruction, decode, h0, h1, h2, h3, h4, regOfBits_regBits]
  | SLLI rd rs1 sh =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := extract_shiftType 0x00#6 sh rs1 1#3 rd
    simp [encode, decodeInstruction, decode, h0, h1, h2, h3, h4, h5, regOfBits_regBits]
  | SRLI rd rs1 sh =>
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := extract_shiftType 0x00#6 sh rs1 5#3 rd
    simp [encode, decodeInstruction, decode, h0, h1, h2, h3, h4, h5, regOfBits_regBits]
  | LUI rd imm =>
    obtain ⟨h0, h1, h2⟩ := extract_uType imm rd 0x37#7
    simp [encode, decodeInstruction, decode, h0, h1, h2, regOfBits_regBits]
  | LD rd rs1 imm =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := extract_iType imm rs1 3#3 rd 0x03#7
    simp [encode, decodeInstruction, decode, h0, h1, h2, h3, h4, regOfBits_regBits]
  | LWU rd rs1 imm =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := extract_iType imm rs1 6#3 rd 0x03#7
    simp [encode, decodeInstruction, decode, h0, h1, h2, h3, h4, regOfBits_regBits]
  | LHU rd rs1 imm =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := extract_iType imm rs1 5#3 rd 0x03#7
    simp [encode, decodeInstruction, decode, h0, h1, h2, h3, h4, regOfBits_regBits]
  | LBU rd rs1 imm =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := extract_iType imm rs1 4#3 rd 0x03#7
    simp [encode, decodeInstruction, decode, h0, h1, h2, h3, h4, regOfBits_regBits]
  | SD rs1 rs2 imm =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := extract_sType imm rs2 rs1 3#3
    simp [encode, decodeInstruction, decode, h0, h1, h2, h3, h4, regOfBits_regBits]
  | SW rs1 rs2 imm =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := extract_sType imm rs2 rs1 2#3
    simp [encode, decodeInstruction, decode, h0, h1, h2, h3, h4, regOfBits_regBits]
  | SH rs1 rs2 imm =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := extract_sType imm rs2 rs1 1#3
    simp [encode, decodeInstruction, decode, h0, h1, h2, h3, h4, regOfBits_regBits]
  | SB rs1 rs2 imm =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := extract_sType imm rs2 rs1 0#3
    simp [encode, decodeInstruction, decode, h0, h1, h2, h3, h4, regOfBits_regBits]
  | BEQ rs1 rs2 imm =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := extract_bType imm rs2 rs1 0#3 hi
    simp [encode, decodeInstruction, decode, h0, h1, h2, h3, h4, regOfBits_regBits]
  | BNE rs1 rs2 imm =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := extract_bType imm rs2 rs1 1#3 hi
    simp [encode, decodeInstruction, decode, h0, h1, h2, h3, h4, regOfBits_regBits]
  | BLTU rs1 rs2 imm =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := extract_bType imm rs2 rs1 6#3 hi
    simp [encode, decodeInstruction, decode, h0, h1, h2, h3, h4, regOfBits_regBits]
  | BGEU rs1 rs2 imm =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := extract_bType imm rs2 rs1 7#3 hi
    simp [encode, decodeInstruction, decode, h0, h1, h2, h3, h4, regOfBits_regBits]
  | JAL rd imm =>
    obtain ⟨h0, h1, h2⟩ := extract_jType imm rd hi
    simp [encode, decodeInstruction, decode, h0, h1, h2, regOfBits_regBits]
  | JALR rd rs1 imm =>
    obtain ⟨h0, h1, h2, h3, h4⟩ := extract_iType imm rs1 0#3 rd 0x67#7
    simp [encode, decodeInstruction, decode, h0, h1, h2, h3, h4, regOfBits_regBits]
  | ECALL => rfl
  | _ => exact False.elim hi

/-- Every supported non-ECALL instruction costs 1 cycle. -/
theorem instructionCycles_supported {i : Instr} (hi : Supported i) :
    instructionCycles (.base i) = 1 := by
  cases i <;> first | rfl | exact False.elim hi

end ShrincsGolfCandidate.RiscvAsm
