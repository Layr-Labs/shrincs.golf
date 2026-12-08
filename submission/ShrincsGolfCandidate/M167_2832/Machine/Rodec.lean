import ShrincsGolfCandidate.M167_2832.Machine.Rodata
import ShrincsGolfCandidate.M167_2832.Machine.MemPreds

/-!
# `M167_2832` Start-Up RODATA Decoder (`Rodec.lean`, `S = 2812 B`)

`signImage` and `verifyImage` embed `lebBytes` (712 bytes at `dataBase = 0xfffd30`) instead of the
2,296-byte table `rodataBytes`:

* a 400-byte stream for the first 1,048 table bytes (131 dwords + 1 trailing zero dword `0x00`
  leaving `a2 = a5 = 0`): big-endian 7-bit varints with `0x80` copying `-128(a1)` (`HT_META[1]`
  shared fields);
* a 312-byte combined cumulative delta stream for `T0` (312 `u16` at `+0x418`, 3-bit deltas in
  bits `0..2`), `TM` (168 `u16` at `+0x688`, 5-bit deltas in bits `3..7`), and `TL` (144 `u16` at
  `+0x7d8`, 5-bit deltas in bits `3..7`, resetting `a5 = 0` at `a1 = 0xfffed8`).

Appended after the last instruction of each image (31 body instructions + 1 tail `j callee` =
32 instructions, 128 B). Rebuilds all 2,296 bytes of `rodataBytes` at `DATA_BASE = 0xfff700`,
sets `sp = DATA_BASE`, preserves `ra`, `a0`, and memory below `0xfff700`, and tail-jumps to the
original entry callee in exactly `6786` steps and cycles.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.Rodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds

set_option maxRecDepth 8000

/-! ### Stream data facts -/

/-- Stream offset of dword `d` (`lebOff 132 = 400`). -/
def lebOffs : List Nat := [
  0, 1, 3, 4, 5, 6, 8, 11, 14, 19, 28, 35, 45, 48, 49, 50, 52, 53, 54, 55,
  56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 72, 73, 74, 75, 77, 80,
  83, 88, 98, 105, 115, 118, 119, 120, 122, 123, 125, 126, 127, 128, 130, 133, 137, 142, 151, 158,
  168, 171, 172, 173, 175, 184, 185, 191, 199, 201, 206, 209, 212, 219, 227, 235, 236, 245, 250, 251,
  252, 261, 265, 266, 267, 276, 278, 279, 280, 281, 282, 283, 284, 293, 295, 296, 297, 306, 308, 309,
  310, 315, 316, 317, 318, 319, 320, 321, 322, 331, 340, 346, 347, 356, 365, 369, 370, 371, 372, 373,
  374, 377, 380, 383, 387, 388, 390, 392, 394, 396, 397, 399, 400
]

def lebOff (d : Nat) : Nat := lebOffs.getD d 0

theorem lebBytes_length : lebBytes.length = 712 := by decide +kernel

/-- The 712 bytes of packed image data loaded at `0xfffd30`. -/
def LebAt (s : MachineState) : Prop :=
  ∀ i < 712, s.getByte (0xfffd30#64 + BitVec.ofNat 64 i) = lebBytes.getD i 0#8

/-- Sign-extended byte `j` of `lebBytes`, as `lb` reads it. -/
def sbyte (j : Nat) : Word := (lebBytes.getD j 0#8).signExtend 64

/-- One byte of the big-endian 7-bit accumulator. -/
def accStep (acc : Word) (j : Nat) : Word := (acc <<< 7) ||| (sbyte j &&& 127#64)

/-- Accumulator after `n` stream bytes starting at `j`. -/
def accFrom (acc : Word) (j : Nat) : Nat → Word
  | 0 => acc
  | n + 1 => accFrom (accStep acc j) (j + 1) n

/-- Value written for dword `d < 132`: `rodataWord d` for `d < 131`, `0` for `d = 131`. -/
def dwVal (d : Nat) : Word := if d < 131 then rodataWord d else 0#64

theorem dwVal_lt {d : Nat} (h : d < 131) : dwVal d = rodataWord d := if_pos h

def isCopy (d : Nat) : Bool := decide (lebBytes.getD (lebOff d) 0#8 = 0x80#8)
def isZero (d : Nat) : Bool := decide (lebBytes.getD (lebOff d) 0#8 = 0x00#8)

def dwSteps (d : Nat) : Nat :=
  if isCopy d then 13
  else if isZero d then 11
  else 4 + 7 * (lebOff (d + 1) - lebOff d)

def dwStepsFrom (d : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => dwSteps d + dwStepsFrom (d + 1) n

/-- Per-dword encoding invariant verified by `decide +kernel`. -/
private abbrev DwOk (d : Nat) : Prop :=
  lebOff d < lebOff (d + 1) ∧ lebOff (d + 1) ≤ 400 ∧
  if isCopy d then
    16 ≤ d ∧ lebOff (d + 1) = lebOff d + 1 ∧ dwVal d = rodataWord (d - 16)
  else if isZero d then
    lebOff (d + 1) = lebOff d + 1 ∧ dwVal d = 0#64
  else
    (∀ k ∈ List.range (lebOff (d + 1) - lebOff d), accFrom 0#64 (lebOff d) (k + 1) ≠ 0#64) ∧
    (∀ j ∈ List.range' (lebOff d) (lebOff (d + 1) - lebOff d - 1), BitVec.slt (sbyte j) 0#64 = true) ∧
    BitVec.slt (sbyte (lebOff (d + 1) - 1)) 0#64 = false ∧
    accFrom 0#64 (lebOff d) (lebOff (d + 1) - lebOff d) = dwVal d

private theorem dwOk_all : ∀ d < 132, DwOk d := by decide +kernel

theorem lebOff_131 : lebOff 131 = 399 := by decide
theorem lebOff_132 : lebOff 132 = 400 := by decide
theorem isZero_131 : isZero 131 = true := by decide +kernel
theorem isCopy_131 : isCopy 131 = false := by decide +kernel
theorem sbyte_399 : sbyte 399 &&& 127#64 = 0#64 := by decide +kernel
theorem dwSteps_total : dwStepsFrom 0 132 = 3346 := by decide +kernel

/-! ### Cumulative table data facts -/

def lo3 (b : Byte) : Word := b.zeroExtend 64 &&& 7#64
def hi5 (b : Byte) : Word := b.zeroExtend 64 >>> 3

/-- Bytes written to `T0` (`0xfffb18..0xfffd87`) by the `cum` loop. -/
def cumOutA (acc : Word) : List Byte → List Byte
  | [] => []
  | b :: bs =>
    let a := acc + lo3 b
    a.extractLsb' 0 8 :: a.extractLsb' 8 8 :: cumOutA a bs

/-- Bytes written to `TM ++ TL` (`0xfffd88..0xfffff7`) by the `cum` loop (resetting `acc = 0` at `k = 168`). -/
def cumOutB (k : Nat) (acc : Word) : List Byte → List Byte
  | [] => []
  | b :: bs =>
    let a0 := if k = 168 then 0#64 else acc
    let a1 := a0 + hi5 b
    a1.extractLsb' 0 8 :: a1.extractLsb' 8 8 :: cumOutB (k + 1) a1 bs

def cumBytes : List Byte := lebBytes.drop 400

theorem cumBytes_length : cumBytes.length = 312 := by decide +kernel

private theorem getD_drop (l : List Byte) (n i : Nat) : (l.drop n).getD i 0#8 = l.getD (n + i) 0#8 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem getD_drop_take (l : List Byte) (n m i : Nat) (hi : i < m) :
    ((l.drop n).take m).getD i 0#8 = l.getD (n + i) 0#8 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, List.getElem?_drop]

theorem cumA_ok : cumOutA 0#64 cumBytes = (rodataBytes.drop 1048).take 624 := by decide +kernel
theorem cumB_ok : cumOutB 0 0#64 cumBytes = rodataBytes.drop 1672 := by decide +kernel

/-! ### Memory helpers -/

theorem getByte_of_memEq {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (a : Word) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

theorem LebAt.of_getMem_eq {s t : MachineState} (h : LebAt s)
    (heq : ∀ a : Word, 0xfffd30 ≤ a.toNat → t.getMem a = s.getMem a) : LebAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
  change 0xfffd30 ≤ (0xfffd30 + i % 2 ^ 64) % 2 ^ 64 - (0xfffd30 + i % 2 ^ 64) % 2 ^ 64 % 8
  omega

theorem LebAt.of_writeBytesAsWords (s : MachineState) :
    LebAt (s.writeBytesAsWords 0xfffd30#64 lebBytes) := by
  intro i hi
  have hlen := lebBytes_length
  rw [getByte_writeBytesAsWords_eq s 0xfffd30#64 lebBytes (by decide)
    (by rw [hlen]; decide) i (by omega)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem LebAt.writeBytesAsWords_below {s : MachineState} (h : LebAt s)
    (base : Word) (bs : List (BitVec 8)) (hb : base.toNat + bs.length ≤ 0xfffd30) :
    LebAt (s.writeBytesAsWords base bs) := by
  refine h.of_getMem_eq fun a ha => getMem_writeBytesAsWords_ne s base bs a fun k hk heq => ?_
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)] at h1; omega

theorem LebAt.setReg {s : MachineState} (h : LebAt s) (r : Reg) (v : Word) : LebAt (s.setReg r v) :=
  h.of_getMem_eq fun _ _ => MachineState.getMem_setReg

private theorem ofNat_ne {a b : Nat} (h : a ≠ b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro heq
  have h' := congrArg BitVec.toNat heq
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at h'
  exact h h'

private theorem ofNat_add_neg (a c : Nat) (m : Word) (hm : BitVec.ofNat 64 c + m = 0#64) :
    BitVec.ofNat 64 (a + c) + m = BitVec.ofNat 64 a := by
  rw [← bv_ofNat_add, BitVec.add_assoc, hm, BitVec.add_zero]

theorem rodataAt_of_words {t : MachineState}
    (hw : ∀ k < 131, t.getMem (BitVec.ofNat 64 (0xfff700 + 8 * k)) = rodataWord k)
    (ht : ∀ j < 1248, t.getByte (BitVec.ofNat 64 (0xfffb18 + j)) = rodataBytes.getD (1048 + j) 0#8) :
    RodataAt t := by
  intro i hi
  by_cases h1 : i < 1048
  · have haddr : DATA_BASE + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfff700 + 8 * (i / 8) + i % 8) := by
      apply BitVec.eq_of_toNat_eq; simp [DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [haddr, show 0xfff700 + 8 * (i / 8) + i % 8 = (0xfff700 + 8 * (i / 8)) + i % 8 from rfl]
    have hbyte := getByte_aligned_eq t (BitVec.ofNat 64 (0xfff700 + 8 * (i / 8)))
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) 0 (i % 8) (Nat.mod_lt _ (by decide))
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    simp only [Nat.mul_zero, Nat.zero_add, bv_ofNat_toNat_of_lt (by omega : 0xfff700 + 8 * (i / 8) < 2 ^ 64),
      BitVec.add_zero] at hbyte
    rw [hbyte, hw (i / 8) (by omega)]
    unfold rodataWord
    rw [extractByte_bytesToWordLE _ (i % 8) (Nat.mod_lt _ (by decide)),
      List.getElem?_take_of_lt (Nat.mod_lt _ (by decide)), List.getElem?_drop, List.getD_eq_getElem?_getD,
      show 8 * (i / 8) + i % 8 = i by omega]
    rfl
  · have haddr : DATA_BASE + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfffb18 + (i - 1048)) := by
      apply BitVec.eq_of_toNat_eq; simp [DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [haddr, ht (i - 1048) (by omega), show 1048 + (i - 1048) = i by omega]

/-! ### `lb` and `sh` from a register base -/

theorem Steps.of_lb {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LB rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
  have hv' : accessValid (s.getReg rs1 + BitVec.signExtend 64 off) 1 = true := hv
  have hstep : ordinaryStep s (.base (.LB rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
    unfold ordinaryStep memoryArgumentsValid memAccess
    simp only [hv', ↓reduceIte, execInstrBr, RiscvZkvm.Rv64.signExtend12]
    rfl
  exact Steps.step hf hstep (Steps.refl _)

private theorem getLsbD_replaceByte (w : Word) (pos : Nat) (b : BitVec 8)
    (i : Nat) (hi : i < 64) :
    (replaceByte w pos b).getLsbD i =
      if pos * 8 ≤ i ∧ i < pos * 8 + 8 then b.getLsbD (i - pos * 8) else w.getLsbD i := by
  unfold replaceByte
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have hff : ∀ k, (0xFF#64).getLsbD k = decide (k < 8) := fun k => by
    rw [← BitVec.testBit_toNat]; change Nat.testBit 255 k = decide (k < 8)
    by_cases hk : k < 8
    · interval_cases k <;> decide
    · rw [decide_eq_false hk]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 255 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega)))
  by_cases h1 : pos * 8 ≤ i
  · by_cases h2 : i < pos * 8 + 8
    · simp [h1, h2, hff, show ¬(i < pos * 8) by omega, show i - pos * 8 < 8 by omega, show i - pos * 8 < 64 by omega]
    · have hb : b.getLsbD (i - pos * 8) = false := by
        rw [← BitVec.testBit_toNat]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h1, h2, hff, show ¬(i < pos * 8) by omega, show ¬(i - pos * 8 < 8) by omega, hb]
  · simp [h1, show i < pos * 8 by omega]

private theorem getLsbD_replaceHalfword (w : Word) (pos : Nat) (h : BitVec 16)
    (i : Nat) (hi : i < 64) :
    (replaceHalfword w pos h).getLsbD i =
      if pos * 16 ≤ i ∧ i < pos * 16 + 16 then h.getLsbD (i - pos * 16) else w.getLsbD i := by
  unfold replaceHalfword
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have hff : ∀ k, (0xFFFF#64).getLsbD k = decide (k < 16) := fun k => by
    rw [← BitVec.testBit_toNat]; change Nat.testBit 65535 k = decide (k < 16)
    by_cases hk : k < 16
    · interval_cases k <;> decide
    · rw [decide_eq_false hk]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 65535 < 2 ^ 16) (Nat.pow_le_pow_right (by decide) (by omega)))
  by_cases h1 : pos * 16 ≤ i
  · by_cases h2 : i < pos * 16 + 16
    · simp [h1, h2, hff, show ¬(i < pos * 16) by omega, show i - pos * 16 < 16 by omega, show i - pos * 16 < 64 by omega]
    · have hh : h.getLsbD (i - pos * 16) = false := by
        rw [← BitVec.testBit_toNat]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le h.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h1, h2, hff, show ¬(i < pos * 16) by omega, show ¬(i - pos * 16 < 16) by omega, hh]
  · simp [h1, show i < pos * 16 by omega]

private theorem replaceHalfword_eq_bytes (w v : Word) (p : Nat) (hp : p % 2 = 0) :
    replaceHalfword w (p / 2) (v.truncate 16) =
      replaceByte (replaceByte w p (v.extractLsb' 0 8)) (p + 1) (v.extractLsb' 8 8) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_replaceHalfword w (p / 2) (v.truncate 16) i hi,
    getLsbD_replaceByte _ (p + 1) (v.extractLsb' 8 8) i hi,
    getLsbD_replaceByte w p (v.extractLsb' 0 8) i hi]
  have hp2 : p / 2 * 16 = p * 8 := by omega
  rw [hp2]
  by_cases hhi : (p + 1) * 8 ≤ i ∧ i < (p + 1) * 8 + 8
  · rw [if_pos (by omega), if_pos hhi]
    simp [BitVec.truncate, show i - p * 8 < 16 by omega, show i - (p + 1) * 8 < 8 by omega,
      show 8 + (i - (p + 1) * 8) = i - p * 8 by omega]
  · rw [if_neg hhi]
    by_cases hlo : p * 8 ≤ i ∧ i < p * 8 + 8
    · rw [if_pos (by omega), if_pos hlo]
      simp [BitVec.truncate, show i - p * 8 < 16 by omega, show i - p * 8 < 8 by omega]
    · rw [if_neg (by omega), if_neg hlo]

private theorem halfword_eq_bytes (s : MachineState) (v : Word) (A : Nat)
    (heven : A % 2 = 0) (hbound : A + 2 ≤ MEMORY_BYTES) :
    s.setHalfword (BitVec.ofNat 64 A) (v.truncate 16) =
      (s.setByte (BitVec.ofNat 64 A) (v.extractLsb' 0 8)).setByte
        (BitVec.ofNat 64 (A + 1)) (v.extractLsb' 8 8) := by
  have hlt : A + 2 < 2 ^ 64 := by unfold MEMORY_BYTES at hbound; omega
  have hal0 : alignToDword (BitVec.ofNat 64 A) = BitVec.ofNat 64 (A - A % 8) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega)]
  have hal1 : alignToDword (BitVec.ofNat 64 (A + 1)) = BitVec.ofNat 64 (A - A % 8) := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega)]; omega
  have hb0 : byteOffset (BitVec.ofNat 64 A) = A % 8 := by
    rw [byteOffset_eq, bv_ofNat_toNat_of_lt (by omega)]
  have hb1 : byteOffset (BitVec.ofNat 64 (A + 1)) = A % 8 + 1 := by
    rw [byteOffset_eq, bv_ofNat_toNat_of_lt (by omega)]; omega
  unfold MachineState.setHalfword MachineState.setByte
  rw [hal0, hal1, hb0, hb1]
  dsimp only
  rw [MachineState.getMem_setMem_eq]
  apply MachineState.ext' <;> try rfl
  funext a
  simp only [MachineState.setMem]
  by_cases ha : a = BitVec.ofNat 64 (A - A % 8)
  · subst ha; simp only [beq_self_eq_true, ↓reduceIte]
    exact replaceHalfword_eq_bytes _ v (A % 8) (by omega)
  · simp [beq_false_of_ne ha]

private theorem sh_step {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    {A : Nat} {v : Word}
    (hf : fetch image s = some (.base (.SH rs1 rs2 off)))
    (haddr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 A)
    (heven : A % 2 = 0) (hbound : A + 2 ≤ MEMORY_BYTES) (hv : s.getReg rs2 = v) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = s.pc + 4#64 ∧ (∀ r, t.getReg r = s.getReg r) ∧
      t.getByte (BitVec.ofNat 64 A) = v.extractLsb' 0 8 ∧
      t.getByte (BitVec.ofNat 64 (A + 1)) = v.extractLsb' 8 8 ∧
      (∀ a : Word, a.toNat ≠ A → a.toNat ≠ A + 1 → t.getByte a = s.getByte a) ∧
      (∀ wa : Word, wa.toNat < A - A % 8 → t.getMem wa = s.getMem wa) := by
  have hlt : A + 2 < 2 ^ 64 := by unfold MEMORY_BYTES at hbound; omega
  have hacc : accessValid (s.getReg rs1 + BitVec.signExtend 64 off) 2 = true := by
    change accessValid (s.getReg rs1 + signExtend12 off) 2 = true
    rw [haddr]
    exact accessValid_of_nat _ 2 (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hbound)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact heven)
  have hstep : ordinaryStep s (.base (.SH rs1 rs2 off)) =
      some ((s.setHalfword (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 16)).setPC (s.pc + 4#64)) := by
    unfold ordinaryStep memoryArgumentsValid memAccess
    simp only [hacc, ↓reduceIte, execInstrBr, RiscvZkvm.Rv64.signExtend12]
    rfl
  set t := (s.setHalfword (s.getReg rs1 + signExtend12 off) ((s.getReg rs2).truncate 16)).setPC (s.pc + 4#64) with ht
  have hteq : t = ((s.setByte (BitVec.ofNat 64 A) (v.extractLsb' 0 8)).setByte
      (BitVec.ofNat 64 (A + 1)) (v.extractLsb' 8 8)).setPC (s.pc + 4#64) := by
    rw [ht, haddr, hv, halfword_eq_bytes s v A heven hbound]
  refine ⟨t, Steps.step hf hstep (Steps.refl _), rfl, fun r => by rw [hteq]; rfl, ?_, ?_, ?_, ?_⟩
  · rw [hteq, getByte_of_memEq (fun _ => MachineState.getMem_setPC),
      getByte_setByte_ne _ _ _ _ (ofNat_ne (by omega) (by omega) (by omega)), getByte_setByte_eq]
  · rw [hteq, getByte_of_memEq (fun _ => MachineState.getMem_setPC), getByte_setByte_eq]
  · intro a h0 h1
    rw [hteq, getByte_of_memEq (fun _ => MachineState.getMem_setPC),
      getByte_setByte_ne _ _ _ _ (fun e => h1 (by rw [e]; exact bv_ofNat_toNat_of_lt (by omega))),
      getByte_setByte_ne _ _ _ _ (fun e => h0 (by rw [e]; exact bv_ofNat_toNat_of_lt (by omega)))]
  · intro wa hwa
    rw [hteq, MachineState.getMem_setPC, getMem_setByte_ne, getMem_setByte_ne] <;>
      intro eq <;> rw [eq, alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at hwa <;> omega

/-! ### The `31` decoder body words and their symbolic blocks -/

def rodecCode : List (BitVec 32) := [
  0x9d010593#32, 0x42058693#32, 0x00000613#32, 0x00010703#32, 0x00110113#32, 0x07f77793#32,
  0x00761613#32, 0x00f66633#32, 0x00061863#32, 0x00075863#32, 0xf805b603#32, 0x0080006f#32,
  0xfc074ee3#32, 0x00c5b023#32, 0x00858593#32, 0xfcd5e6e3#32, 0x26858593#32, 0x15058693#32,
  0x00014703#32, 0x00110113#32, 0x00777813#32, 0x01060633#32, 0xd8c59823#32, 0x00d59463#32,
  0x00000793#32, 0x00375713#32, 0x00e787b3#32, 0x00f59023#32, 0x00258593#32, 0xfc25eae3#32,
  0x82868113#32
]

private def rdBlkP  : List (BitVec 32) := (rodecCode.drop 0).take 2   -- addi a1; addi a3
private def rdBlkD  : List (BitVec 32) := (rodecCode.drop 2).take 1   -- li a2, 0
private def rdBlkB  : List (BitVec 32) := (rodecCode.drop 4).take 5   -- addi sp; andi; slli; or; bnez
private def rdBlkZ  : List (BitVec 32) := (rodecCode.drop 9).take 1   -- bgez a4, +16
private def rdBlkC  : List (BitVec 32) := (rodecCode.drop 10).take 2  -- ld a2, -128(a1); j +8
private def rdBlkL  : List (BitVec 32) := (rodecCode.drop 12).take 1  -- bltz a4, -36
private def rdBlkT  : List (BitVec 32) := (rodecCode.drop 13).take 3  -- sd a2, 0(a1); addi a1; bltu
private def rdBlkQ  : List (BitVec 32) := (rodecCode.drop 16).take 2  -- addi a1, +616; addi a3, +336
private def rdBlkH  : List (BitVec 32) := (rodecCode.drop 19).take 3  -- addi sp; andi a6; add a2
private def rdBlkR0 : List (BitVec 32) := (rodecCode.drop 23).take 1  -- bne a1, a3, +8
private def rdBlkR1 : List (BitVec 32) := (rodecCode.drop 24).take 1  -- li a5, 0
private def rdBlkI  : List (BitVec 32) := (rodecCode.drop 25).take 2  -- srli a4; add a5
private def rdBlkJ  : List (BitVec 32) := (rodecCode.drop 28).take 2  -- addi a1, +2; bltu a1, sp
private def rdBlkX  : List (BitVec 32) := (rodecCode.drop 30).take 1  -- addi sp, a3, -2008

shrincs_block rdSymP  := symRun {} rdBlkP  0x1000#64 3
shrincs_block rdSymD  := symRun {} rdBlkD  0x1000#64 2
shrincs_block rdSymB  := symRun {} rdBlkB  0x1000#64 6
shrincs_block rdSymZ  := symRun {} rdBlkZ  0x1000#64 2
shrincs_block rdSymC  := symRun {} rdBlkC  0x1000#64 3
shrincs_block rdSymL  := symRun {} rdBlkL  0x1000#64 2
shrincs_block rdSymT  := symRun {} rdBlkT  0x1000#64 4
shrincs_block rdSymQ  := symRun {} rdBlkQ  0x1000#64 3
shrincs_block rdSymH  := symRun {} rdBlkH  0x1000#64 4
shrincs_block rdSymR0 := symRun {} rdBlkR0 0x1000#64 2
shrincs_block rdSymR1 := symRun {} rdBlkR1 0x1000#64 2
shrincs_block rdSymI  := symRun {} rdBlkI  0x1000#64 3
shrincs_block rdSymJ  := symRun {} rdBlkJ  0x1000#64 3
shrincs_block rdSymX  := symRun {} rdBlkX  0x1000#64 2

private theorem rdIndepP  : allPcIndep rdBlkP  = true := rfl
private theorem rdIndepD  : allPcIndep rdBlkD  = true := rfl
private theorem rdIndepB  : allPcIndep rdBlkB  = true := rfl
private theorem rdIndepZ  : allPcIndep rdBlkZ  = true := rfl
private theorem rdIndepC  : allPcIndep rdBlkC  = true := rfl
private theorem rdIndepL  : allPcIndep rdBlkL  = true := rfl
private theorem rdIndepT  : allPcIndep rdBlkT  = true := rfl
private theorem rdIndepQ  : allPcIndep rdBlkQ  = true := rfl
private theorem rdIndepH  : allPcIndep rdBlkH  = true := rfl
private theorem rdIndepR0 : allPcIndep rdBlkR0 = true := rfl
private theorem rdIndepR1 : allPcIndep rdBlkR1 = true := rfl
private theorem rdIndepI  : allPcIndep rdBlkI  = true := rfl
private theorem rdIndepJ  : allPcIndep rdBlkJ  = true := rfl
private theorem rdIndepX  : allPcIndep rdBlkX  = true := rfl

private theorem rdPresP  : regFilePreserved [.x11, .x13] rdSymP.res.st.regs = true := rfl
private theorem rdPresD  : regFilePreserved [.x12] rdSymD.res.st.regs = true := rfl
private theorem rdPresB  : regFilePreserved [.x2, .x12, .x15] rdSymB.res.st.regs = true := rfl
private theorem rdPresZ  : regFilePreserved [] rdSymZ.res.st.regs = true := rfl
private theorem rdPresC  : regFilePreserved [.x12] rdSymC.res.st.regs = true := rfl
private theorem rdPresL  : regFilePreserved [] rdSymL.res.st.regs = true := rfl
private theorem rdPresT  : regFilePreserved [.x11] rdSymT.res.st.regs = true := rfl
private theorem rdPresQ  : regFilePreserved [.x11, .x13] rdSymQ.res.st.regs = true := rfl
private theorem rdPresH  : regFilePreserved [.x2, .x12, .x16] rdSymH.res.st.regs = true := rfl
private theorem rdPresR0 : regFilePreserved [] rdSymR0.res.st.regs = true := rfl
private theorem rdPresR1 : regFilePreserved [.x15] rdSymR1.res.st.regs = true := rfl
private theorem rdPresI  : regFilePreserved [.x14, .x15] rdSymI.res.st.regs = true := rfl
private theorem rdPresJ  : regFilePreserved [.x11] rdSymJ.res.st.regs = true := rfl
private theorem rdPresX  : regFilePreserved [.x2] rdSymX.res.st.regs = true := rfl

private theorem rdMemNilP  : rdSymP.res.st.mem  = [] := rfl
private theorem rdMemNilD  : rdSymD.res.st.mem  = [] := rfl
private theorem rdMemNilB  : rdSymB.res.st.mem  = [] := rfl
private theorem rdMemNilZ  : rdSymZ.res.st.mem  = [] := rfl
private theorem rdMemNilC  : rdSymC.res.st.mem  = [] := rfl
private theorem rdMemNilL  : rdSymL.res.st.mem  = [] := rfl
private theorem rdMemNilQ  : rdSymQ.res.st.mem  = [] := rfl
private theorem rdMemNilH  : rdSymH.res.st.mem  = [] := rfl
private theorem rdMemNilR0 : rdSymR0.res.st.mem = [] := rfl
private theorem rdMemNilR1 : rdSymR1.res.st.mem = [] := rfl
private theorem rdMemNilI  : rdSymI.res.st.mem  = [] := rfl
private theorem rdMemNilJ  : rdSymJ.res.st.mem  = [] := rfl
private theorem rdMemNilX  : rdSymX.res.st.mem  = [] := rfl

/-! ### Stage 1: the dword stream (`0..131`, 400 bytes) -/

/-- One stream byte: `lb a4, 0(sp)` + `[addi sp; andi; slli; or; bnez]` (`6` steps). -/
private theorem rd_byte_head {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (j : Nat) (hj : j < 400) (hpc : s.pc = R + 12#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffd30 + j))
    (hb : s.getByte (BitVec.ofNat 64 (0xfffd30 + j)) = lebBytes.getD j 0#8) :
    ∃ t, Steps image s 6 6 t ∧
      t.pc = (if accStep (s.getReg .x12) j ≠ 0#64 then R + 48#64 else R + 36#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffd30 + (j + 1)) ∧
      t.getReg .x12 = accStep (s.getReg .x12) j ∧
      t.getReg .x14 = sbyte j ∧
      t.getReg .x15 = sbyte j &&& 127#64 ∧
      RegsPreserved [.x2, .x12, .x14, .x15] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hf : fetch image s = some (.base (.LB .x14 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 3 0x00010703#32 rfl s (by rw [hpc])]; rfl
  have haddr : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffd30 + j) := by
    rw [hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg .x2 + signExtend12 0#12) 1 = true := by
    rw [haddr]
    apply accessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
    · exact Nat.mod_one _
  have hlb := Steps.of_lb hf hv
  set s1 := (s.setReg .x14 ((s.getByte (s.getReg .x2 + signExtend12 0#12)).signExtend 64)).setPC
    (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = R + BitVec.ofNat 64 (4 * 4) := by
    show s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hs1_14 : s1.getReg .x14 = sbyte j := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr, hb]; rfl
  have hs1_ne : ∀ r, r ≠ .x14 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hst := symRun_reloc rdSymB rdIndepB (CodeAt.sub hcode 4 5 (by decide)) s1 hs1pc
    (by simp [Result.obligs, rdSymB.res, Oblig.all])
  set t := rdSymB.res.st.toState s1 (rdSymB.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 4)) - 0x1000#64)) with ht
  have hregB : RegsPreserved [.x2, .x12, .x15] s1 t := SymState.regsPreserved rdPresB s1 _
  have ht12 : t.getReg .x12 = accStep (s.getReg .x12) j := by
    rw [ht, SymState.toState_getReg]
    simp only [rdSymB.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x12 (by decide), hs1_14]
    rfl
  refine ⟨t, Steps.of_eq (hlb.trans hst) (by simp [rdSymB.res]) (by simp [rdSymB.res]), ?_, ?_, ht12, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymB.res, E.eval, CmpOp.eval, BinOp.eval, hs1_ne .x12 (by decide), hs1_14]
    change (if (accStep (s.getReg .x12) j != 0#64) = true then _ else _) + _ = _
    by_cases hc : accStep (s.getReg .x12) j ≠ 0#64
    · rw [if_pos (bne_iff_ne.mpr hc), if_pos hc]; bv_omega
    · rw [if_neg (mt bne_iff_ne.mp hc), if_neg hc]; bv_omega
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymB.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x2 (by decide), hsp, bv_ofNat_add, Nat.add_assoc]
  · rw [hregB .x14 (by decide), hs1_14]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymB.res, RegFile.get, E.eval, BinOp.eval, hs1_14]
  · intro r hr
    rw [hregB r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs1_ne r (fun h => hr (by rw [h]; simp))]
  · intro a; rw [SymState.memEq_of_nil rdMemNilB s1 _ a, hs1_mem a]

/-- One nonzero stream byte (`7` steps: `rd_byte_head` + `bltz`). -/
private theorem rd_byte_nz {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (j : Nat) (hj : j < 400) (hpc : s.pc = R + 12#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffd30 + j))
    (hb : s.getByte (BitVec.ofNat 64 (0xfffd30 + j)) = lebBytes.getD j 0#8)
    (hnz : accStep (s.getReg .x12) j ≠ 0#64) :
    ∃ t, Steps image s 7 7 t ∧
      t.pc = (if BitVec.slt (sbyte j) 0#64 = true then R + 12#64 else R + 52#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffd30 + (j + 1)) ∧
      t.getReg .x12 = accStep (s.getReg .x12) j ∧
      t.getReg .x15 = sbyte j &&& 127#64 ∧
      RegsPreserved [.x2, .x12, .x14, .x15] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨s1, hst1, hs1pc, hs1_2, hs1_12, hs1_14, hs1_15, hreg1, hmem1⟩ :=
    rd_byte_head hcode s j hj hpc hsp hb
  rw [if_pos hnz] at hs1pc
  have hstL := symRun_reloc rdSymL rdIndepL (CodeAt.sub hcode 12 1 (by decide)) s1
    (by rw [hs1pc]) (by simp [Result.obligs, rdSymL.res, Oblig.all])
  set t := rdSymL.res.st.toState s1 (rdSymL.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 12)) - 0x1000#64)) with ht
  have hregL : RegsPreserved [] s1 t := SymState.regsPreserved rdPresL s1 _
  have hmemL : ∀ a, t.getMem a = s1.getMem a := SymState.memEq_of_nil rdMemNilL s1 _
  refine ⟨t, Steps.of_eq (hst1.trans hstL) (by simp [rdSymL.res]) (by simp [rdSymL.res]), ?_,
    by rw [hregL .x2 (by decide), hs1_2], by rw [hregL .x12 (by decide), hs1_12],
    by rw [hregL .x15 (by decide), hs1_15],
    fun r hr => (hregL r (by simp)).trans (hreg1 r hr), fun a => (hmemL a).trans (hmem1 a)⟩
  rw [ht, SymState.toState_pc]
  simp only [rdSymL.res, E.eval, CmpOp.eval, hs1_14]
  by_cases hc : BitVec.slt (sbyte j) 0#64 = true
  · simp only [hc, ↓reduceIte]; bv_omega
  · simp only [hc, ↓reduceIte, Bool.false_eq_true]; bv_omega

/-- Run `n + 1` bytes of a nonzero varint starting at `j`, ending at `e = j + n + 1`. -/
private theorem rd_bytes_nz {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (e : Nat) (he : e ≤ 400) (hlast : BitVec.slt (sbyte (e - 1)) 0#64 = false) :
    ∀ n j (s : MachineState), j + (n + 1) = e →
      (∀ k ≤ n, accFrom (s.getReg .x12) j (k + 1) ≠ 0#64) →
      (∀ j', j ≤ j' → j' < e - 1 → BitVec.slt (sbyte j') 0#64 = true) →
      s.pc = R + 12#64 → s.getReg .x2 = BitVec.ofNat 64 (0xfffd30 + j) →
      (∀ i, j ≤ i → i < e → s.getByte (BitVec.ofNat 64 (0xfffd30 + i)) = lebBytes.getD i 0#8) →
      ∃ t, Steps image s (7 * (n + 1)) (7 * (n + 1)) t ∧ t.pc = R + 52#64 ∧
        t.getReg .x2 = BitVec.ofNat 64 (0xfffd30 + e) ∧
        t.getReg .x12 = accFrom (s.getReg .x12) j (n + 1) ∧
        t.getReg .x15 = sbyte (e - 1) &&& 127#64 ∧
        RegsPreserved [.x2, .x12, .x14, .x15] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro j s hje hnz _ hpc hsp hbytes
    have hnz0 : accStep (s.getReg .x12) j ≠ 0#64 := by simpa [accFrom] using hnz 0 le_rfl
    obtain ⟨t, hst, htpc, ht2, ht12, ht15, hreg, hmem⟩ :=
      rd_byte_nz hcode s j (by omega) hpc hsp (hbytes j le_rfl (by omega)) hnz0
    have hje' : j = e - 1 := by omega
    have hl : BitVec.slt (sbyte j) 0#64 = false := by rw [hje']; exact hlast
    refine ⟨t, hst, by rw [htpc, hl]; rfl, by rw [ht2, show j + 1 = e by omega], by rw [ht12]; rfl,
      by rw [ht15, hje'], hreg, hmem⟩
  | succ n ih =>
    intro j s hje hnz hmsb hpc hsp hbytes
    have hnz0 : accStep (s.getReg .x12) j ≠ 0#64 := by simpa [accFrom] using hnz 0 (Nat.zero_le _)
    obtain ⟨t1, hst1, ht1pc, ht12, ht112, _, hreg1, hmem1⟩ :=
      rd_byte_nz hcode s j (by omega) hpc hsp (hbytes j le_rfl (by omega)) hnz0
    have ht1pc' : t1.pc = R + 12#64 := by rw [ht1pc, hmsb j le_rfl (by omega)]; rfl
    have hnz' : ∀ k ≤ n, accFrom (t1.getReg .x12) (j + 1) (k + 1) ≠ 0#64 := fun k hk => by
      rw [ht112]; exact hnz (k + 1) (by omega)
    obtain ⟨t, hst, htpc, ht2, ht12', ht15, hreg, hmem⟩ := ih (j + 1) t1 (by omega) hnz'
      (fun j' h1 h2 => hmsb j' (by omega) h2) ht1pc' ht12
      (fun i h1 h2 => by rw [getByte_of_memEq hmem1]; exact hbytes i (by omega) h2)
    refine ⟨t, Steps.of_eq (hst1.trans hst) (by omega) (by omega), htpc, ht2, ?_, ht15,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h), fun a => by rw [hmem a, hmem1 a]⟩
    rw [ht12', ht112]; rfl

/-- One dword (`d < 132`): `li a2, 0`, copy/zero/varint body, then `[sd, addi, bltu]`. -/
private theorem rd_dword {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (d : Nat) (hd : d < 132) (s : MachineState) (hpc : s.pc = R + 8#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffd30 + lebOff d))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (0xfff700 + 8 * d))
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 0xfffb20)
    (hprev : ∀ k < d, s.getMem (BitVec.ofNat 64 (0xfff700 + 8 * k)) = rodataWord k)
    (hbytes : ∀ i, lebOff d ≤ i → i < 400 →
      s.getByte (BitVec.ofNat 64 (0xfffd30 + i)) = lebBytes.getD i 0#8) :
    ∃ t, Steps image s (dwSteps d) (dwSteps d) t ∧
      t.pc = (if d + 1 < 132 then R + 8#64 else R + 64#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffd30 + lebOff (d + 1)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (0xfff700 + 8 * (d + 1)) ∧
      t.getReg .x12 = dwVal d ∧
      t.getReg .x15 = sbyte (lebOff (d + 1) - 1) &&& 127#64 ∧
      t.getMem (BitVec.ofNat 64 (0xfff700 + 8 * d)) = dwVal d ∧
      (∀ a, a ≠ BitVec.ofNat 64 (0xfff700 + 8 * d) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x11, .x12, .x14, .x15] s t := by
  have hok := dwOk_all d hd
  unfold DwOk at hok
  obtain ⟨hlt, hle, hbody⟩ := hok
  -- `li a2, 0`
  have hstD := symRun_reloc rdSymD rdIndepD (CodeAt.sub hcode 2 1 (by decide)) s
    (by rw [hpc]) (by simp [Result.obligs, rdSymD.res, Oblig.all])
  set s1 := rdSymD.res.st.toState s (rdSymD.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 2)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 12#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymD.res, E.eval]; bv_omega
  have hs1_12 : s1.getReg .x12 = 0#64 := by
    rw [hs1, SymState.toState_getReg]; simp [rdSymD.res, RegFile.get, E.eval]
  have hregD : RegsPreserved [.x12] s s1 := SymState.regsPreserved rdPresD s _
  have hmemD : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilD s _
  -- Decode body: arrives at `R + 52#64` with `a2 = dwVal d` in `dwSteps d - 4` steps!
  have hmid : ∃ s2, Steps image s1 (dwSteps d - 4) (dwSteps d - 4) s2 ∧
      s2.pc = R + 52#64 ∧
      s2.getReg .x2 = BitVec.ofNat 64 (0xfffd30 + lebOff (d + 1)) ∧
      s2.getReg .x12 = dwVal d ∧
      s2.getReg .x15 = sbyte (lebOff (d + 1) - 1) &&& 127#64 ∧
      RegsPreserved [.x2, .x12, .x14, .x15] s1 s2 ∧
      (∀ a, s2.getMem a = s1.getMem a) := by
    unfold dwSteps
    by_cases hcp : isCopy d = true
    · simp only [hcp, ↓reduceIte] at hbody ⊢
      obtain ⟨hd16, hstep1, hval⟩ := hbody
      have hb80 : lebBytes.getD (lebOff d) 0#8 = 0x80#8 := of_decide_eq_true hcp
      have hsb : sbyte (lebOff d) = (0x80#8 : Byte).signExtend 64 := by unfold sbyte; rw [hb80]
      have hacc0 : accStep (s1.getReg .x12) (lebOff d) = 0#64 := by
        rw [hs1_12]; unfold accStep; rw [hsb]; decide
      obtain ⟨u1, hst1, hu1pc, hu1_2, hu1_12, hu1_14, hu1_15, hreg1, hmem1⟩ :=
        rd_byte_head hcode s1 (lebOff d) (by omega) hs1pc (by rw [hregD .x2 (by decide), hsp])
          (by rw [getByte_of_memEq hmemD]; exact hbytes (lebOff d) le_rfl (by omega))
      rw [if_neg (by rw [hacc0]; decide)] at hu1pc
      -- `bgez a4, +16` (fallthrough since a4 = 0x80 sign-extended < 0)
      have hstZ := symRun_reloc rdSymZ rdIndepZ (CodeAt.sub hcode 9 1 (by decide)) u1
        (by rw [hu1pc]) (by simp [Result.obligs, rdSymZ.res, Oblig.all])
      set u2 := rdSymZ.res.st.toState u1 (rdSymZ.res.pc.eval u1 + ((R + BitVec.ofNat 64 (4 * 9)) - 0x1000#64)) with hu2
      have hregZ : RegsPreserved [] u1 u2 := SymState.regsPreserved rdPresZ u1 _
      have hmemZ : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rdMemNilZ u1 _
      have hu2pc : u2.pc = R + 40#64 := by
        rw [hu2, SymState.toState_pc]; simp only [rdSymZ.res, E.eval, CmpOp.eval, hu1_14, hsb]
        simp only [show (!BitVec.slt (BitVec.signExtend 64 0x80#8) 0#64) = false by decide,
          Bool.false_eq_true, ↓reduceIte]; bv_omega
      have hu2_11 : u2.getReg .x11 = BitVec.ofNat 64 (0xfff700 + 8 * d) := by
        rw [hregZ .x11 (by decide), hreg1 .x11 (by decide), hregD .x11 (by decide), ha1]
      have hsrc : u2.getReg .x11 + 0xffffffffffffff80#64 = BitVec.ofNat 64 (0xfff700 + 8 * (d - 16)) := by
        rw [hu2_11, show 0xfff700 + 8 * d = (0xfff700 + 8 * (d - 16)) + 128 by omega]
        exact ofNat_add_neg _ 128 _ (by decide)
      -- `ld a2, -128(a1); j +8`
      have hstC := symRun_reloc rdSymC rdIndepC (CodeAt.sub hcode 10 2 (by decide)) u2
        (by rw [hu2pc]) (by
          simp only [Result.obligs, rdSymC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsrc]
          apply accessValid_of_nat
          · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
          · rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      set s2 := rdSymC.res.st.toState u2 (rdSymC.res.pc.eval u2 + ((R + BitVec.ofNat 64 (4 * 10)) - 0x1000#64)) with hs2
      have hregC : RegsPreserved [.x12] u2 s2 := SymState.regsPreserved rdPresC u2 _
      have hmemC : ∀ a, s2.getMem a = u2.getMem a := SymState.memEq_of_nil rdMemNilC u2 _
      refine ⟨s2, Steps.of_eq ((hst1.trans hstZ).trans hstC) (by simp [rdSymZ.res, rdSymC.res])
        (by simp [rdSymZ.res, rdSymC.res]), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs2, SymState.toState_pc]; simp only [rdSymC.res, E.eval]; bv_omega
      · rw [hregC .x2 (by decide), hregZ .x2 (by decide), hu1_2, hstep1]
      · rw [hs2, SymState.toState_getReg]
        have h12 : (rdSymC.res.st.regs.get .x12).eval u2 = u2.getMem (u2.getReg .x11 + 0xffffffffffffff80#64) := rfl
        rw [h12, hsrc, hmemZ, hmem1, hmemD, hprev (d - 16) (by omega), hval]
      · rw [hregC .x15 (by decide), hregZ .x15 (by decide), hu1_15, show lebOff (d + 1) - 1 = lebOff d by omega]
      · intro r hr
        rw [hregC r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
          hregZ r (by simp), hreg1 r hr]
      · intro a; rw [hmemC, hmemZ, hmem1]
    · simp only [hcp, Bool.false_eq_true, ↓reduceIte] at hbody ⊢
      by_cases hz : isZero d = true
      · simp only [hz, ↓reduceIte] at hbody ⊢
        obtain ⟨hstep1, hval⟩ := hbody
        have hb00 : lebBytes.getD (lebOff d) 0#8 = 0x00#8 := of_decide_eq_true hz
        have hsb : sbyte (lebOff d) = 0#64 := by unfold sbyte; rw [hb00]; decide
        have hacc0 : accStep (s1.getReg .x12) (lebOff d) = 0#64 := by
          rw [hs1_12]; unfold accStep; rw [hsb]; decide
        obtain ⟨u1, hst1, hu1pc, hu1_2, hu1_12, hu1_14, hu1_15, hreg1, hmem1⟩ :=
          rd_byte_head hcode s1 (lebOff d) (by omega) hs1pc (by rw [hregD .x2 (by decide), hsp])
            (by rw [getByte_of_memEq hmemD]; exact hbytes (lebOff d) le_rfl (by omega))
        rw [if_neg (by rw [hacc0]; decide)] at hu1pc
        -- `bgez a4, +16` (taken since a4 = 0 >= 0 -> R + 52#64)
        have hstZ := symRun_reloc rdSymZ rdIndepZ (CodeAt.sub hcode 9 1 (by decide)) u1
          (by rw [hu1pc]) (by simp [Result.obligs, rdSymZ.res, Oblig.all])
        set s2 := rdSymZ.res.st.toState u1 (rdSymZ.res.pc.eval u1 + ((R + BitVec.ofNat 64 (4 * 9)) - 0x1000#64)) with hs2
        have hregZ : RegsPreserved [] u1 s2 := SymState.regsPreserved rdPresZ u1 _
        have hmemZ : ∀ a, s2.getMem a = u1.getMem a := SymState.memEq_of_nil rdMemNilZ u1 _
        refine ⟨s2, Steps.of_eq (hst1.trans hstZ) (by simp [rdSymZ.res]) (by simp [rdSymZ.res]),
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hs2, SymState.toState_pc]; simp only [rdSymZ.res, E.eval, CmpOp.eval, hu1_14, hsb]
          simp only [show (!BitVec.slt 0#64 0#64) = true by decide, ↓reduceIte]; bv_omega
        · rw [hregZ .x2 (by decide), hu1_2, hstep1]
        · rw [hregZ .x12 (by decide), hu1_12, hacc0, hval]
        · rw [hregZ .x15 (by decide), hu1_15, show lebOff (d + 1) - 1 = lebOff d by omega]
        · intro r hr; rw [hregZ r (by simp), hreg1 r hr]
        · intro a; rw [hmemZ, hmem1]
      · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hbody ⊢
        obtain ⟨hnz, hmsb, hlast, hval⟩ := hbody
        obtain ⟨s2, hstB, hs2pc, hs2_2, hs2_12, hs2_15, hregB, hmemB⟩ :=
          rd_bytes_nz hcode (lebOff (d + 1)) hle hlast (lebOff (d + 1) - lebOff d - 1) (lebOff d) s1 (by omega)
            (fun k hk => by rw [hs1_12]; exact hnz k (List.mem_range.mpr (by omega)))
            (fun j' h1 h2 => hmsb j' (List.mem_range'_1.mpr ⟨h1, by omega⟩)) hs1pc
            (by rw [hregD .x2 (by decide), hsp])
            (fun i h1 h2 => by rw [getByte_of_memEq hmemD]; exact hbytes i h1 (by omega))
        refine ⟨s2, Steps.of_eq hstB (by omega) (by omega), hs2pc, hs2_2, ?_, hs2_15, hregB, hmemB⟩
        rw [hs2_12, hs1_12, show lebOff (d + 1) - lebOff d - 1 + 1 = lebOff (d + 1) - lebOff d by omega, hval]
  obtain ⟨s2, hstMid, hs2pc, hs2_2, hs2_val, hs2_15, hregMid, hmemMid⟩ := hmid
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (0xfff700 + 8 * d) := by
    rw [hregMid .x11 (by decide), hregD .x11 (by decide), ha1]
  have hs2_13 : s2.getReg .x13 = BitVec.ofNat 64 0xfffb20 := by
    rw [hregMid .x13 (by decide), hregD .x13 (by decide), ha3]
  -- `[sd a2, 0(a1); addi a1, a1, 8; bltu a1, a3, dw]`
  have hstT := symRun_reloc rdSymT rdIndepT (CodeAt.sub hcode 13 3 (by decide)) s2
    (by rw [hs2pc]) (by
      simp only [Result.obligs, rdSymT.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_11, BitVec.add_zero]
      apply accessValid_of_nat
      · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
      · rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  set t := rdSymT.res.st.toState s2 (rdSymT.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4 * 13)) - 0x1000#64)) with ht
  have hregT : RegsPreserved [.x11] s2 t := SymState.regsPreserved rdPresT s2 _
  have ht11 : t.getReg .x11 = BitVec.ofNat 64 (0xfff700 + 8 * (d + 1)) := by
    rw [ht, SymState.toState_getReg]
    simp only [rdSymT.res, RegFile.get, E.eval, BinOp.eval, hs2_11, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have ht2 : t.getReg .x2 = BitVec.ofNat 64 (0xfffd30 + lebOff (d + 1)) := by
    rw [hregT .x2 (by decide), hs2_2]
  have hstTot : 1 + (dwSteps d - 4) + 3 = dwSteps d := by
    unfold dwSteps; split_ifs <;> omega
  refine ⟨t, Steps.of_eq ((hstD.trans hstMid).trans hstT) (by simp [rdSymD.res, rdSymT.res]; omega)
    (by simp [rdSymD.res, rdSymT.res]; omega), ?_, ht2, ht11, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymT.res, E.eval, CmpOp.eval, BinOp.eval, hs2_11, hs2_13, bv_ofNat_add]
    have hult : BitVec.ult (BitVec.ofNat 64 (0xfff700 + 8 * d + 8)) (BitVec.ofNat 64 0xfffb20) =
        decide (d + 1 < 132) := by
      unfold BitVec.ult
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
    by_cases hc : d + 1 < 132
    · simp only [hult, hc, decide_true, ↓reduceIte]; bv_omega
    · simp only [hult, hc, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
  · rw [hregT .x12 (by decide), hs2_val]
  · rw [hregT .x15 (by decide), hs2_15]
  · rw [ht, SymState.toState_getMem]
    simp only [rdSymT.res, memEval, Addr.eval, E.eval, hs2_11, BitVec.add_zero, ↓reduceIte]
    exact hs2_val
  · intro a ha
    rw [ht, SymState.toState_getMem]
    simp only [rdSymT.res, memEval, Addr.eval, E.eval, hs2_11, BitVec.add_zero, ha, ↓reduceIte]
    rw [hmemMid a, hmemD a]
  · exact (RegsPreserved.trans (c := [.x2, .x11, .x12, .x14, .x15]) hregD hregMid (by decide) (by decide)).trans
      hregT (by decide) (by decide)

private theorem dw_addr_ne {k d : Nat} (hk : k ≠ d) (hd : d < 132) (hk' : k < 132) :
    BitVec.ofNat 64 (0xfff700 + 8 * k) ≠ BitVec.ofNat 64 (0xfff700 + 8 * d) :=
  ofNat_ne (by omega) (by omega) (by omega)

/-- A dword store below `0xfffb20` leaves the image data bytes at `0xfffd30..0xfffff7` untouched. -/
private theorem data_byte_of_store {s t : MachineState} {d : Nat} (hd : d < 132)
    (hm : ∀ a, a ≠ BitVec.ofNat 64 (0xfff700 + 8 * d) → t.getMem a = s.getMem a) (i : Nat) (hi : i < 712) :
    t.getByte (BitVec.ofNat 64 (0xfffd30 + i)) = s.getByte (BitVec.ofNat 64 (0xfffd30 + i)) := by
  unfold MachineState.getByte
  rw [hm _ (fun h => by
    have h' := congrArg BitVec.toNat h
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
    omega)]

/-- Dwords `d .. 131`. -/
private theorem rd_loop {image : Image} {R : Word} (hcode : CodeAt image R rodecCode) :
    ∀ n d (s : MachineState), d + n = 131 → s.pc = R + 8#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffd30 + lebOff d) →
      s.getReg .x11 = BitVec.ofNat 64 (0xfff700 + 8 * d) →
      s.getReg .x13 = BitVec.ofNat 64 0xfffb20 →
      (∀ k < d, s.getMem (BitVec.ofNat 64 (0xfff700 + 8 * k)) = rodataWord k) →
      (∀ i, lebOff d ≤ i → i < 712 →
        s.getByte (BitVec.ofNat 64 (0xfffd30 + i)) = lebBytes.getD i 0#8) →
      ∃ t, Steps image s (dwStepsFrom d (n + 1)) (dwStepsFrom d (n + 1)) t ∧
        t.pc = R + 64#64 ∧ t.getReg .x2 = BitVec.ofNat 64 0xfffec0 ∧
        t.getReg .x11 = BitVec.ofNat 64 0xfffb20 ∧
        t.getReg .x12 = 0#64 ∧ t.getReg .x15 = 0#64 ∧
        (∀ k < 131, t.getMem (BitVec.ofNat 64 (0xfff700 + 8 * k)) = rodataWord k) ∧
        (∀ i, 400 ≤ i → i < 712 → t.getByte (BitVec.ofNat 64 (0xfffd30 + i)) = lebBytes.getD i 0#8) ∧
        (∀ a : Word, a.toNat < 0xfff700 → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x11, .x12, .x14, .x15] s t := by
  intro n
  induction n with
  | zero =>
    intro d s hd hpc hsp ha1 ha3 hprev hbytes
    have hd' : d = 131 := by omega
    subst hd'
    obtain ⟨t, hst, htpc, ht2, ht11, ht12, ht15, _, hm, hreg⟩ :=
      rd_dword hcode 131 (by decide) s hpc hsp ha1 ha3 hprev (fun i h1 h2 => hbytes i h1 (by omega))
    refine ⟨t, Steps.of_eq hst (by simp [dwStepsFrom]) (by simp [dwStepsFrom]),
      by simpa using htpc,
      by rw [ht2, lebOff_132],
      by rw [ht11],
      by rw [ht12]; rfl,
      by rw [ht15, lebOff_132]; exact sbyte_399,
      fun k hk => by rw [hm _ (dw_addr_ne (by omega) (by decide) (by omega))]; exact hprev k hk,
      fun i h1 h2 => by rw [data_byte_of_store (by decide) hm i h2]; exact hbytes i (by rw [lebOff_131]; omega) h2,
      fun a ha => hm a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega),
      hreg⟩
  | succ n ih =>
    intro d s hd hpc hsp ha1 ha3 hprev hbytes
    obtain ⟨s1, hst1, hs1pc, hs1_2, hs1_11, _, _, hw1, hm1, hreg1⟩ :=
      rd_dword hcode d (by omega) s hpc hsp ha1 ha3 hprev (fun i h1 h2 => hbytes i h1 (by omega))
    have hs1pc' : s1.pc = R + 8#64 := by rw [hs1pc, if_pos (by omega)]
    have hprev1 : ∀ k < d + 1, s1.getMem (BitVec.ofNat 64 (0xfff700 + 8 * k)) = rodataWord k := by
      intro k hk
      by_cases hkd : k = d
      · subst hkd; rw [hw1, dwVal_lt (by omega)]
      · rw [hm1 _ (dw_addr_ne hkd (by omega) (by omega))]; exact hprev k (by omega)
    have hok := dwOk_all d (by omega)
    have hbytes1 : ∀ i, lebOff (d + 1) ≤ i → i < 712 →
        s1.getByte (BitVec.ofNat 64 (0xfffd30 + i)) = lebBytes.getD i 0#8 := fun i h1 h2 => by
      rw [data_byte_of_store (by omega) hm1 i h2]
      exact hbytes i (by have := hok.1; omega) h2
    obtain ⟨t, hst2, htpc, ht2, ht11, ht12, ht15, hwt, hbt, hmt, hreg2⟩ :=
      ih (d + 1) s1 (by omega) hs1pc' hs1_2 hs1_11 (by rw [hreg1 .x13 (by decide), ha3]) hprev1 hbytes1
    refine ⟨t, Steps.of_eq (hst1.trans hst2) (by simp [dwStepsFrom]) (by simp [dwStepsFrom]),
      htpc, ht2, ht11, ht12, ht15, hwt, hbt,
      fun a ha => by rw [hmt a ha, hm1 a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)],
      hreg1.trans hreg2 (fun _ h => h) (fun _ h => h)⟩

/-! ### Stage 2: combined cumulative table loop (`T0` + `TM ++ TL`, 312 bytes) -/

private def cumStepCost (k : Nat) : Nat := if k = 168 then 12 else 11

private def cumStepsFrom (k : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cumStepCost k + cumStepsFrom (k + 1) n

private theorem cumSteps_total : cumStepsFrom 0 312 = 3433 := by decide +kernel

/-- One iteration `k < 312` of `cum`: writes `T0[k]` at `0xfffb18 + 2k` and `TM/TL` at `0xfffd88 + 2k`. -/
private theorem cum_step {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (k : Nat) (hk : k < 312) (b : Byte) (s : MachineState) (hpc : s.pc = R + 72#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffec0 + k))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (0xfffd88 + 2 * k))
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 0xfffed8)
    (hb : s.getByte (BitVec.ofNat 64 (0xfffec0 + k)) = b) :
    let a5' := (if k = 168 then 0#64 else s.getReg .x15) + hi5 b
    ∃ t, Steps image s (cumStepCost k) (cumStepCost k) t ∧
      t.pc = (if k + 1 < 312 then R + 72#64 else R + 120#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffec0 + (k + 1)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (0xfffd88 + 2 * (k + 1)) ∧
      t.getReg .x12 = s.getReg .x12 + lo3 b ∧
      t.getReg .x15 = a5' ∧
      t.getByte (BitVec.ofNat 64 (0xfffb18 + 2 * k)) = (s.getReg .x12 + lo3 b).extractLsb' 0 8 ∧
      t.getByte (BitVec.ofNat 64 (0xfffb18 + 2 * k + 1)) = (s.getReg .x12 + lo3 b).extractLsb' 8 8 ∧
      t.getByte (BitVec.ofNat 64 (0xfffd88 + 2 * k)) = a5'.extractLsb' 0 8 ∧
      t.getByte (BitVec.ofNat 64 (0xfffd88 + 2 * k + 1)) = a5'.extractLsb' 8 8 ∧
      (∀ a : Word,
        (a.toNat ≠ 0xfffb18 + 2 * k ∧ a.toNat ≠ 0xfffb18 + 2 * k + 1) →
        (a.toNat ≠ 0xfffd88 + 2 * k ∧ a.toNat ≠ 0xfffd88 + 2 * k + 1) →
        t.getByte a = s.getByte a) ∧
      (∀ a : Word, a.toNat < 0xfffb18 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x11, .x12, .x14, .x15, .x16] s t := by
  -- `lbu a4, 0(sp)`
  have hf : fetch image s = some (.base (.LBU .x14 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 18 0x00014703#32 rfl s (by rw [hpc])]; rfl
  have haddr : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 (0xfffec0 + k) := by
    rw [hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg .x2 + BitVec.signExtend 64 0#12) 1 = true := by
    change accessValid (s.getReg .x2 + signExtend12 0#12) 1 = true
    rw [haddr]
    exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _)
  have hstep1 : ordinaryStep s (.base (.LBU .x14 .x2 0#12)) =
      some ((s.setReg .x14 ((s.getByte (s.getReg .x2 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    unfold ordinaryStep memoryArgumentsValid memAccess
    simp only [hv, ↓reduceIte, execInstrBr, RiscvZkvm.Rv64.signExtend12]; rfl
  have hlb := Steps.step hf hstep1 (Steps.refl _)
  set s1 := (s.setReg .x14 ((s.getByte (s.getReg .x2 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = R + BitVec.ofNat 64 (4 * 19) := by show s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hs1_14 : s1.getReg .x14 = b.zeroExtend 64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr, hb]
  have hs1_ne : ∀ r, r ≠ .x14 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_mem : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  -- `[addi sp, sp, 1; andi a6, a4, 7; add a2, a2, a6]`
  have hstH := symRun_reloc rdSymH rdIndepH (CodeAt.sub hcode 19 3 (by decide)) s1 hs1pc
    (by simp [Result.obligs, rdSymH.res, Oblig.all])
  set s2 := rdSymH.res.st.toState s1 (rdSymH.res.pc.eval s1 + ((R + BitVec.ofNat 64 (4 * 19)) - 0x1000#64)) with hs2
  have hregH : RegsPreserved [.x2, .x12, .x16] s1 s2 := SymState.regsPreserved rdPresH s1 _
  have hmemH : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil rdMemNilH s1 _
  have hs2pc : s2.pc = R + 88#64 := by rw [hs2, SymState.toState_pc]; simp only [rdSymH.res, E.eval]; bv_omega
  have hs2_2 : s2.getReg .x2 = BitVec.ofNat 64 (0xfffec0 + (k + 1)) := by
    rw [hs2, SymState.toState_getReg]
    simp only [rdSymH.res, RegFile.get, E.eval, BinOp.eval, hs1_ne .x2 (by decide), hsp, bv_ofNat_add, Nat.add_assoc]
  have hs2_12 : s2.getReg .x12 = s.getReg .x12 + lo3 b := by
    rw [hs2, SymState.toState_getReg]
    have h12 : (rdSymH.res.st.regs.get .x12).eval s1 = s1.getReg .x12 + (s1.getReg .x14 &&& 7#64) := rfl
    rw [h12, hs1_ne .x12 (by decide), hs1_14]; rfl
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (0xfffd88 + 2 * k) := by
    rw [hregH .x11 (by decide), hs1_ne .x11 (by decide), ha1]
  have hs2_13 : s2.getReg .x13 = BitVec.ofNat 64 0xfffed8 := by
    rw [hregH .x13 (by decide), hs1_ne .x13 (by decide), ha3]
  have hs2_14 : s2.getReg .x14 = b.zeroExtend 64 := by rw [hregH .x14 (by decide), hs1_14]
  have hs2_15 : s2.getReg .x15 = s.getReg .x15 := by rw [hregH .x15 (by decide), hs1_ne .x15 (by decide)]
  -- `sh a2, -624(a1)`
  obtain ⟨s3, hst3, hs3pc, hs3r, hs3lo, hs3hi, hs3o, hs3m⟩ :=
    sh_step (A := 0xfffb18 + 2 * k) (v := s.getReg .x12 + lo3 b)
      (show fetch image s2 = some (.base (.SH .x11 .x12 0xd90#12)) by
        rw [CodeAt.fetch_at hcode 22 0xd8c59823#32 rfl s2 (by rw [hs2pc])]; rfl)
      (by rw [hs2_11, show 0xfffd88 + 2 * k = (0xfffb18 + 2 * k) + 624 by omega]
          exact ofNat_add_neg _ 624 _ (by decide))
      (by omega) (by unfold MEMORY_BYTES; omega) hs2_12
  -- `bne a1, a3, +8` (+ optional `li a5, 0` when `k = 168`)
  have hs3pc' : s3.pc = R + BitVec.ofNat 64 (4 * 23) := by rw [hs3pc, hs2pc]; bv_omega
  have hstR0 := symRun_reloc rdSymR0 rdIndepR0 (CodeAt.sub hcode 23 1 (by decide)) s3 hs3pc'
    (by simp [Result.obligs, rdSymR0.res, Oblig.all])
  set s3a := rdSymR0.res.st.toState s3 (rdSymR0.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4 * 23)) - 0x1000#64)) with hs3a
  have hregR0 : RegsPreserved [] s3 s3a := SymState.regsPreserved rdPresR0 s3 _
  have hmemR0 : ∀ a, s3a.getMem a = s3.getMem a := SymState.memEq_of_nil rdMemNilR0 s3 _
  have hreset : ∃ s3b, Steps image s3a (if k = 168 then 1 else 0) (if k = 168 then 1 else 0) s3b ∧
      s3b.pc = R + BitVec.ofNat 64 (4 * 25) ∧
      s3b.getReg .x15 = (if k = 168 then 0#64 else s.getReg .x15) ∧
      RegsPreserved [.x15] s3a s3b ∧
      (∀ a, s3b.getMem a = s3a.getMem a) := by
    have heq_cond : (BitVec.ofNat 64 (0xfffd88 + 2 * k) ≠ BitVec.ofNat 64 0xfffed8) ↔ (k ≠ 168) := by
      constructor
      · intro h hk168; subst hk168; exact h rfl
      · intro hne; exact ofNat_ne (by omega) (by omega) (by omega)
    by_cases hk168 : k = 168
    · subst hk168
      have hs3apc : s3a.pc = R + BitVec.ofNat 64 (4 * 24) := by
        rw [hs3a, SymState.toState_pc]
        simp only [rdSymR0.res, E.eval, CmpOp.eval, hs3r, hs2_11, hs2_13]
        simp only [show (BitVec.ofNat 64 (0xfffd88 + 2 * 168) != BitVec.ofNat 64 0xfffed8) = false by decide,
          Bool.false_eq_true, ↓reduceIte]; bv_omega
      have hstR1 := symRun_reloc rdSymR1 rdIndepR1 (CodeAt.sub hcode 24 1 (by decide)) s3a hs3apc
        (by simp [Result.obligs, rdSymR1.res, Oblig.all])
      set s3b := rdSymR1.res.st.toState s3a (rdSymR1.res.pc.eval s3a + ((R + BitVec.ofNat 64 (4 * 24)) - 0x1000#64)) with hs3b
      refine ⟨s3b, Steps.of_eq hstR1 (by simp [rdSymR1.res]) (by simp [rdSymR1.res]), ?_, ?_,
        SymState.regsPreserved rdPresR1 s3a _, SymState.memEq_of_nil rdMemNilR1 s3a _⟩
      · rw [hs3b, SymState.toState_pc]; simp only [rdSymR1.res, E.eval]; bv_omega
      · rw [hs3b, SymState.toState_getReg]; simp [rdSymR1.res, RegFile.get, E.eval]
    · have hne : (BitVec.ofNat 64 (0xfffd88 + 2 * k) != BitVec.ofNat 64 0xfffed8) = true :=
        bne_iff_ne.mpr (heq_cond.mpr hk168)
      have hs3apc : s3a.pc = R + BitVec.ofNat 64 (4 * 25) := by
        rw [hs3a, SymState.toState_pc]
        simp only [rdSymR0.res, E.eval, CmpOp.eval, hs3r, hs2_11, hs2_13, hne, ↓reduceIte]; bv_omega
      refine ⟨s3a, by simp only [hk168, ↓reduceIte]; exact Steps.refl _, hs3apc,
        by simp only [hk168, ↓reduceIte]; rw [hregR0 .x15 (by decide), hs3r, hs2_15],
        fun _ _ => rfl, fun _ => rfl⟩
  obtain ⟨s3b, hstR1, hs3bpc, hs3b_15, hregR1, hmemR1⟩ := hreset
  -- `[srli a4, a4, 3; add a5, a5, a4]`
  have hstI := symRun_reloc rdSymI rdIndepI (CodeAt.sub hcode 25 2 (by decide)) s3b hs3bpc
    (by simp [Result.obligs, rdSymI.res, Oblig.all])
  set s4 := rdSymI.res.st.toState s3b (rdSymI.res.pc.eval s3b + ((R + BitVec.ofNat 64 (4 * 25)) - 0x1000#64)) with hs4
  have hregI : RegsPreserved [.x14, .x15] s3b s4 := SymState.regsPreserved rdPresI s3b _
  have hmemI : ∀ a, s4.getMem a = s3b.getMem a := SymState.memEq_of_nil rdMemNilI s3b _
  have hs4pc : s4.pc = R + 108#64 := by rw [hs4, SymState.toState_pc]; simp only [rdSymI.res, E.eval]; bv_omega
  have hs3b_14 : s3b.getReg .x14 = b.zeroExtend 64 := by
    rw [hregR1 .x14 (by decide), hregR0 .x14 (by decide), hs3r, hs2_14]
  have hs4_15 : s4.getReg .x15 = (if k = 168 then 0#64 else s.getReg .x15) + hi5 b := by
    rw [hs4, SymState.toState_getReg]
    have h15 : (rdSymI.res.st.regs.get .x15).eval s3b = s3b.getReg .x15 + (s3b.getReg .x14 >>> 3) := rfl
    rw [h15, hs3b_15, hs3b_14]; rfl
  have hs4_11 : s4.getReg .x11 = BitVec.ofNat 64 (0xfffd88 + 2 * k) := by
    rw [hregI .x11 (by decide), hregR1 .x11 (by decide), hregR0 .x11 (by decide), hs3r, hs2_11]
  -- `sh a5, 0(a1)`
  obtain ⟨s5, hst5, hs5pc, hs5r, hs5lo, hs5hi, hs5o, hs5m⟩ :=
    sh_step (A := 0xfffd88 + 2 * k) (v := (if k = 168 then 0#64 else s.getReg .x15) + hi5 b)
      (show fetch image s4 = some (.base (.SH .x11 .x15 0#12)) by
        rw [CodeAt.fetch_at hcode 27 0x00f59023#32 rfl s4 (by rw [hs4pc])]; rfl)
      (by rw [hs4_11, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero])
      (by omega) (by unfold MEMORY_BYTES; omega) hs4_15
  -- `[addi a1, a1, 2; bltu a1, sp, cum]`
  have hs5pc' : s5.pc = R + BitVec.ofNat 64 (4 * 28) := by rw [hs5pc, hs4pc]; bv_omega
  have hstJ := symRun_reloc rdSymJ rdIndepJ (CodeAt.sub hcode 28 2 (by decide)) s5 hs5pc'
    (by simp [Result.obligs, rdSymJ.res, Oblig.all])
  set t := rdSymJ.res.st.toState s5 (rdSymJ.res.pc.eval s5 + ((R + BitVec.ofNat 64 (4 * 28)) - 0x1000#64)) with ht
  have hregJ : RegsPreserved [.x11] s5 t := SymState.regsPreserved rdPresJ s5 _
  have hmemJ : ∀ a, t.getMem a = s5.getMem a := SymState.memEq_of_nil rdMemNilJ s5 _
  have hs5_11 : s5.getReg .x11 = BitVec.ofNat 64 (0xfffd88 + 2 * k) := by rw [hs5r, hs4_11]
  have hs5_2 : s5.getReg .x2 = BitVec.ofNat 64 (0xfffec0 + (k + 1)) := by
    rw [hs5r, hregI .x2 (by decide), hregR1 .x2 (by decide), hregR0 .x2 (by decide), hs3r, hs2_2]
  have hmem_s3s4 : ∀ a, s4.getMem a = s3.getMem a := fun a => by rw [hmemI, hmemR1, hmemR0]
  refine ⟨t, Steps.of_eq (((((((hlb.trans hstH).trans hst3).trans hstR0).trans hstR1).trans hstI).trans hst5).trans hstJ)
      (by by_cases h168 : k = 168 <;> simp [h168, rdSymH.res, rdSymR0.res, rdSymI.res, rdSymJ.res, cumStepCost])
      (by by_cases h168 : k = 168 <;> simp [h168, rdSymH.res, rdSymR0.res, rdSymI.res, rdSymJ.res, cumStepCost, instructionCycles]),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymJ.res, E.eval, CmpOp.eval, BinOp.eval, hs5_11, hs5_2, bv_ofNat_add]
    have hult : BitVec.ult (BitVec.ofNat 64 (0xfffd88 + 2 * k + 2)) (BitVec.ofNat 64 (0xfffec0 + (k + 1))) =
        decide (k + 1 < 312) := by
      unfold BitVec.ult
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
    by_cases hc : k + 1 < 312
    · simp only [hult, hc, decide_true, ↓reduceIte]; bv_omega
    · simp only [hult, hc, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
  · rw [hregJ .x2 (by decide), hs5_2]
  · rw [ht, SymState.toState_getReg]
    simp only [rdSymJ.res, RegFile.get, E.eval, BinOp.eval, hs5_11, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · rw [hregJ .x12 (by decide), hs5r, hregI .x12 (by decide), hregR1 .x12 (by decide),
      hregR0 .x12 (by decide), hs3r, hs2_12]
  · rw [hregJ .x15 (by decide), hs5r, hs4_15]
  · rw [getByte_of_memEq hmemJ,
      hs5o _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      getByte_of_memEq hmem_s3s4, hs3lo]
  · rw [getByte_of_memEq hmemJ,
      hs5o _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      getByte_of_memEq hmem_s3s4, hs3hi]
  · rw [getByte_of_memEq hmemJ, hs5lo]
  · rw [getByte_of_memEq hmemJ, hs5hi]
  · intro a hA hB
    rw [getByte_of_memEq hmemJ, hs5o a hB.1 hB.2, getByte_of_memEq hmem_s3s4,
      hs3o a hA.1 hA.2, getByte_of_memEq hmemH, getByte_of_memEq hs1_mem]
  · intro a ha
    rw [hmemJ, hs5m a (by omega), hmem_s3s4, hs3m a (by omega), hmemH, hs1_mem]
  · intro r hr
    rw [hregJ r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs5r,
      hregI r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hregR1 r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hregR0 r (by simp), hs3r,
      hregH r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs1_ne r (fun h => hr (by rw [h]; simp))]

/-- Combined cumulative loop bytes `k .. 311`. -/
private theorem cum_loop {image : Image} {R : Word} (hcode : CodeAt image R rodecCode) :
    ∀ (l : List Byte) (k : Nat) (s : MachineState), k + l.length = 312 → l ≠ [] →
      s.pc = R + 72#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffec0 + k) →
      s.getReg .x11 = BitVec.ofNat 64 (0xfffd88 + 2 * k) →
      s.getReg .x13 = BitVec.ofNat 64 0xfffed8 →
      (∀ i < l.length, s.getByte (BitVec.ofNat 64 (0xfffec0 + k + i)) = l.getD i 0#8) →
      ∃ t, Steps image s (cumStepsFrom k l.length) (cumStepsFrom k l.length) t ∧ t.pc = R + 120#64 ∧
        (∀ i < 2 * l.length, t.getByte (BitVec.ofNat 64 (0xfffb18 + 2 * k + i)) =
          (cumOutA (s.getReg .x12) l).getD i 0#8) ∧
        (∀ i < 2 * l.length, t.getByte (BitVec.ofNat 64 (0xfffd88 + 2 * k + i)) =
          (cumOutB k (s.getReg .x15) l).getD i 0#8) ∧
        (∀ a : Word, a.toNat < 0xfffb18 + 2 * k ∨ (0xfffd88 ≤ a.toNat ∧ a.toNat < 0xfffd88 + 2 * k) →
          t.getByte a = s.getByte a) ∧
        (∀ a : Word, a.toNat < 0xfffb18 → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x11, .x12, .x14, .x15, .x16] s t := by
  intro l
  induction l with
  | nil => intro _ _ _ hne; exact absurd rfl hne
  | cons b bs ih =>
    intro k s hk _ hpc hsp ha1 ha3 hbytes
    obtain ⟨s1, hst1, hs1pc, hs1_2, hs1_11, hs1_12, hs1_15, h1Alo, h1Ahi, h1Blo, h1Bhi, h1o, h1m, hreg1⟩ :=
      cum_step hcode k (by simp at hk; omega) b s hpc hsp ha1 ha3 (by simpa using hbytes 0 (by simp))
    cases bs with
    | nil =>
      have hk311 : k = 311 := by simp at hk; omega
      refine ⟨s1, Steps.of_eq hst1 (by simp [cumStepsFrom]) (by simp [cumStepsFrom]),
        by rw [hs1pc, if_neg (by omega)], ?_, ?_, ?_, h1m, hreg1⟩
      · intro i hi; simp at hi
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · simpa [cumOutA] using h1Alo
        · simpa [cumOutA] using h1Ahi
      · intro i hi; simp at hi
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · simpa [cumOutB] using h1Blo
        · simpa [cumOutB] using h1Bhi
      · intro a ha; exact h1o a (by rcases ha with h | h <;> omega) (by rcases ha with h | h <;> omega)
    | cons b' bs' =>
      have hlen : (b' :: bs').length = (b :: b' :: bs').length - 1 := rfl
      have hs1pc' : s1.pc = R + 72#64 := by rw [hs1pc, if_pos (by simp at hk; omega)]
      have hbytes1 : ∀ i < (b' :: bs').length,
          s1.getByte (BitVec.ofNat 64 (0xfffec0 + (k + 1) + i)) = (b' :: bs').getD i 0#8 := fun i hi => by
        rw [h1o _
          (by rw [bv_ofNat_toNat_of_lt (by simp at hi hk; omega)]; simp at hi hk; omega)
          (by rw [bv_ofNat_toNat_of_lt (by simp at hi hk; omega)]; simp at hi hk; omega),
          show 0xfffec0 + (k + 1) + i = 0xfffec0 + k + (i + 1) by omega]
        simpa using hbytes (i + 1) (by simp at hi ⊢; omega)
      obtain ⟨t, hst2, htpc, h2A, h2B, h2o, h2m, hreg2⟩ :=
        ih (k + 1) s1 (by simp at hk ⊢; omega) (by simp) hs1pc' hs1_2 hs1_11
          (by rw [hreg1 .x13 (by decide), ha3]) hbytes1
      refine ⟨t, Steps.of_eq (hst1.trans hst2) (by simp [cumStepsFrom]) (by simp [cumStepsFrom]),
        htpc, ?_, ?_, ?_, fun a ha => (h2m a ha).trans (h1m a ha),
        hreg1.trans hreg2 (fun _ h => h) (fun _ h => h)⟩
      · intro i hi
        by_cases h01 : i < 2
        · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
          · rw [h2o _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by simp at hk; omega)]; omega))]
            simpa [cumOutA] using h1Alo
          · rw [h2o _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by simp at hk; omega)]; omega))]
            simpa [cumOutA] using h1Ahi
        · have h := h2A (i - 2) (by simp at hi ⊢; omega)
          rw [show 0xfffb18 + 2 * (k + 1) + (i - 2) = 0xfffb18 + 2 * k + i by omega, hs1_12] at h
          rw [h]; simp only [cumOutA]; cases i with
          | zero => omega
          | succ i' => cases i' with
            | zero => omega
            | succ i'' => simp
      · intro i hi
        by_cases h01 : i < 2
        · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
          · rw [h2o _ (Or.inr ⟨by rw [bv_ofNat_toNat_of_lt (by simp at hk; omega)]; omega,
                               by rw [bv_ofNat_toNat_of_lt (by simp at hk; omega)]; omega⟩)]
            simpa [cumOutB] using h1Blo
          · rw [h2o _ (Or.inr ⟨by rw [bv_ofNat_toNat_of_lt (by simp at hk; omega)]; omega,
                               by rw [bv_ofNat_toNat_of_lt (by simp at hk; omega)]; omega⟩)]
            simpa [cumOutB] using h1Bhi
        · have h := h2B (i - 2) (by simp at hi ⊢; omega)
          rw [show 0xfffd88 + 2 * (k + 1) + (i - 2) = 0xfffd88 + 2 * k + i by omega, hs1_15] at h
          rw [h]; simp only [cumOutB]; cases i with
          | zero => omega
          | succ i' => cases i' with
            | zero => omega
            | succ i'' => simp
      · intro a ha
        have hklt : k < 312 := by simp at hk; omega
        rw [h2o a (by rcases ha with h | ⟨h1, h2⟩; left; omega; right; omega),
          h1o a (by rcases ha with h | ⟨h1, h2⟩ <;> omega) (by rcases ha with h | ⟨h1, h2⟩ <;> omega)]

/-! ### Full decoder run (`6784` steps) and call wrapper (`6786` steps) -/

theorem rd_run {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (hpc : s.pc = R) (hsp : s.getReg .x2 = 0xfffd30#64) (hleb : LebAt s) :
    ∃ t, Steps image s 6784 6784 t ∧ t.pc = R + 124#64 ∧ t.getReg .x2 = DATA_BASE ∧
      RodataAt t ∧ (∀ a : Word, a.toNat < 0xfff700 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x11, .x12, .x13, .x14, .x15, .x16] s t := by
  -- `[0..1]`: `addi a1, sp, -1584; addi a3, a1, 1056`
  have hstP := symRun_reloc rdSymP rdIndepP (CodeAt.sub hcode 0 2 (by decide)) s
    (by rw [hpc]; bv_omega) (by simp [Result.obligs, rdSymP.res, Oblig.all])
  set s1 := rdSymP.res.st.toState s (rdSymP.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hregP : RegsPreserved [.x11, .x13] s s1 := SymState.regsPreserved rdPresP s _
  have hmemP : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilP s _
  have hs1pc : s1.pc = R + 8#64 := by rw [hs1, SymState.toState_pc]; simp only [rdSymP.res, E.eval]; bv_omega
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 0xfff700 := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, hsp]; rfl
  have hs1_13 : s1.getReg .x13 = BitVec.ofNat 64 0xfffb20 := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, hsp]; rfl
  -- Stage 1: dwords `0..131`
  obtain ⟨s2, hstL, hs2pc, hs2_2, hs2_11, hs2_12, hs2_15, hs2w, hs2tail, hs2m, hregL⟩ :=
    rd_loop hcode 131 0 s1 rfl hs1pc
      (by rw [hregP .x2 (by decide), hsp]; rfl) hs1_11 hs1_13 (fun _ hk => by omega)
      (fun i _ hi => by
        rw [getByte_of_memEq hmemP]
        have h := hleb i hi
        rwa [show 0xfffd30#64 + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfffd30 + i) from bv_ofNat_add _ _] at h)
  -- `[16..17]`: `addi a1, a1, 616; addi a3, a1, 336`
  have hstQ := symRun_reloc rdSymQ rdIndepQ (CodeAt.sub hcode 16 2 (by decide)) s2
    (by rw [hs2pc]) (by simp [Result.obligs, rdSymQ.res, Oblig.all])
  set s3 := rdSymQ.res.st.toState s2 (rdSymQ.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4 * 16)) - 0x1000#64)) with hs3
  have hregQ : RegsPreserved [.x11, .x13] s2 s3 := SymState.regsPreserved rdPresQ s2 _
  have hmemQ : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil rdMemNilQ s2 _
  have hs3pc : s3.pc = R + 72#64 := by rw [hs3, SymState.toState_pc]; simp only [rdSymQ.res, E.eval]; bv_omega
  have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 0xfffd88 := by
    rw [hs3, SymState.toState_getReg]; simp only [rdSymQ.res, RegFile.get, E.eval, BinOp.eval, hs2_11]; rfl
  have hs3_13 : s3.getReg .x13 = BitVec.ofNat 64 0xfffed8 := by
    rw [hs3, SymState.toState_getReg]; simp only [rdSymQ.res, RegFile.get, E.eval, BinOp.eval, hs2_11]; rfl
  -- Stage 2: 312 combined cumulative delta bytes (`T0` + `TM` + `TL`)
  obtain ⟨s4, hstC, hs4pc, hs4A, hs4B, _, hs4m, hregC⟩ :=
    cum_loop hcode cumBytes 0 s3 (by rw [cumBytes_length]) (by decide +kernel) hs3pc
      (by rw [hregQ .x2 (by decide), hs2_2]) hs3_11 hs3_13
      (fun i hi => by
        rw [cumBytes_length] at hi
        have h := hs2tail (400 + i) (by omega) (by omega)
        rw [show 0xfffd30 + (400 + i) = 0xfffec0 + 0 + i by omega] at h
        rw [getByte_of_memEq hmemQ, h]
        exact (getD_drop lebBytes 400 i).symm)
  have hs4_13 : s4.getReg .x13 = BitVec.ofNat 64 0xfffed8 := by
    rw [hregC .x13 (by decide), hs3_13]
  -- `[30]`: `addi sp, a3, -2008`
  have hstX := symRun_reloc rdSymX rdIndepX (CodeAt.sub hcode 30 1 (by decide)) s4
    (by rw [hs4pc]) (by simp [Result.obligs, rdSymX.res, Oblig.all])
  set t := rdSymX.res.st.toState s4 (rdSymX.res.pc.eval s4 + ((R + BitVec.ofNat 64 (4 * 30)) - 0x1000#64)) with ht
  have hregX : RegsPreserved [.x2] s4 t := SymState.regsPreserved rdPresX s4 _
  have hmemX : ∀ a, t.getMem a = s4.getMem a := SymState.memEq_of_nil rdMemNilX s4 _
  have hsteps_eq : rdSymP.res.steps + dwStepsFrom 0 132 + rdSymQ.res.steps +
      cumStepsFrom 0 cumBytes.length + rdSymX.res.steps = 6784 := by
    rw [dwSteps_total, cumBytes_length, cumSteps_total]; decide
  have hcycles_eq : rdSymP.res.cycles + dwStepsFrom 0 132 + rdSymQ.res.cycles +
      cumStepsFrom 0 cumBytes.length + rdSymX.res.cycles = 6784 := by
    rw [dwSteps_total, cumBytes_length, cumSteps_total]; decide
  refine ⟨t, Steps.of_eq ((((hstP.trans hstL).trans hstQ).trans hstC).trans hstX) hsteps_eq hcycles_eq,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]; simp only [rdSymX.res, E.eval]; bv_omega
  · rw [ht, SymState.toState_getReg]; simp only [rdSymX.res, RegFile.get, E.eval, BinOp.eval, hs4_13]; rfl
  · refine rodataAt_of_words (fun k hk => ?_) (fun j hj => ?_)
    · rw [hmemX, hs4m _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hmemQ]
      exact hs2w k hk
    · rw [getByte_of_memEq hmemX]
      by_cases h1 : j < 624
      · have h := hs4A j (by rw [cumBytes_length]; omega)
        rw [hregQ .x12 (by decide), hs2_12, cumA_ok, getD_drop_take _ _ _ _ h1,
          show 0xfffb18 + 2 * 0 + j = 0xfffb18 + j by omega] at h
        exact h
      · have h := hs4B (j - 624) (by rw [cumBytes_length]; omega)
        rw [hregQ .x15 (by decide), hs2_15, cumB_ok, getD_drop,
          show 0xfffd88 + 2 * 0 + (j - 624) = 0xfffb18 + j by omega,
          show 1672 + (j - 624) = 1048 + j by omega] at h
        exact h
  · intro a ha
    rw [hmemX, hs4m a (by omega), hmemQ, hs2m a ha, hmemP]
  · have h12 : RegsPreserved [.x2, .x11, .x12, .x13, .x14, .x15, .x16] s s2 :=
      RegsPreserved.trans hregP hregL (by decide) (by decide)
    have h13 : RegsPreserved [.x2, .x11, .x12, .x13, .x14, .x15, .x16] s s3 :=
      RegsPreserved.trans h12 hregQ (by decide) (by decide)
    have h14 : RegsPreserved [.x2, .x11, .x12, .x13, .x14, .x15, .x16] s s4 :=
      RegsPreserved.trans h13 hregC (by decide) (by decide)
    exact RegsPreserved.trans h14 hregX (by decide) (by decide)

/-- The entry `jal ra, rodec`, the decoder, and its tail `j callee` (`6786` steps and cycles). -/
theorem rd_call {image : Image} {R : Word} (hcode : CodeAt image R rodecCode)
    (s : MachineState) (offC offT : BitVec 21)
    (hfC : fetch image s = some (.base (.JAL .x1 offC)))
    (hR : s.pc + signExtend21 offC = R)
    (hfT : ∀ t : MachineState, t.pc = R + 124#64 → fetch image t = some (.base (.JAL .x0 offT)))
    (hsp : s.getReg .x2 = 0xfffd30#64) (hleb : LebAt s) :
    ∃ t, Steps image s 6786 6786 t ∧ t.pc = R + 124#64 + signExtend21 offT ∧
      t.getReg .x1 = s.pc + 4#64 ∧ t.getReg .x2 = DATA_BASE ∧ RodataAt t ∧
      (∀ a : Word, a.toNat < 0xfff700 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x1, .x2, .x11, .x12, .x13, .x14, .x15, .x16] s t := by
  have h1 := Steps.of_jal_ra hfC
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 offC) with hs1
  have hs1r : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_1 : s1.getReg .x1 = s.pc + 4#64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨s2, h2, hs2pc, hs2sp, hro, hmem, hreg⟩ := rd_run hcode s1 hR
    (by rw [hs1r .x2 (by decide), hsp]) (hleb.of_getMem_eq fun a _ => hs1m a)
  have h3 := Steps.of_j (hfT s2 hs2pc)
  refine ⟨s2.setPC (s2.pc + signExtend21 offT), Steps.of_eq ((h1.trans h2).trans h3) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show s2.pc + signExtend21 offT = _; rw [hs2pc]
  · rw [MachineState.getReg_setPC, hreg .x1 (by decide), hs1_1]
  · rw [MachineState.getReg_setPC, hs2sp]
  · exact hro.of_getMem_eq fun a _ => MachineState.getMem_setPC
  · intro a ha; rw [MachineState.getMem_setPC, hmem a ha, hs1m]
  · intro r hr
    rw [MachineState.getReg_setPC, hreg r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto)),
      hs1r r (fun h => hr (by rw [h]; simp))]

/-! ### The decoder in the sign image (`0x3520`, tail at `0x359c` -> `0x1828`) -/

theorem codeAt_SG_rodec : CodeAt signImage 0x3520#64 rodecCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2376).take 31 = rodecCode := by decide +kernel
  exact h ▸ List.take_prefix 31 (signImage.code.drop 2376)

/-- `j build_l3_heap` (`0x1828`). -/
theorem codeAt_SG_rodecTail : CodeAt signImage 0x359c#64 [0xa8cfe06f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2407).take 1 = [0xa8cfe06f#32] := by decide +kernel
  exact h ▸ List.take_prefix 1 (signImage.code.drop 2407)

/-! ### The decoder in the verify image (`0x2918`, tail at `0x2994` -> `0x1ccc`) -/

theorem codeAt_VF_rodec : CodeAt verifyImage 0x2918#64 rodecCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1606).take 31 = rodecCode := by decide +kernel
  exact h ▸ List.take_prefix 31 (verifyImage.code.drop 1606)

/-- `j unpack_sig` (`0x1ccc`). -/
theorem codeAt_VF_rodecTail : CodeAt verifyImage 0x2994#64 [0xb38ff06f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1637).take 1 = [0xb38ff06f#32] := by decide +kernel
  exact h ▸ List.take_prefix 1 (verifyImage.code.drop 1637)

end ShrincsGolfCandidate.M167_2832.Machine.Rodec
