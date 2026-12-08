import ShrincsGolfCandidate.M167_2832.Machine.Rodata
import ShrincsGolfCandidate.M167_2832.Machine.MemPreds

/-! The RV64 initialization reconstructs the static data before the signing
and verification routines begin. The first part encodes dwords with 7-bit
groups and backreferences. The remaining bytes encode pairs of increments into three cumulative tables. The machine and table proofs cover the exact image. -/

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

def offsets : List Nat := [
  0, 13, 15, 16, 17, 18, 20, 23, 26, 31, 41, 49, 59, 62, 63, 64, 66,
  67, 68, 69, 70, 71, 72, 73, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86,
  88, 89, 90, 91, 93, 96, 100, 105, 115, 123, 133, 136, 137, 138, 140, 141, 143,
  144, 145, 146, 147, 148, 152, 153, 154, 155, 156, 157, 158, 160, 162, 171, 172, 178,
  187, 189, 194, 197, 200, 207, 215, 223, 224, 234, 239, 240, 241, 250, 255, 256, 257,
  266, 268, 269, 270, 271, 272, 273, 274, 284, 286, 287, 288, 297, 299, 300, 301, 306,
  307, 308, 309, 310, 311, 312, 313, 314, 324, 330, 331, 332, 333, 337, 338, 339, 340,
  341, 342, 345, 348, 349, 350, 351, 353, 354, 356, 357, 358, 360
]

def refRows : List (Option Nat) := [
  none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none,
  some 1, none, none, none, some 5, some 6, none, some 8, some 9, some 10, some 11, some 12, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, some 21, some 22, none, some 24, some 25, some 26, some 27, some 28, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some 80, none, none, none, some 84, some 112, none, none, none, none, none,
  none, none, none, some 39, some 55, none, none, some 125, none, some 126, none, none
]

abbrev payload := lebBytes

def offset (i : Nat) : Nat := offsets.getD i 0
def refRow (i : Nat) : Option Nat := refRows.getD i none
def payloadByte (i : Nat) : Byte := payload.getD i 0#8
def signedByte (i : Nat) : Word := (payloadByte i).signExtend 64

def tagValue (b : Byte) : Word := b.signExtend 64 &&& 127#64
def isReference (b : Byte) : Bool := !BitVec.ult (tagValue b) 95#64
def refExtra (b : Byte) : Nat := if BitVec.slt (b.signExtend 64) 0#64 then 0 else 1
def referenceDistance (b : Byte) : Word :=
  if BitVec.slt (b.signExtend 64) 0#64 then b.signExtend 64 else b.signExtend 64 - 192#64

def reconstruct (a : Word) (i : Nat) : Nat → Word
  | 0 => a
  | n + 1 => reconstruct (a * 95#64 + tagValue (payloadByte i)) (i+1) n

abbrev LiteralOk (d : Nat) : Prop :=
  (∀ j ∈ List.range' (offset d) (offset (d+1) - offset d), isReference (payloadByte j) = false) ∧
  (∀ j ∈ List.range' (offset d) (offset (d+1) - offset d - 1), BitVec.slt (signedByte j) 0#64 = true) ∧
  BitVec.slt (signedByte (offset (d+1) - 1)) 0#64 = false ∧
  reconstruct 0#64 (offset d) (offset (d+1) - offset d) = rodataWord d

abbrev ReferenceOk (d k : Nat) : Prop :=
  k < d ∧ isReference (payloadByte (offset d)) = true ∧
  offset (d+1) = offset d + 1 ∧
  BitVec.ofNat 64 (0xfff700 + 8*d) +
      (referenceDistance (payloadByte (offset d)) <<< 3) =
    BitVec.ofNat 64 (0xfff700 + 8*k) ∧
  rodataWord k = rodataWord d

def RowDataOk (d : Nat) : Prop :=
  match refRow d with
  | some k => ReferenceOk d k
  | none => LiteralOk d

instance (d : Nat) : Decidable (RowDataOk d) := by
  unfold RowDataOk
  cases refRow d <;> infer_instance

abbrev RowOk (d : Nat) : Prop :=
  offset d < offset (d+1) ∧ offset (d+1) ≤ 360 ∧ RowDataOk d

theorem rows : ∀ d < 131, RowOk d := by decide +kernel

def rowSteps (d : Nat) : Nat :=
  match refRow d with
  | none => 4 + 7 * (offset (d+1) - offset d)
  | some _ => 13 + refExtra (payloadByte (offset d))

def rowCycles (d : Nat) : Nat :=
  match refRow d with
  | none => 4 + 10 * (offset (d+1) - offset d)
  | some _ => 13 + refExtra (payloadByte (offset d))

def stepsRemaining (n d : Nat) : Nat :=
  match n with
  | 0 => 0
  | n+1 => rowSteps d + stepsRemaining n (d+1)

def cyclesRemaining (n d : Nat) : Nat :=
  match n with
  | 0 => 0
  | n+1 => rowCycles d + cyclesRemaining n (d+1)

theorem head_steps : stepsRemaining 131 0 = 3090 := by decide +kernel
theorem head_cycles : cyclesRemaining 131 0 = 4104 := by decide +kernel

abbrev lebOff := offset

theorem lebBytes_length : lebBytes.length = 672 := by decide +kernel
theorem lebOff_last : lebOff 131 = 360 := by decide

def LebAt (s : MachineState) : Prop :=
  ∀ i < 672, s.getByte (BitVec.ofNat 64 (0xfffd60 + i)) = lebBytes.getD i 0#8

/-! ### Increment data facts -/

/-- One increment byte as the `inc` loop applies it to the running value: `0x80` clears it, a byte
`0 .. 127` is added. -/
def incStepB (acc : Word) (b : Byte) : Word :=
  (acc + b.signExtend 64) &&& (BitVec.sshiftRight (b.signExtend 64) 63 ^^^ 0xffffffffffffffff#64)

/-- The table bytes the `inc` loop writes for the increment bytes `l` from running value `acc`. -/
def incOutL (acc : Word) : List Byte → List Byte
  | [] => []
  | b :: l => (incStepB acc b).truncate 8 :: (incStepB acc b >>> 8).truncate 8 :: incOutL (incStepB acc b) l

theorem incStepB_reset (acc : Word) : incStepB acc 0x80#8 = 0#64 := by
  have h : (BitVec.sshiftRight ((0x80#8 : Byte).signExtend 64) 63 ^^^ 0xffffffffffffffff#64) = 0#64 := by
    decide
  unfold incStepB; rw [h]; exact BitVec.and_zero

/-! ### Memory helpers -/

theorem getByte_of_memEq {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (a : Word) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]

theorem LebAt.of_getMem_eq {s t : MachineState} (h : LebAt s)
    (heq : ∀ a : Word, 0xfffd60 ≤ a.toNat → t.getMem a = s.getMem a) : LebAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem LebAt.of_writeBytesAsWords (s : MachineState) :
    LebAt (s.writeBytesAsWords 0xfffd60#64 lebBytes) := by
  intro i hi
  have hlen := lebBytes_length
  have h := getByte_writeBytesAsWords_eq s 0xfffd60#64 lebBytes (by decide) (by rw [hlen]; decide) i (by omega)
  rw [show (0xfffd60#64 : Word) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfffd60 + i) from bv_ofNat_add _ _] at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem LebAt.writeBytesAsWords_below {s : MachineState} (h : LebAt s)
    (base : Word) (bs : List (BitVec 8)) (hb : base.toNat + bs.length ≤ 0xfffd60) :
    LebAt (s.writeBytesAsWords base bs) := by
  refine h.of_getMem_eq fun a ha => getMem_writeBytesAsWords_ne s base bs a fun k hk heq => ?_
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)] at h1; omega

theorem LebAt.setReg {s : MachineState} (h : LebAt s) (r : Reg) (v : Word) : LebAt (s.setReg r v) :=
  h.of_getMem_eq fun _ _ => MachineState.getMem_setReg

private theorem ofNat_ne {a b : Nat} (h : a ≠ b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro h'
  have h2 := congrArg BitVec.toNat h'
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at h2
  exact h h2

/-- `RodataAt` from the `131` decoded dwords and the `1248` rebuilt table bytes. -/
theorem rodataAt_of_words {t : MachineState}
    (h : ∀ k < 131, t.getMem (BitVec.ofNat 64 (0xfff700 + 8 * k)) = rodataWord k)
    (htail : ∀ j < 1248,
      t.getByte (BitVec.ofNat 64 (0xfffb18 + j)) = (rodataBytes.drop 1048).getD j 0#8) : RodataAt t := by
  intro i hi
  by_cases hlo : i < 1048
  · have hb : i % 8 < 8 := Nat.mod_lt _ (by decide)
    have h1 := getByte_aligned_eq t DATA_BASE (by rw [DATA_BASE_toNat]; decide) (i / 8) (i % 8) hb
      (by rw [DATA_BASE_toNat]; unfold RODATA_LO; omega)
    have haddr : BitVec.ofNat 64 (DATA_BASE.toNat + (8 * (i / 8) + i % 8)) = DATA_BASE + BitVec.ofNat 64 i := by
      rw [DATA_BASE_toNat, show 8 * (i / 8) + i % 8 = i by omega]
      exact (bv_ofNat_add _ _).symm
    have hw : DATA_BASE + BitVec.ofNat 64 (8 * (i / 8)) = BitVec.ofNat 64 (0xfff700 + 8 * (i / 8)) :=
      bv_ofNat_add _ _
    rw [haddr, hw, h (i / 8) (by omega)] at h1
    rw [h1]
    unfold rodataWord
    rw [extractByte_bytesToWordLE _ _ hb, List.getElem?_take_of_lt hb, List.getElem?_drop,
      List.getD_eq_getElem?_getD, show 8 * (i / 8) + i % 8 = i by omega]
    rfl
  · have h1 := htail (i - 1048) (by omega)
    rw [show 0xfffb18 + (i - 1048) = 0xfff700 + i by omega, List.getD_eq_getElem?_getD,
      List.getElem?_drop, show 1048 + (i - 1048) = i by omega] at h1
    rw [show DATA_BASE + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfff700 + i) from bv_ofNat_add _ _, h1,
      List.getD_eq_getElem?_getD]

/-! ### `lb` and `sh` from a register base -/

theorem Steps.of_lb {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LB rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LB rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .b rd rs1 (signExtend12 off)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  exact Steps.step hf hs (Steps.refl _)

private theorem replaceHalfword_as_bytes (word value : Word) (pos : Nat) (hpos : pos < 4) :
    replaceHalfword word pos (value.truncate 16) =
      replaceByte (replaceByte word (2 * pos) (value.truncate 8))
        (2 * pos + 1) ((value >>> 8).truncate 8) := by
  interval_cases pos <;>
    apply BitVec.eq_of_getLsbD_eq <;>
    intro i hi <;>
    rw [replaceByte_getLsbD _ _ _ (by decide) i hi,
      replaceByte_getLsbD _ _ _ (by decide) i hi] <;>
    interval_cases i <;>
    simp [replaceHalfword, BitVec.truncate_eq_setWidth]

/-- An aligned halfword store changes exactly the same memory as its two little-endian byte stores. -/
private theorem sh_step {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    {A : Nat} {v : Word}
    (hf : fetch image s = some (.base (.SH rs1 rs2 off)))
    (hA : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 A)
    (hlt : A + 2 ≤ 0x1000000) (halign : A % 2 = 0) (hv : s.getReg rs2 = v) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = s.pc + 4#64 ∧ (∀ r, t.getReg r = s.getReg r) ∧
      t.getByte (BitVec.ofNat 64 A) = v.truncate 8 ∧
      t.getByte (BitVec.ofNat 64 (A + 1)) = (v >>> 8).truncate 8 ∧
      (∀ a, a ≠ BitVec.ofNat 64 A → a ≠ BitVec.ofNat 64 (A + 1) →
        t.getByte a = s.getByte a) ∧
      (∀ wa : Word, wa ≠ alignToDword (BitVec.ofNat 64 A) → t.getMem wa = s.getMem wa) := by
  let a : Word := BitVec.ofNat 64 A
  let b : Word := BitVec.ofNat 64 (A + 1)
  have ha : a.toNat = A := bv_ofNat_toNat_of_lt (by omega)
  have hb : b.toNat = A + 1 := bv_ofNat_toNat_of_lt (by omega)
  have hbase : alignToDword b = alignToDword a := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, alignToDword_toNat, ha, hb]
    omega
  have hbo : byteOffset b = byteOffset a + 1 := by
    rw [byteOffset_eq, byteOffset_eq, ha, hb]
    omega
  have hboEven : 2 * (byteOffset a / 2) = byteOffset a := by
    rw [byteOffset_eq, ha]
    omega
  have hpos : byteOffset a / 2 < 4 := by have := byteOffset_lt_8 a; omega
  have hab : a ≠ b := by intro h; rw [h, hb] at ha; omega
  have valid : accessValid (BitVec.ofNat 64 A) 2 = true :=
    accessValid_of_nat a 2 (by rw [ha]; exact hlt) (by rw [ha]; exact halign)
  let t := (s.setHalfword a (v.truncate 16)).setPC (s.pc + 4#64)
  have hs : ordinaryStep s (.base (.SH rs1 rs2 off)) = some t := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, valid, execInstrBr, t, a, hA, hv]
  have heq : ∀ x, t.getMem x =
      ((s.setByte a (v.truncate 8)).setByte b ((v >>> 8).truncate 8)).getMem x := by
    intro x
    simp only [t, MachineState.getMem_setPC, MachineState.setHalfword, MachineState.setByte]
    rw [hbase, MachineState.getMem_setMem_eq,
      replaceHalfword_as_bytes _ _ _ hpos, hboEven, hbo]
    by_cases hx : x = alignToDword a
    · rw [hx, MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne hx, MachineState.getMem_setMem_ne hx,
        MachineState.getMem_setMem_ne hx]
  refine ⟨t, Steps.step hf hs (Steps.refl _), rfl, fun r => ?_, ?_, ?_, ?_, ?_⟩
  · rw [show t = (s.setHalfword a (v.truncate 16)).setPC (s.pc + 4#64) from rfl,
      MachineState.getReg_setPC]
    cases r <;> rfl
  · rw [getByte_of_memEq heq, getByte_setByte_ne _ _ _ _ hab, getByte_setByte_eq]
  · rw [getByte_of_memEq heq, getByte_setByte_eq]
  · intro x h0 h1
    rw [getByte_of_memEq heq, getByte_setByte_ne _ _ _ _ h1, getByte_setByte_ne _ _ _ _ h0]
  · intro x h
    rw [heq, getMem_setByte_ne _ _ _ _ (by rwa [hbase]), getMem_setByte_ne _ _ _ _ h]

/-! ### The decoder words and their blocks -/

def rodecCode (exitWord : BitVec 32) : List (BitVec 32) := [
  0x9a010593#32, 0xdb810693#32, 0x05f00993#32, 0x00000613#32, 0x00010703#32, 0x00110113#32, 0x07f77793#32,
  0x0537fa63#32, 0x03360633#32, 0x00f60633#32, 0xfe0744e3#32, 0x00c5b023#32, 0x00858593#32, 0xfcd5ece3#32,
  0x27058613#32, 0x00014703#32, 0x00110113#32, 0x00777793#32, 0x00375713#32, 0x00f888b3#32, 0x00e80833#32,
  0x01159023#32, 0x27059823#32, 0x7ff87813#32, 0x00258593#32, 0xfcc5ece3#32, 0x97858113#32, exitWord,
  0x00074463#32, 0xf4070713#32, 0x00371713#32, 0x00e58733#32, 0x00073603#32, 0xfa9ff06f#32
]

private def rdBlkP : List (BitVec 32) := ((rodecCode 0#32).drop 0).take 3
private def rdBlkD : List (BitVec 32) := ((rodecCode 0#32).drop 3).take 1
private def rdBlkT : List (BitVec 32) := ((rodecCode 0#32).drop 11).take 3
private def rdBlkX : List (BitVec 32) := ((rodecCode 0#32).drop 26).take 1

shrincs_block rdSymP := symRun {} rdBlkP 0x1000#64 4
shrincs_block rdSymD := symRun {} rdBlkD 0x1000#64 2
shrincs_block rdSymT := symRun {} rdBlkT 0x1000#64 4
shrincs_block rdSymX := symRun {} rdBlkX 0x1000#64 3

private theorem rdIndepP : allPcIndep rdBlkP = true := rfl
private theorem rdIndepD : allPcIndep rdBlkD = true := rfl
private theorem rdIndepT : allPcIndep rdBlkT = true := rfl
private theorem rdIndepX : allPcIndep rdBlkX = true := rfl
private theorem rdPresP : regFilePreserved [.x11, .x13, .x19] rdSymP.res.st.regs = true := rfl
private theorem rdPresD : regFilePreserved [.x12] rdSymD.res.st.regs = true := rfl
private theorem rdPresT : regFilePreserved [.x11] rdSymT.res.st.regs = true := rfl
private theorem rdPresX : regFilePreserved [.x2] rdSymX.res.st.regs = true := rfl
private theorem rdMemNilP : rdSymP.res.st.mem = [] := rfl
private theorem rdMemNilD : rdSymD.res.st.mem = [] := rfl
private theorem rdMemNilX : rdSymX.res.st.mem = [] := rfl

/-! ### Stage 1: the dword stream -/

private theorem atWord {image : Image} {R : Word} {s : MachineState}
    {i : Nat} {word : BitVec 32} {instruction : Instruction}
    {exitWord : BitVec 32} (hcode : CodeAt image R (rodecCode exitWord))
    (hw : (rodecCode exitWord)[i]? = some word) (hi : decodeInstruction word = some instruction)
    (hp : s.pc = R + BitVec.ofNat 64 (4 * i)) : fetch image s = some instruction :=
  (CodeAt.fetch_at hcode i word hw s hp).trans hi

private theorem loadByte {image : Image} {s : MachineState}
    (src : Nat) (b : Byte)
    (hf : fetch image s = some (.base (.LB .x14 .x2 0#12)))
    (hsp : s.getReg .x2 = BitVec.ofNat 64 src)
    (hb : s.getByte (BitVec.ofNat 64 src) = b)
    (hsrc : src < MEMORY_BYTES) :
    Steps image s 1 1 ((s.setReg .x14 (b.signExtend 64)).setPC (s.pc + 4#64)) := by
  have haddr : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 src := by
    rw [hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg .x2 + signExtend12 0#12) 1 = true := by
    rw [haddr]
    apply accessValid_of_nat _ 1
    · rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hsrc; omega)]; omega
    · exact Nat.mod_one _
  have h := Steps.of_lb hf hv
  rwa [haddr, hb] at h

private def markerCode := ((rodecCode 0#32).drop 5).take 3
shrincs_block markerSym := symRun {} markerCode 0x1000#64 4

theorem readHead {image : Image} {R : Word} {exitWord : BitVec 32} (hcode : CodeAt image R (rodecCode exitWord))
    (s : MachineState) (src : Nat) (b : Byte) (hrad : s.getReg .x19 = 95#64)
    (hpc : s.pc = R + 16#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 src)
    (hb : s.getByte (BitVec.ofNat 64 src) = b) (hsrc : src < MEMORY_BYTES) :
    ∃ t, Steps image s 4 4 t ∧
      t.pc = (if isReference b = true then R + 112#64 else R + 32#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (src+1) ∧
      t.getReg .x14 = b.signExtend 64 ∧ t.getReg .x15 = tagValue b ∧
      RegsPreserved [.x2,.x14,.x15] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hf : fetch image s = some (.base (.LB .x14 .x2 0#12)) :=
    atWord hcode (i := 4) (word := 0x00010703#32) rfl rfl hpc
  have hs := loadByte src b hf hsp hb hsrc
  set u := (s.setReg .x14 (b.signExtend 64)).setPC (s.pc + 4#64) with hu
  have hupc : u.pc = R + 20#64 := by
    change s.pc + 4#64 = _
    rw [hpc, BitVec.add_assoc]; rfl
  have hu14 : u.getReg .x14 = b.signExtend 64 := by
    rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have hu2 : u.getReg .x2 = BitVec.ofNat 64 src := by
    rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hsp]
  have hu19 : u.getReg .x19 = 95#64 := by
    rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hrad]
  have hv := symRun_reloc markerSym (show allPcIndep markerCode = true from rfl)
    (CodeAt.sub hcode 5 3 (by change _ ≤ 34; decide)) u hupc (by simp [Result.obligs, markerSym.res, Oblig.all])
  set t := markerSym.res.st.toState u
    (markerSym.res.pc.eval u + ((R + BitVec.ofNat 64 (4 * 5)) - 0x1000#64)) with ht
  have hreg : RegsPreserved [.x2,.x15] u t :=
    SymState.regsPreserved (show regFilePreserved [.x2,.x15] markerSym.res.st.regs = true from rfl) u _
  refine ⟨t, Steps.of_eq (hs.trans hv) rfl rfl, ?_, ?_, (hreg .x14 (by decide)).trans hu14, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [markerSym.res, E.eval, CmpOp.eval, BinOp.eval, hu14, hu19, tagValue, isReference]
    split <;> rename_i h <;> simp [h] <;> bv_omega
  · rw [ht, SymState.toState_getReg]
    simp only [markerSym.res, RegFile.get, E.eval, BinOp.eval, hu2, bv_ofNat_add]
  · rw [ht, SymState.toState_getReg]
    simp only [markerSym.res, RegFile.get, E.eval, BinOp.eval, hu14, tagValue]
  · intro r hr
    have h14 : .x14 ≠ r := fun e => hr (by simp [← e])
    rw [hreg _ (by simp_all), hu, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ h14]
  · intro a
    rw [SymState.memEq_of_nil (show markerSym.res.st.mem = [] from rfl) u _ a,
      hu, MachineState.getMem_setPC, MachineState.getMem_setReg]

private def literalCode := ((rodecCode 0#32).drop 8).take 3
shrincs_block literalSym := symRun {} literalCode 0x1000#64 4

theorem literalStep {image : Image} {R : Word} {exitWord : BitVec 32} (hcode : CodeAt image R (rodecCode exitWord))
    (s : MachineState) (b : Byte)
    (hpc : s.pc = R + 32#64) (hb : s.getReg .x14 = b.signExtend 64)
    (htag : s.getReg .x15 = tagValue b) (hrad : s.getReg .x19 = 95#64) :
    ∃ t, Steps image s 3 6 t ∧
      t.pc = (if BitVec.slt (b.signExtend 64) 0#64 = true then R + 16#64 else R + 44#64) ∧
      t.getReg .x12 = s.getReg .x12 * 95#64 + tagValue b ∧
      RegsPreserved [.x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hs := symRun_reloc literalSym (show allPcIndep literalCode = true from rfl)
    (CodeAt.sub hcode 8 3 (by change _ ≤ 34; decide)) s hpc (by simp [Result.obligs, literalSym.res, Oblig.all])
  set t := literalSym.res.st.toState s
    (literalSym.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 8)) - 0x1000#64)) with ht
  refine ⟨t, Steps.of_eq hs rfl rfl, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [literalSym.res, E.eval, CmpOp.eval, hb]
    by_cases h : BitVec.slt (b.signExtend 64) 0#64 = true <;> simp [h] <;> bv_omega
  · rw [ht, SymState.toState_getReg]
    simp only [literalSym.res, RegFile.get, E.eval, BinOp.eval, htag, hrad]
  · exact SymState.regsPreserved
      (show regFilePreserved [.x12] literalSym.res.st.regs = true from rfl) s _
  · exact SymState.memEq_of_nil (show literalSym.res.st.mem = [] from rfl) s _

private def lookupAddressCode := ((rodecCode 0#32).drop 30).take 2
shrincs_block lookupAddressSym := symRun {} lookupAddressCode 0x1000#64 3

private theorem loadDword {image : Image} {s : MachineState} {value : Word} {addr : Nat}
    (hf : fetch image s = some (.base (.LD .x12 .x14 0#12)))
    (ha : s.getReg .x14 = BitVec.ofNat 64 addr)
    (hm : s.getMem (BitVec.ofNat 64 addr) = value)
    (hf8 : addr + 8 ≤ MEMORY_BYTES) (halign : addr % 8 = 0) :
    Steps image s 1 1 ((s.setReg .x12 value).setPC (s.pc + 4#64)) := by
  have valid : accessValid (BitVec.ofNat 64 addr) 8 = true := by
    apply accessValid_of_nat addr 8
    · change (BitVec.ofNat 64 addr).toNat + 8 ≤ MEMORY_BYTES
      rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hf8; omega)]
      exact hf8
    · change (BitVec.ofNat 64 addr).toNat % 8 = 0
      rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hf8; omega)]
      exact halign
  apply Steps.step hf _ (Steps.refl _)
  rw [classify_sound (m := .load .d .x12 .x14 0#64) rfl]
  simp [Micro.exec, LoadKind.width, LoadKind.read, ha, valid, hm]

private def refBranchCode := ((rodecCode 0#32).drop 28).take 1
shrincs_block refBranchSym := symRun {} refBranchCode 0x1000#64 2

private def refAdjustCode := ((rodecCode 0#32).drop 29).take 1
shrincs_block refAdjustSym := symRun {} refAdjustCode 0x1000#64 2

private theorem chooseReference {image : Image} {R : Word} {exitWord : BitVec 32}
    (hcode : CodeAt image R (rodecCode exitWord)) (s : MachineState) (tag : Byte)
    (hpc : s.pc = R + 112#64) (h14 : s.getReg .x14 = tag.signExtend 64) :
    ∃ t, Steps image s (1+refExtra tag) (1+refExtra tag) t ∧ t.pc = R + 120#64 ∧
      t.getReg .x14 = referenceDistance tag ∧ RegsPreserved [.x14] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hs := symRun_reloc refBranchSym (show allPcIndep refBranchCode = true from rfl)
    (CodeAt.sub hcode 28 1 (by change _ ≤ 34; decide)) s hpc (by simp [Result.obligs, refBranchSym.res, Oblig.all])
  set u := refBranchSym.res.st.toState s
    (refBranchSym.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 28)) - 0x1000#64)) with hu
  have hregU : RegsPreserved [] s u := SymState.regsPreserved
    (show regFilePreserved [] refBranchSym.res.st.regs = true from rfl) s _
  have hmemU := SymState.memEq_of_nil (show refBranchSym.res.st.mem = [] from rfl) s
    (refBranchSym.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 28)) - 0x1000#64))
  have hupc : u.pc = (if BitVec.slt (tag.signExtend 64) 0#64 then R + 120#64 else R + 116#64) := by
    rw [hu, SymState.toState_pc]
    simp only [refBranchSym.res, E.eval, CmpOp.eval, h14]
    split <;> rename_i h <;> simp [h] <;> bv_omega
  by_cases h : BitVec.slt (tag.signExtend 64) 0#64 = true
  · exact ⟨u, Steps.of_eq hs (by simp [refExtra,h,refBranchSym.res]) (by simp [refExtra,h,refBranchSym.res]),
      by simpa [h] using hupc, by simpa [referenceDistance,h] using (hregU .x14 (by decide)).trans h14,
      fun r _ => hregU r (by simp), hmemU⟩
  · have ha := symRun_reloc refAdjustSym (show allPcIndep refAdjustCode = true from rfl)
      (CodeAt.sub hcode 29 1 (by change _ ≤ 34; decide)) u (by simpa [h] using hupc)
      (by simp [Result.obligs, refAdjustSym.res, Oblig.all])
    set t := refAdjustSym.res.st.toState u
      (refAdjustSym.res.pc.eval u + ((R + BitVec.ofNat 64 (4*29)) - 0x1000#64)) with ht
    have hregT : RegsPreserved [.x14] u t := SymState.regsPreserved
      (show regFilePreserved [.x14] refAdjustSym.res.st.regs = true from rfl) u _
    refine ⟨t, Steps.of_eq (hs.trans ha)
      (by simp [refExtra,h,refBranchSym.res,refAdjustSym.res])
      (by simp [refExtra,h,refBranchSym.res,refAdjustSym.res]), ?_, ?_, ?_, ?_⟩
    · rw [ht, SymState.toState_pc]
      simp only [refAdjustSym.res, E.eval]
      bv_omega
    · rw [ht, SymState.toState_getReg]
      simp only [refAdjustSym.res, RegFile.get, E.eval, BinOp.eval, hregU .x14 (by decide), h14,
        referenceDistance, if_neg h]
      bv_omega
    · intro r hr
      exact (hregT r hr).trans (hregU r (by simp))
    · intro a
      rw [SymState.memEq_of_nil (show refAdjustSym.res.st.mem = [] from rfl) u _ a, hmemU]

private theorem fetchReference {image : Image} {R : Word} {exitWord : BitVec 32}
    (hcode : CodeAt image R (rodecCode exitWord)) (s : MachineState) (dist : Word) (addr : Nat) (value : Word)
    (hpc : s.pc = R + 120#64) (hb : s.getReg .x14 = dist)
    (ha : s.getReg .x11 + (dist <<< 3) = BitVec.ofNat 64 addr)
    (hm : s.getMem (BitVec.ofNat 64 addr) = value)
    (hf8 : addr + 8 ≤ MEMORY_BYTES) (halign : addr % 8 = 0) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = R + 44#64 ∧ t.getReg .x12 = value ∧
      RegsPreserved [.x12,.x14] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hs := symRun_reloc lookupAddressSym (show allPcIndep lookupAddressCode = true from rfl)
    (CodeAt.sub hcode 30 2 (by change _ ≤ 34; decide)) s hpc
    (by simp [Result.obligs, lookupAddressSym.res, Oblig.all])
  set v := lookupAddressSym.res.st.toState s
    (lookupAddressSym.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 30)) - 0x1000#64)) with hv
  have hvpc : v.pc = R + 128#64 := by
    rw [hv, SymState.toState_pc]; simp only [lookupAddressSym.res, E.eval]; bv_omega
  have hv14 : v.getReg .x14 = BitVec.ofNat 64 addr := by
    rw [hv, SymState.toState_getReg]
    simpa [lookupAddressSym.res, RegFile.get, E.eval, BinOp.eval, hb] using ha
  have hregV : RegsPreserved [.x14] s v := SymState.regsPreserved
    (show regFilePreserved [.x14] lookupAddressSym.res.st.regs = true from rfl) s _
  have hmemV := SymState.memEq_of_nil (show lookupAddressSym.res.st.mem = [] from rfl) s
    (lookupAddressSym.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 30)) - 0x1000#64))
  have hl : fetch image v = some (.base (.LD .x12 .x14 0#12)) :=
    atWord hcode (i := 32) (word := 0x00073603#32) rfl rfl hvpc
  have hld := loadDword hl hv14 (by rw [hmemV, hm]) hf8 halign
  set w := (v.setReg .x12 value).setPC (v.pc + 4#64) with hw
  have hwpc : w.pc = R + 132#64 := by
    change v.pc + 4#64 = _
    rw [hvpc, BitVec.add_assoc]; rfl
  have hj : fetch image w = some (.base (.JAL .x0 (BitVec.ofInt 21 (-88)))) :=
    atWord hcode (i := 33) (word := 0xfa9ff06f#32) rfl rfl hwpc
  have hstep := Steps.of_j hj
  set t := w.setPC (w.pc + signExtend21 (BitVec.ofInt 21 (-88))) with ht
  refine ⟨t, Steps.of_eq ((hs.trans hld).trans hstep) rfl rfl, ?_, ?_, ?_, ?_⟩
  · change w.pc + signExtend21 (BitVec.ofInt 21 (-88)) = _
    rw [hwpc, BitVec.add_assoc]; rfl
  · rw [ht, hw, MachineState.getReg_setPC, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  · intro r hr
    have h12ne : .x12 ≠ r := fun e => hr (by simp [← e])
    rw [ht, hw, MachineState.getReg_setPC, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ h12ne, hregV _ (by simp_all)]
  · intro a
    rw [ht, hw, MachineState.getMem_setPC, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemV]

abbrev streamBase : Nat := 0xfffd60

private theorem readLiteralByte {image : Image} {R : Word} {exitWord : BitVec 32} (hcode : CodeAt image R (rodecCode exitWord))
    (s : MachineState) (j : Nat) (hj : j < 360)
    (hpc : s.pc = R + 16#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (streamBase+j))
    (hb : s.getByte (BitVec.ofNat 64 (streamBase+j)) = payloadByte j)
    (hne : isReference (payloadByte j) = false) (hrad : s.getReg .x19 = 95#64) :
    ∃ t, Steps image s 7 10 t ∧
      t.pc = (if BitVec.slt (signedByte j) 0#64 = true then R + 16#64 else R + 44#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (streamBase+(j+1)) ∧
      t.getReg .x12 = s.getReg .x12 * 95#64 + tagValue (payloadByte j) ∧
      RegsPreserved [.x2,.x12,.x14,.x15] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u, hu, hupc, hu2, hu14, hutag, huR, hum⟩ :=
    readHead hcode s (streamBase+j) (payloadByte j) hrad hpc hsp hb (by unfold streamBase MEMORY_BYTES; omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hupc
  obtain ⟨t, ht, htpc, ht12, htR, htm⟩ := literalStep hcode u (payloadByte j) hupc hu14 hutag ((huR .x19 (by decide)).trans hrad)
  rw [huR .x12 (by decide)] at ht12
  refine ⟨t, hu.trans ht, htpc, ?_, ht12, ?_, fun a => (htm a).trans (hum a)⟩
  · rw [htR .x2 (by decide), hu2, Nat.add_assoc]
  · exact RegsPreserved.trans (c := [.x2,.x12,.x14,.x15]) huR htR (by decide) (by decide)

private theorem readLiteral {image : Image} {R : Word} {exitWord : BitVec 32} (hcode : CodeAt image R (rodecCode exitWord))
    (e : Nat) (he : e ≤ 360) (hlast : BitVec.slt (signedByte (e-1)) 0#64 = false) :
    ∀ n j (s : MachineState), j+n+1 = e →
      (∀ k, j ≤ k → k < e → isReference (payloadByte k) = false) →
      (∀ k, j ≤ k → k+1 < e → BitVec.slt (signedByte k) 0#64 = true) →
      s.pc = R + 16#64 → s.getReg .x2 = BitVec.ofNat 64 (streamBase+j) →
      s.getReg .x19 = 95#64 →
      (∀ i, j ≤ i → i < e → s.getByte (BitVec.ofNat 64 (streamBase+i)) = payloadByte i) →
      ∃ t, Steps image s (7*(n+1)) (10*(n+1)) t ∧ t.pc = R + 44#64 ∧
        t.getReg .x2 = BitVec.ofNat 64 (streamBase+e) ∧
        t.getReg .x12 = reconstruct (s.getReg .x12) j (n+1) ∧
        RegsPreserved [.x2,.x12,.x14,.x15] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro n
  induction n with
  | zero =>
    intro j s hj hn _ hpc hsp hrad hm
    obtain ⟨t, hst, htpc, ht2, ht12, htR, htm⟩ :=
      readLiteralByte hcode s j (by omega) hpc hsp (hm j le_rfl (by omega)) (hn j le_rfl (by omega)) hrad
    have hl : BitVec.slt (signedByte j) 0#64 = false := by
      rw [show j = e-1 by omega]; exact hlast
    exact ⟨t, hst, by rw [htpc, hl]; rfl, by rw [ht2, show j+1 = e by omega], ht12, htR, htm⟩
  | succ n ih =>
    intro j s hj hn hmsb hpc hsp hrad hm
    obtain ⟨u, hu, hupc, hu2, hu12, huR, hum⟩ :=
      readLiteralByte hcode s j (by omega) hpc hsp (hm j le_rfl (by omega)) (hn j le_rfl (by omega)) hrad
    have hup : u.pc = R + 16#64 := by rw [hupc, hmsb j le_rfl (by omega)]; rfl
    obtain ⟨t, ht, htpc, ht2, ht12, htR, htm⟩ := ih (j+1) u (by omega)
      (fun k h1 h2 => hn k (by omega) h2) (fun k h1 h2 => hmsb k (by omega) h2) hup hu2 ((huR .x19 (by decide)).trans hrad)
      (fun k h1 h2 => by rw [getByte_of_memEq hum]; exact hm k (by omega) h2)
    refine ⟨t, Steps.of_eq (hu.trans ht) (by omega) (by omega), htpc, ht2, ?_,
      huR.trans htR (fun _ h => h) (fun _ h => h), fun a => (htm a).trans (hum a)⟩
    rw [ht12, hu12]; rfl

theorem dwordValue {image : Image} {R : Word} {exitWord : BitVec 32} (hcode : CodeAt image R (rodecCode exitWord))
    (d : Nat) (hd : d < 131) (s : MachineState) (hpc : s.pc = R + 16#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (streamBase + offset d))
    (hrad : s.getReg .x19 = 95#64)
    (hbase : s.getReg .x11 = BitVec.ofNat 64 (0xfff700 + 8*d))
    (hacc : s.getReg .x12 = 0#64)
    (hwords : ∀ k < d, s.getMem (BitVec.ofNat 64 (0xfff700 + 8*k)) = rodataWord k)
    (hbytes : ∀ i, offset d ≤ i → i < offset (d+1) →
      s.getByte (BitVec.ofNat 64 (streamBase+i)) = payloadByte i) :
    ∃ t, Steps image s (rowSteps d - 4) (rowCycles d - 4) t ∧
      t.pc = R + 44#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (streamBase + offset (d+1)) ∧
      t.getReg .x12 = rodataWord d ∧
      RegsPreserved [.x2,.x12,.x14,.x15] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨hlt, hle, hok⟩ := rows d hd
  unfold RowDataOk at hok
  cases hr : refRow d with
  | none =>
    rw [hr] at hok
    obtain ⟨hn, hc, hl, hv⟩ := hok
    obtain ⟨t, ht, htpc, ht2, ht12, htR, htm⟩ :=
      readLiteral hcode (offset (d+1)) hle hl (offset (d+1) - offset d - 1) (offset d) s (by omega)
        (fun k h1 h2 => hn k (List.mem_range'_1.mpr ⟨h1, by omega⟩))
        (fun k h1 h2 => hc k (List.mem_range'_1.mpr ⟨h1, by omega⟩)) hpc hsp hrad hbytes
    rw [hacc, show offset (d+1) - offset d - 1 + 1 = offset (d+1) - offset d by omega, hv] at ht12
    refine ⟨t, Steps.of_eq ht ?_ ?_, htpc, ht2, ht12, htR, htm⟩
    · simp [rowSteps, hr]; omega
    · simp [rowCycles, hr]; omega
  | some k =>
    rw [hr] at hok
    obtain ⟨hkd, hmark, hend, haddr, hvalue⟩ := hok
    let tag := payloadByte (offset d)
    obtain ⟨u, hu, hupc, hu2, hu14, _, huR, hum⟩ :=
      readHead hcode s (streamBase+offset d) tag hrad hpc hsp (hbytes (offset d) le_rfl hlt)
        (by unfold streamBase MEMORY_BYTES; omega)
    obtain ⟨v, hv, hvpc, hv14, hvR, hvm⟩ :=
      chooseReference hcode u tag (by simpa [tag,hmark] using hupc) hu14
    obtain ⟨t, ht, htpc, ht12, htR, htm⟩ :=
      fetchReference hcode v (referenceDistance tag) (0xfff700+8*k) (rodataWord k) hvpc hv14
        (by rw [hvR .x11 (by decide), huR .x11 (by decide), hbase]; exact haddr)
        (by rw [hvm, hum]; exact hwords k hkd) (by unfold MEMORY_BYTES; omega) (by omega)
    refine ⟨t, Steps.of_eq ((hu.trans hv).trans ht) ?_ ?_, htpc, ?_, ht12.trans hvalue,
      RegsPreserved.trans (c := [.x2,.x12,.x14,.x15])
        (RegsPreserved.trans (c := [.x2,.x14,.x15]) huR hvR (by decide) (by decide)) htR (by decide) (by decide),
      fun a => ((htm a).trans (hvm a)).trans (hum a)⟩
    · simp [rowSteps,hr,tag]; omega
    · simp [rowCycles,hr,tag]; omega
    · rw [htR .x2 (by decide), hvR .x2 (by decide), hu2, hend, Nat.add_assoc]

/-- One dword: `li a2, 0`, its bytes, then `[sd, addi, bltu]`. -/
private theorem rd_dword {image : Image} {R : Word} {exitWord : BitVec 32} (hcode : CodeAt image R (rodecCode exitWord))
    (d : Nat) (hd : d < 131) (s : MachineState) (hpc : s.pc = R + 12#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + lebOff d))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (0xfff700 + 8 * d))
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 0xfffb18) (hrad : s.getReg .x19 = 95#64)
    (hwords : ∀ k < d, s.getMem (BitVec.ofNat 64 (0xfff700+8*k)) = rodataWord k)
    (hbytes : ∀ i, lebOff d ≤ i → i < 360 →
      s.getByte (BitVec.ofNat 64 (0xfffd60 + i)) = lebBytes.getD i 0#8) :
    ∃ t, Steps image s (rowSteps d) (rowCycles d) t ∧
      t.pc = (if d + 1 < 131 then R + 12#64 else R + 56#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + lebOff (d + 1)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (0xfff700 + 8 * (d + 1)) ∧
      t.getMem (BitVec.ofNat 64 (0xfff700 + 8 * d)) = rodataWord d ∧
      (∀ a, a ≠ BitVec.ofNat 64 (0xfff700 + 8 * d) → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x11, .x12, .x14, .x15] s t := by
  obtain ⟨hlt, hle, _⟩ := rows d hd
  -- `li a2, 0`
  have hstD := symRun_reloc rdSymD rdIndepD (CodeAt.sub hcode 3 1 (by change _ ≤ 34; decide)) s
    (by rw [hpc]) (by simp [Result.obligs, rdSymD.res, Oblig.all])
  set s1 := rdSymD.res.st.toState s (rdSymD.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 3)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 16#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymD.res, E.eval]; bv_omega
  have hs1_12 : s1.getReg .x12 = 0#64 := by
    rw [hs1, SymState.toState_getReg]; simp [rdSymD.res, RegFile.get, E.eval]
  have hregD : RegsPreserved [.x12] s s1 := SymState.regsPreserved rdPresD s _
  have hmemD : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilD s _
  -- the bytes
  obtain ⟨s2, hstB, hs2pc, hs2_2, hs2_12, hregB, hmemB⟩ :=
    dwordValue hcode d hd s1 hs1pc (by rw [hregD .x2 (by decide), hsp])
      (by rw [hregD .x19 (by decide), hrad])
      (by rw [hregD .x11 (by decide), ha1]) hs1_12
      (fun k hk => by rw [hmemD]; exact hwords k hk)
      (fun i h1 h2 => by rw [getByte_of_memEq hmemD]; exact hbytes i h1 (by omega))
  have hfee : 4 ≤ rowSteps d := by unfold rowSteps; split <;> omega
  have hcost : 4 ≤ rowCycles d := by unfold rowCycles; split <;> omega
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (0xfff700 + 8 * d) := by
    rw [hregB .x11 (by decide), hregD .x11 (by decide), ha1]
  have hs2_13 : s2.getReg .x13 = BitVec.ofNat 64 0xfffb18 := by
    rw [hregB .x13 (by decide), hregD .x13 (by decide), ha3]
  -- `[sd a2, 0(a1); addi a1, a1, 8; bltu a1, a3, rodec_dw]`
  have hstT := symRun_reloc rdSymT rdIndepT (CodeAt.sub hcode 11 3 (by change _ ≤ 34; decide)) s2
    (by rw [hs2pc]) (by
      simp only [Result.obligs, rdSymT.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_11, BitVec.add_zero]
      apply accessValid_of_nat
      · rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega
      · rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  set t := rdSymT.res.st.toState s2 (rdSymT.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4 * 11)) - 0x1000#64)) with ht
  have hregT : RegsPreserved [.x11] s2 t := SymState.regsPreserved rdPresT s2 _
  have ht11 : t.getReg .x11 = BitVec.ofNat 64 (0xfff700 + 8 * (d + 1)) := by
    rw [ht, SymState.toState_getReg]
    simp only [rdSymT.res, RegFile.get, E.eval, BinOp.eval, hs2_11, bv_ofNat_add]
    congr 1
  have ht2 : t.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + lebOff (d + 1)) := by
    rw [hregT .x2 (by decide), hs2_2]
  refine ⟨t, Steps.of_eq ((hstD.trans hstB).trans hstT) (by simp [rdSymD.res, rdSymT.res]; omega)
    (by simp [rdSymD.res, rdSymT.res]; omega), ?_, ht2, ht11, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [rdSymT.res, E.eval, CmpOp.eval, BinOp.eval, hs2_11, hs2_13, bv_ofNat_add]
    have hult : BitVec.ult (BitVec.ofNat 64 (0xfff700 + 8 * d + 8)) (BitVec.ofNat 64 0xfffb18) =
        decide (d + 1 < 131) := by
      unfold BitVec.ult
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
    by_cases hc : d + 1 < 131
    · simp only [hult, hc, decide_true, ↓reduceIte]; bv_omega
    · simp only [hult, hc, decide_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
  · rw [ht, SymState.toState_getMem]
    simp only [rdSymT.res, memEval, Addr.eval, E.eval, hs2_11, BitVec.add_zero, ↓reduceIte]
    exact hs2_12
  · intro a ha
    rw [ht, SymState.toState_getMem]
    simp only [rdSymT.res, memEval, Addr.eval, E.eval, hs2_11, BitVec.add_zero, ha, ↓reduceIte]
    rw [hmemB a, hmemD a]
  · exact (RegsPreserved.trans (c := [.x2, .x11, .x12, .x14, .x15]) hregD hregB (by decide) (by decide)).trans
      hregT (by decide) (by decide)

private theorem dw_addr_ne {k d : Nat} (hk : k ≠ d) (hd : d < 131) (hk' : k < 131) :
    BitVec.ofNat 64 (0xfff700 + 8 * k) ≠ BitVec.ofNat 64 (0xfff700 + 8 * d) :=
  ofNat_ne (by omega) (by omega) (by omega)

/-- A dword store below `0xfffb18` leaves the image data bytes alone. -/
private theorem data_byte_of_store {s t : MachineState} {d : Nat} (hd : d < 131)
    (hm : ∀ a, a ≠ BitVec.ofNat 64 (0xfff700 + 8 * d) → t.getMem a = s.getMem a) (i : Nat) (hi : i < 672) :
    t.getByte (BitVec.ofNat 64 (0xfffd60 + i)) = s.getByte (BitVec.ofNat 64 (0xfffd60 + i)) := by
  unfold MachineState.getByte
  rw [hm _ (fun h => by
    have h' := congrArg BitVec.toNat h
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
    omega)]

/-- Dwords `d .. 130`. -/
private theorem rd_loop {image : Image} {R : Word} {exitWord : BitVec 32} (hcode : CodeAt image R (rodecCode exitWord)) :
    ∀ n d (s : MachineState), d + n = 130 → s.pc = R + 12#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + lebOff d) →
      s.getReg .x11 = BitVec.ofNat 64 (0xfff700 + 8 * d) →
      s.getReg .x13 = BitVec.ofNat 64 0xfffb18 → s.getReg .x19 = 95#64 →
      (∀ k < d, s.getMem (BitVec.ofNat 64 (0xfff700 + 8 * k)) = rodataWord k) →
      (∀ i, lebOff d ≤ i → i < 672 →
        s.getByte (BitVec.ofNat 64 (0xfffd60 + i)) = lebBytes.getD i 0#8) →
      ∃ t, Steps image s (stepsRemaining (n+1) d) (cyclesRemaining (n+1) d) t ∧
        t.pc = R + 56#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (0xfffd60 + 360) ∧
        t.getReg .x11 = BitVec.ofNat 64 (0xfff700 + 8 * 131) ∧
        (∀ k < 131, t.getMem (BitVec.ofNat 64 (0xfff700 + 8 * k)) = rodataWord k) ∧
        (∀ i, 360 ≤ i → i < 672 →
          t.getByte (BitVec.ofNat 64 (0xfffd60 + i)) = lebBytes.getD i 0#8) ∧
        (∀ a : Word, a.toNat < 0xfff700 → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2, .x11, .x12, .x14, .x15] s t := by
  intro n
  induction n with
  | zero =>
    intro d s hdn hpc hsp ha1 ha3 hrad hwords hbytes
    obtain rfl : d = 130 := by omega
    obtain ⟨t, hst, htpc, ht2, ht11, htw, htm, hreg⟩ := rd_dword hcode 130 (by decide) s hpc hsp ha1 ha3 hrad hwords
      (fun i h1 h2 => hbytes i h1 (by omega))
    refine ⟨t, Steps.of_eq hst (by simp [stepsRemaining]) (by simp [cyclesRemaining]),
      by rw [htpc]; rfl, by rw [ht2, lebOff_last], ht11, ?_, ?_, ?_, hreg⟩
    · intro k hk
      by_cases hk5 : k = 130
      · rw [hk5]; exact htw
      · rw [htm _ (dw_addr_ne hk5 (by decide) hk)]; exact hwords k (by omega)
    · intro i h1 h2
      rw [data_byte_of_store (by decide) htm i h2]
      exact hbytes i (by have h := (rows 130 (by decide)).1; change lebOff 130 < lebOff 131 at h; rw [lebOff_last] at h; omega) h2
    · intro a ha
      exact htm a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
  | succ n ih =>
    intro d s hdn hpc hsp ha1 ha3 hrad hwords hbytes
    obtain ⟨hlt, hle, _⟩ := rows d (by omega)
    change lebOff d < lebOff (d+1) at hlt
    obtain ⟨t1, hst1, ht1pc, ht12, ht111, ht1w, ht1m, hreg1⟩ := rd_dword hcode d (by omega) s hpc hsp ha1 ha3 hrad hwords
      (fun i h1 h2 => hbytes i h1 (by omega))
    have ht1pc' : t1.pc = R + 12#64 := by rw [ht1pc, if_pos (by omega)]
    obtain ⟨t, hst, htpc, ht2, ht11, htw, httail, htm, hreg⟩ := ih (d + 1) t1 (by omega) ht1pc' ht12 ht111
      (by rw [hreg1 .x13 (by decide), ha3])
      (by rw [hreg1 .x19 (by decide), hrad])
      (fun k hk => by
        by_cases hkd : k = d
        · rw [hkd]; exact ht1w
        · rw [ht1m _ (dw_addr_ne hkd (by omega) (by omega))]; exact hwords k (by omega))
      (fun i h1 h2 => by
        rw [data_byte_of_store (by omega) ht1m i h2]
        exact hbytes i (by omega) h2)
    refine ⟨t, Steps.of_eq (hst1.trans hst) (by simp [stepsRemaining]) (by simp [cyclesRemaining]), htpc, ht2, ht11, htw, httail, fun a ha => ?_,
      hreg1.trans hreg (fun _ h => h) (fun _ h => h)⟩
    rw [htm a ha, ht1m a (fun h => by rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega)]


def packedTail : List Byte := lebBytes.drop 360

def lowDelta (b : Byte) : Word := b.zeroExtend 64 &&& 7#64
def highDelta (b : Byte) : Word := b.zeroExtend 64 >>> 3
def nextHigh (a : Word) (b : Byte) : Word := a + highDelta b

/-- The sum is stored as a halfword before masking the carry into the next row. -/
def carryHigh (w : Word) : Word := w &&& 2047#64
def fmtHalf (w : Word) : List Byte := [w.truncate 8, (w >>> 8).truncate 8]

def lowBytes (a : Word) : List Byte → List Byte
  | [] => []
  | b :: rest => let w := a + lowDelta b; fmtHalf w ++ lowBytes w rest

def highBytes (a : Word) : List Byte → List Byte
  | [] => []
  | b :: rest => let w := nextHigh a b; fmtHalf w ++ highBytes (carryHigh w) rest

def tailSteps : List Byte → Nat
  | [] => 0
  | _ :: rest => 11 + tailSteps rest

theorem tail_length : packedTail.length = 312 := by decide +kernel

theorem exact_low : lowBytes 0#64 packedTail =
    (ShrincsGolfCandidate.M167_2832.Machine.Images.rodataBytes.drop 1048).take 624 := by decide +kernel

theorem exact_high : highBytes 0#64 packedTail =
    ShrincsGolfCandidate.M167_2832.Machine.Images.rodataBytes.drop 1672 := by decide +kernel

theorem steps_exact : tailSteps packedTail = 3432 := by decide +kernel

private def tailInitCode := ((rodecCode 0#32).drop 14).take 1
shrincs_block tailInitSym := symRun {} tailInitCode 0x1000#64 2

private def readCode := ((rodecCode 0#32).drop 16).take 5
shrincs_block readSym := symRun {} readCode 0x1000#64 6

theorem readPair {image : Image} {R : Word} {exitWord : BitVec 32} (hcode : CodeAt image R (rodecCode exitWord))
    (s : MachineState) (src : Nat) (b : Byte)
    (hpc : s.pc = R + 60#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 src)
    (hb : s.getByte (BitVec.ofNat 64 src) = b)
    (hsafe : src < MEMORY_BYTES) :
    ∃ t, Steps image s 6 6 t ∧
      t.pc = R + 84#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (src+1) ∧
      t.getReg .x17 = s.getReg .x17 + lowDelta b ∧
      t.getReg .x16 = nextHigh (s.getReg .x16) b ∧
      RegsPreserved [.x2,.x17,.x14,.x15,.x16] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hf : fetch image s = some (.base (.LBU .x14 .x2 0#12)) :=
    atWord hcode (i := 15) (word := 0x00014703#32) rfl rfl hpc
  have haddr : s.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 src := by
    rw [hsp, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hfit : accessValid (s.getReg .x2 + signExtend12 0#12) 1 = true := by
    rw [haddr]
    apply accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hsafe; omega)]; omega)
    exact Nat.mod_one _
  have hload := Steps.of_lbu hf hfit
  rw [haddr, hb] at hload
  set u := (s.setReg .x14 (b.zeroExtend 64)).setPC (s.pc+4#64) with hu
  have hupc : u.pc = R + 64#64 := by change s.pc + 4#64 = _; rw [hpc,BitVec.add_assoc]; rfl
  have hu14 : u.getReg .x14 = b.zeroExtend 64 := by
    rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have keep : ∀ q, q ≠ .x14 → u.getReg q = s.getReg q := fun q h => by
    rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)]
  have hum : ∀ a, u.getMem a = s.getMem a := fun a => by
    rw [hu, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hsym := symRun_reloc readSym (show allPcIndep readCode = true from rfl)
    (CodeAt.sub hcode 16 5 (by change _ ≤ 34; decide)) u hupc (by simp [Result.obligs, readSym.res, Oblig.all])
  set v := readSym.res.st.toState u
    (readSym.res.pc.eval u + ((R + BitVec.ofNat 64 (4*16)) - 0x1000#64)) with hv
  have hsteps : Steps image s 6 6 v := Steps.of_eq (hload.trans hsym) rfl rfl
  have hvpc : v.pc = R + 84#64 := by
    rw [hv, SymState.toState_pc]
    simp only [readSym.res, E.eval]
    bv_omega
  have hv2 : v.getReg .x2 = BitVec.ofNat 64 (src+1) := by
    rw [hv, SymState.toState_getReg]
    simp only [readSym.res, RegFile.get, E.eval, BinOp.eval, keep .x2 (by decide), hsp, bv_ofNat_add]
  have hv12 : v.getReg .x17 = s.getReg .x17 + lowDelta b := by
    rw [hv, SymState.toState_getReg]
    simp [readSym.res, RegFile.get, E.eval, BinOp.eval, lowDelta, hu14, keep .x17 (by decide)]
  have hv16 : v.getReg .x16 = s.getReg .x16 + highDelta b := by
    rw [hv, SymState.toState_getReg]
    simp [readSym.res, RegFile.get, E.eval, BinOp.eval, highDelta, hu14, keep .x16 (by decide)]
  have hvR : RegsPreserved [.x2,.x17,.x14,.x15,.x16] s v := by
    have hr := SymState.regsPreserved
      (show regFilePreserved [.x2,.x17,.x14,.x15,.x16] readSym.res.st.regs = true from rfl) u
      (readSym.res.pc.eval u + ((R + BitVec.ofNat 64 (4*16)) - 0x1000#64))
    intro i hi; exact (hr i hi).trans (keep i fun h => hi (by simp [h]))
  have hvm : ∀ a, v.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil (show readSym.res.st.mem = [] from rfl) u _ a).trans (hum a)
  exact ⟨v, hsteps, hvpc, hv2, hv12, by simpa [nextHigh] using hv16, hvR, hvm⟩

theorem writePair {image : Image} {R : Word} {exitWord : BitVec 32} (hcode : CodeAt image R (rodecCode exitWord))
    (s : MachineState) (lo hi : Nat)
    (hpc : s.pc = R + 84#64)
    (hl : s.getReg .x11 = BitVec.ofNat 64 lo) (hh : hi = lo + 624)
    (hfit : hi+2 ≤ MEMORY_BYTES)
    (hl2 : lo % 2 = 0) (hh2 : hi % 2 = 0) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = R + 92#64 ∧
      (∀ r, t.getReg r = s.getReg r) ∧
      (∀ j < 2, t.getByte (BitVec.ofNat 64 (lo+j)) = (fmtHalf (s.getReg .x17)).getD j 0#8) ∧
      (∀ j < 2, t.getByte (BitVec.ofNat 64 (hi+j)) = (fmtHalf (s.getReg .x16)).getD j 0#8) ∧
      (∀ a, a.toNat < lo ∨ lo+2 ≤ a.toNat → a.toNat < hi ∨ hi+2 ≤ a.toNat →
        t.getByte a = s.getByte a) ∧
      (∀ a, a ≠ alignToDword (BitVec.ofNat 64 lo) → a ≠ alignToDword (BitVec.ofNat 64 hi) →
        t.getMem a = s.getMem a) := by
  have hf : fetch image s = some (.base (.SH .x11 .x17 0#12)) :=
    atWord hcode (i := 21) (word := 0x01159023#32) rfl rfl hpc
  obtain ⟨u, hu, hup, hur, hu0, hu1, huo, hum⟩ := sh_step hf
    (by rw [hl,show signExtend12 0#12 = 0#64 from rfl,BitVec.add_zero])
    (by unfold MEMORY_BYTES at hfit; omega) hl2 rfl
  have hupc : u.pc = R + 88#64 := by rw [hup,hpc,BitVec.add_assoc]; rfl
  have hfh : fetch image u = some (.base (.SH .x11 .x16 624#12)) :=
    atWord hcode (i := 22) (word := 0x27059823#32) rfl rfl hupc
  obtain ⟨t, ht, htp, htr, ht0, ht1, hto, htm⟩ := sh_step hfh
    (by rw [hur,hl,show signExtend12 624#12 = 624#64 from rfl,hh,bv_ofNat_add])
    hfit hh2 (hur .x16)
  have hlo : ∀ j < 2, (BitVec.ofNat 64 (lo+j)).toNat = lo+j := fun j hj =>
    bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hfit; omega)
  have hhi : ∀ j < 2, (BitVec.ofNat 64 (hi+j)).toNat = hi+j := fun j hj =>
    bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hfit; omega)
  refine ⟨t, hu.trans ht, by rw [htp,hupc,BitVec.add_assoc]; rfl, fun r => (htr r).trans (hur r),
    ?_, ?_, ?_, fun a h0 h1 => (htm a h1).trans (hum a h0)⟩
  · intro j hj
    rw [hto _ (fun he => by have h := congrArg BitVec.toNat he; rw [hlo j hj, ← Nat.add_zero hi, hhi 0 (by decide)] at h; omega)
          (fun he => by have h := congrArg BitVec.toNat he; rw [hlo j hj, hhi 1 (by decide)] at h; omega)]
    interval_cases j
    · simpa [fmtHalf] using hu0
    · exact hu1
  · intro j hj
    interval_cases j
    · simpa [fmtHalf] using ht0
    · exact ht1
  · intro a ha hb
    have hneLo : ∀ j < 2, a ≠ BitVec.ofNat 64 (lo+j) := fun j hj he => by
      rw [he, hlo j hj] at ha; omega
    have hneHi : ∀ j < 2, a ≠ BitVec.ofNat 64 (hi+j) := fun j hj he => by
      rw [he, hhi j hj] at hb; omega
    exact (hto _ (by simpa using hneHi 0 (by decide)) (hneHi 1 (by decide))).trans
      (huo _ (by simpa using hneLo 0 (by decide)) (hneLo 1 (by decide)))

private def footerCode := ((rodecCode 0#32).drop 23).take 3
shrincs_block footerSym := symRun {} footerCode 0x1000#64 4

theorem advancePair {image : Image} {R : Word} {exitWord : BitVec 32} (hcode : CodeAt image R (rodecCode exitWord))
    (s : MachineState) (lo : Nat)
    (hpc : s.pc = R + 92#64)
    (hl : s.getReg .x11 = BitVec.ofNat 64 lo) (hend : s.getReg .x12 = BitVec.ofNat 64 0xfffd88)
    (hlo : lo+2 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 3 3 t ∧
      t.pc = (if lo+2 < 0xfffd88 then R + 60#64 else R + 104#64) ∧
      t.getReg .x11 = BitVec.ofNat 64 (lo+2) ∧
      t.getReg .x16 = carryHigh (s.getReg .x16) ∧
      RegsPreserved [.x11,.x16] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hst := symRun_reloc footerSym (show allPcIndep footerCode = true from rfl)
    (CodeAt.sub hcode 23 3 (by change _ ≤ 34; decide)) s hpc (by simp [Result.obligs, footerSym.res, Oblig.all])
  set t := footerSym.res.st.toState s
    (footerSym.res.pc.eval s + ((R + BitVec.ofNat 64 (4*23)) - 0x1000#64)) with ht
  refine ⟨t, Steps.of_eq hst rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]
    simp only [footerSym.res,E.eval,CmpOp.eval,BinOp.eval,hl,hend,bv_ofNat_add]
    have eq : BitVec.ult (BitVec.ofNat 64 (lo+2)) (BitVec.ofNat 64 0xfffd88) = decide (lo+2 < 0xfffd88) := by
      unfold BitVec.ult
      rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hlo; omega),
          bv_ofNat_toNat_of_lt (by decide : 0xfffd88 < 2^64)]
    by_cases h : lo+2 < 0xfffd88 <;> simp [eq,h] <;> bv_omega
  · rw [ht, SymState.toState_getReg]
    simp only [footerSym.res,RegFile.get,E.eval,BinOp.eval,hl,bv_ofNat_add]
  · rw [ht, SymState.toState_getReg]
    simp [footerSym.res,RegFile.get,E.eval,BinOp.eval,carryHigh]
  · exact SymState.regsPreserved (show regFilePreserved [.x11,.x16] footerSym.res.st.regs = true from rfl) s _
  · exact SymState.memEq_of_nil (show footerSym.res.st.mem = [] from rfl) s _

theorem stepPair {image : Image} {R : Word} {exitWord : BitVec 32} (hcode : CodeAt image R (rodecCode exitWord))
    (s : MachineState) (lo hi src : Nat) (b : Byte)
    (hpc : s.pc = R + 60#64)
    (hl : s.getReg .x11 = BitVec.ofNat 64 lo) (hend : s.getReg .x12 = BitVec.ofNat 64 0xfffd88) (hh : hi = lo + 624)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 src)
    (hb : s.getByte (BitVec.ofNat 64 src) = b)
    (hhi : hi+2 ≤ MEMORY_BYTES) (hs : src < MEMORY_BYTES)
    (hl2 : lo % 2 = 0) (hh2 : hi % 2 = 0) :
    ∃ t, Steps image s 11 11 t ∧
      t.pc = (if lo+2 < 0xfffd88 then R + 60#64 else R + 104#64) ∧
      t.getReg .x11 = BitVec.ofNat 64 (lo+2) ∧ t.getReg .x12 = BitVec.ofNat 64 0xfffd88 ∧
      t.getReg .x2 = BitVec.ofNat 64 (src+1) ∧
      t.getReg .x17 = s.getReg .x17 + lowDelta b ∧ t.getReg .x16 = carryHigh (nextHigh (s.getReg .x16) b) ∧
      (∀ j < 2, t.getByte (BitVec.ofNat 64 (lo+j)) = (fmtHalf (s.getReg .x17 + lowDelta b)).getD j 0#8) ∧
      (∀ j < 2, t.getByte (BitVec.ofNat 64 (hi+j)) = (fmtHalf (nextHigh (s.getReg .x16) b)).getD j 0#8) ∧
      (∀ a, a.toNat < lo ∨ lo+2 ≤ a.toNat → a.toNat < hi ∨ hi+2 ≤ a.toNat →
        t.getByte a = s.getByte a) ∧
      (∀ a, a ≠ alignToDword (BitVec.ofNat 64 lo) → a ≠ alignToDword (BitVec.ofNat 64 hi) →
        t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2,.x11,.x17,.x14,.x15,.x16,.x12] s t := by
  obtain ⟨u, hu, hup, hu2, hu12, hu16, hur, hum⟩ := readPair hcode s src b hpc hsp hb hs
  have uhl := (hur .x11 (by decide)).trans hl
  obtain ⟨v, hv, hvp, hvr, hvlo, hvhi, hvo, hvm⟩ :=
    writePair hcode u lo hi hup uhl hh hhi hl2 hh2
  obtain ⟨t, ht, htp, htlo, ht16, htr, htm⟩ := advancePair hcode v lo
    hvp ((hvr .x11).trans uhl) ((hvr .x12).trans ((hur .x12 (by decide)).trans hend)) (by omega)
  refine ⟨t, Steps.of_eq ((hu.trans hv).trans ht) (by omega) (by omega), htp, htlo, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [htr .x12 (by decide), hvr, hur .x12 (by decide), hend]
  · rw [htr .x2 (by decide), hvr, hu2]
  · rw [htr .x17 (by decide), hvr, hu12]
  · rw [ht16, hvr, hu16]
  · intro j hj; rw [getByte_of_memEq htm, hvlo j hj, hu12]
  · intro j hj; rw [getByte_of_memEq htm, hvhi j hj, hu16]
  · intro a h0 h1; rw [getByte_of_memEq htm, hvo a h0 h1, getByte_of_memEq hum]
  · intro a h0 h1; rw [htm, hvm a h0 h1, hum]
  · intro r hr; rw [htr r (by simp_all), hvr, hur r (by simp_all)]

theorem rebuildTail {image : Image} {R : Word} {exitWord : BitVec 32} (hcode : CodeAt image R (rodecCode exitWord)) :
    ∀ (l : List Byte) (k : Nat) (s : MachineState), k+l.length = 312 → l ≠ [] →
      s.pc = R + 60#64 →
      s.getReg .x2 = BitVec.ofNat 64 (0xfffec8+k) →
      s.getReg .x11 = BitVec.ofNat 64 (0xfffb18+2*k) →
      s.getReg .x12 = BitVec.ofNat 64 0xfffd88 →
      (∀ i < l.length, s.getByte (BitVec.ofNat 64 (0xfffec8+k+i)) = l.getD i 0#8) →
      ∃ t, Steps image s (tailSteps l) (tailSteps l) t ∧
        t.pc = R + 104#64 ∧
        t.getReg .x11 = BitVec.ofNat 64 0xfffd88 ∧
        (∀ j < 2*l.length, t.getByte (BitVec.ofNat 64 (0xfffb18+2*k+j)) =
          (lowBytes (s.getReg .x17) l).getD j 0#8) ∧
        (∀ j < 2*l.length, 0 ≤ 2*k+j →
          t.getByte (BitVec.ofNat 64 (0xfffd88+2*k+j)) = (highBytes (s.getReg .x16) l).getD j 0#8) ∧
        (∀ a : Word, a.toNat < 0xfffb18+2*k ∨
          (0xfffd88 ≤ a.toNat ∧ a.toNat < 0xfffd88+2*k) → t.getByte a = s.getByte a) ∧
        (∀ a : Word, a.toNat < 0xfffb18 → t.getMem a = s.getMem a) ∧
        RegsPreserved [.x2,.x11,.x17,.x14,.x15,.x16,.x12] s t := by
  intro l
  induction l with
  | nil => intro k s _ hne; exact absurd rfl hne
  | cons b l ih =>
    intro k s hkl _ hpc hsp hlo hhi hbytes
    have hlen : k+(l.length+1) = 312 := hkl
    have hf : 0xfffd88+2*k+2 ≤ MEMORY_BYTES := by unfold MEMORY_BYTES; omega
    have hbs : s.getByte (BitVec.ofNat 64 (0xfffec8+k)) = b := by
      simpa using hbytes 0 (Nat.succ_pos _)
    obtain ⟨u, hu, hup, hu11, hu17, hu2, hu12, hu16, hulo, huhi, huo, hum, hur⟩ :=
      stepPair hcode s (0xfffb18+2*k) (0xfffd88+2*k) (0xfffec8+k) b hpc hlo hhi (by omega) hsp hbs
        hf (by unfold MEMORY_BYTES; omega) (by omega) (by omega)
    have frame : ∀ a : Word, a.toNat < 0xfffb18+2*k ∨
        (0xfffd88 ≤ a.toNat ∧ a.toNat < 0xfffd88+2*k) → u.getByte a = s.getByte a := by
      intro a ha; exact huo a (by omega) (by omega)
    have mem : ∀ a : Word, a.toNat < 0xfffb18 → u.getMem a = s.getMem a := by
      intro a ha
      apply hum
      · intro he
        rw [he, alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at ha
        omega
      · intro he
        rw [he, alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at ha
        omega
    by_cases hnil : l = []
    · subst l
      have hk : k = 311 := by have h : k+(0+1) = 312 := hlen; omega
      refine ⟨u, Steps.of_eq hu (by simp [tailSteps]) (by simp [tailSteps]), ?_, ?_, ?_, ?_, frame, mem, hur⟩
      · rw [hup, if_neg (by omega)]
      · rw [hu11, hk]
      · intro j hj; exact hulo j (by simpa using hj)
      · intro j hj _; exact huhi j (by simpa using hj)
    · have hn : 0 < l.length := List.length_pos_iff_ne_nil.mpr hnil
      have hup' : u.pc = R + 60#64 := by rw [hup, if_pos (by omega)]
      obtain ⟨t, ht, htp, ht11, htlo, hthi, htframe, htmem, htr⟩ :=
        ih (k+1) u (by omega) hnil hup' (by rw [hu2,Nat.add_assoc])
          (by rw [hu11]; congr 1) hu17
          (fun i hi => by
            rw [show 0xfffec8+(k+1)+i = 0xfffec8+k+(i+1) by omega,
              huo _ (by right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
                (by right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
            exact hbytes (i+1) (Nat.succ_lt_succ hi))
      refine ⟨t, Steps.of_eq (hu.trans ht) (by simp [tailSteps])
        (by simp [tailSteps]), htp, ht11, ?_, ?_, ?_,
        fun a ha => (htmem a ha).trans (mem a ha), hur.trans htr (fun _ h => h) (fun _ h => h)⟩
      · intro j hj
        have hj' : j < 2*(l.length+1) := hj
        rcases j with _ | _ | j
        · exact (htframe _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (hulo 0 (by decide))
        · exact (htframe _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (hulo 1 (by decide))
        · have h := htlo j (by omega)
          rw [hu12,show 0xfffb18+2*(k+1)+j = 0xfffb18+2*k+(j+1+1) by omega] at h
          exact h
      · intro j hj hg
        have hj' : j < 2*(l.length+1) := hj
        rcases j with _ | _ | j
        · exact (htframe _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (huhi 0 (by decide))
        · exact (htframe _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (huhi 1 (by decide))
        · have h := hthi j (by omega) (by omega)
          rw [hu16,show 0xfffd88+2*(k+1)+j = 0xfffd88+2*k+(j+1+1) by omega] at h
          exact h
      · intro a ha
        exact (htframe a (by omega)).trans (frame a ha)

theorem initialDecoderRegister (sub : Submission) (p : Program) (inp : Input sub.sizes p) :
    (initialState sub p inp).getReg .x16 = 0#64 := by
  have different : Reg.x2 ≠ Reg.x16 := by decide
  cases p <;> rcases inp with _ | ⟨_, _⟩ <;>
    simp only [initialState, inputBuffers, List.foldl_cons, List.foldl_nil,
      MachineState.getReg_setReg_ne _ _ _ _ different, MachineState.getReg_writeBytesAsWords] <;> rfl

theorem initialTailLow (sub : Submission) (p : Program) (inp : Input sub.sizes p) :
    (initialState sub p inp).getReg .x17 = 0#64 := by
  have different : Reg.x2 ≠ Reg.x17 := by decide
  cases p <;> rcases inp with _ | ⟨_, _⟩ <;>
    simp only [initialState, inputBuffers, List.foldl_cons, List.foldl_nil,
      MachineState.getReg_setReg_ne _ _ _ _ different, MachineState.getReg_writeBytesAsWords] <;> rfl

theorem rd_run {image : Image} {R : Word} {exitWord : BitVec 32} (hcode : CodeAt image R (rodecCode exitWord))
    (s : MachineState) (hpc : s.pc = R) (hsp : s.getReg .x2 = 0xfffd60#64) (h16 : s.getReg .x16 = 0#64)
    (h17 : s.getReg .x17 = 0#64) (hleb : LebAt s) :
    ∃ t, Steps image s 6527 7541 t ∧ t.pc = R + 108#64 ∧ t.getReg .x2 = DATA_BASE ∧ RodataAt t ∧
      (∀ a : Word, a.toNat < 0xfff700 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x19] s t := by
  -- `addi a1, sp, -1840; addi a3, sp, -792`
  have hstP := symRun_reloc rdSymP rdIndepP (CodeAt.sub hcode 0 3 (by change _ ≤ 34; decide)) s
    (by rw [hpc]; exact (BitVec.add_zero R).symm) (by simp [Result.obligs, rdSymP.res, Oblig.all])
  set s1 := rdSymP.res.st.toState s (rdSymP.res.pc.eval s + ((R + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = R + 12#64 := by
    rw [hs1, SymState.toState_pc]; simp only [rdSymP.res, E.eval]; bv_omega
  have hregP : RegsPreserved [.x11, .x13, .x19] s s1 := SymState.regsPreserved rdPresP s _
  have hmemP : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rdMemNilP s _
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 (0xfff700 + 8 * 0) := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, hsp]; rfl
  have hs1_13 : s1.getReg .x13 = BitVec.ofNat 64 0xfffb18 := by
    rw [hs1, SymState.toState_getReg]; simp only [rdSymP.res, RegFile.get, E.eval, BinOp.eval, hsp]; rfl
  -- the dword stream
  obtain ⟨s2, hstL, hs2pc, hs2_2, hs2_11, hs2w, hs2tail, hs2m, hregL⟩ := rd_loop hcode 130 0 s1 rfl hs1pc
    (by rw [hregP .x2 (by decide), hsp]; rfl) hs1_11 hs1_13 (by rw [hs1, SymState.toState_getReg]; rfl) (fun k hk => absurd hk (Nat.not_lt_zero k))
    (fun i _ h2 => by rw [getByte_of_memEq hmemP]; exact hleb i h2)

  have hstQ := symRun_reloc tailInitSym (show allPcIndep tailInitCode = true from rfl)
    (CodeAt.sub hcode 14 1 (by change _ ≤ 34; decide)) s2 hs2pc (by simp [Result.obligs, tailInitSym.res, Oblig.all])
  set q := tailInitSym.res.st.toState s2
    (tailInitSym.res.pc.eval s2 + ((R + BitVec.ofNat 64 (4*14)) - 0x1000#64)) with hq
  have hqpc : q.pc = R + 60#64 := by
    rw [hq, SymState.toState_pc]; simp only [tailInitSym.res,E.eval]; bv_omega
  have hqR : RegsPreserved [.x12] s2 q :=
    SymState.regsPreserved (show regFilePreserved [.x12] tailInitSym.res.st.regs = true from rfl) s2 _
  have hqm : ∀ a, q.getMem a = s2.getMem a :=
    SymState.memEq_of_nil (show tailInitSym.res.st.mem = [] from rfl) s2 _
  have hq2 : q.getReg .x2 = BitVec.ofNat 64 0xfffec8 := by
    rw [hqR .x2 (by decide), hs2_2]
  have hq11 : q.getReg .x11 = BitVec.ofNat 64 0xfffb18 := by
    rw [hqR .x11 (by decide), hs2_11]
  have hq17 : q.getReg .x17 = 0#64 :=
    (hqR .x17 (by decide)).trans
      ((hregL .x17 (by decide)).trans ((hregP .x17 (by decide)).trans h17))
  have hq16 : q.getReg .x16 = 0#64 :=
    (hqR .x16 (by decide)).trans
      ((hregL .x16 (by decide)).trans ((hregP .x16 (by decide)).trans h16))
  have hq12 : q.getReg .x12 = BitVec.ofNat 64 0xfffd88 := by
    rw [hq, SymState.toState_getReg]
    simp only [tailInitSym.res,RegFile.get,E.eval,BinOp.eval,hs2_11]; rfl
  have input : ∀ i < packedTail.length,
      q.getByte (BitVec.ofNat 64 (0xfffec8+i)) = packedTail.getD i 0#8 := by
    intro i hi
    rw [tail_length] at hi
    rw [getByte_of_memEq hqm, show 0xfffec8+i = 0xfffd60+(360+i) by omega,
        hs2tail (360+i) (by omega) (by omega)]
    simp only [packedTail, List.getD_eq_getElem?_getD, List.getElem?_drop]
  obtain ⟨s3, hstI, hs3pc, hs3_11, hs3lo, hs3hi, _, hs3m, hregI⟩ :=
    rebuildTail hcode packedTail 0 q (by rw [tail_length]) (by decide) hqpc hq2 hq11 hq12 input
  have hstX := symRun_reloc rdSymX rdIndepX (CodeAt.sub hcode 26 1 (by change _ ≤ 34; decide)) s3
    hs3pc (by simp [Result.obligs, rdSymX.res, Oblig.all])
  set t := rdSymX.res.st.toState s3 (rdSymX.res.pc.eval s3 + ((R + BitVec.ofNat 64 (4*26)) - 0x1000#64)) with ht
  have hregX : RegsPreserved [.x2] s3 t := SymState.regsPreserved rdPresX s3 _
  have hmemX : ∀ a, t.getMem a = s3.getMem a := SymState.memEq_of_nil rdMemNilX s3 _
  refine ⟨t, Steps.of_eq ((((hstP.trans hstL).trans hstQ).trans hstI).trans hstX)
    (by simp [rdSymP.res, tailInitSym.res, rdSymX.res, head_steps, steps_exact])
    (by simp [rdSymP.res, tailInitSym.res, rdSymX.res, head_cycles, steps_exact]), ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht, SymState.toState_pc]; simp only [rdSymX.res,E.eval]; bv_omega
  · rw [ht, SymState.toState_getReg]; simp only [rdSymX.res,RegFile.get,E.eval,BinOp.eval,hs3_11]; rfl
  · refine rodataAt_of_words (fun k hk => ?_) (fun j hj => ?_)
    · rw [hmemX, hs3m _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hqm]
      exact hs2w k hk
    · rw [getByte_of_memEq hmemX]
      by_cases hs : j < 624
      · have h := hs3lo j (by rw [tail_length]; omega)
        rw [hq17,exact_low] at h
        simpa [List.getD_eq_getElem?_getD,List.getElem?_take,hs] using h
      · let i := j-624
        have h := hs3hi i (by rw [tail_length]; dsimp [i]; omega) (by omega)
        rw [hq16,exact_high,show 0xfffd88+2*0+i=0xfffb18+j by dsimp [i]; omega] at h
        simp only [List.getD_eq_getElem?_getD,List.getElem?_drop] at h ⊢
        rw [show 1672+i=1048+j by dsimp [i]; omega] at h
        exact h
  · intro a ha
    rw [hmemX,hs3m a (by omega),hqm,hs2m a ha,hmemP]
  · intro r hr
    rw [hregX r (by intro h; apply hr; simp at h ⊢; tauto),
        hregI r (by intro h; apply hr; simp at h ⊢; tauto),
        hqR r (by intro h; apply hr; simp at h ⊢; tauto),
        hregL r (by intro h; apply hr; simp at h ⊢; tauto),
        hregP r (by intro h; apply hr; simp at h ⊢; tauto)]

/-- The entry `jal ra, rodec`, the decoder, and its tail `j callee` (`6529` steps and `7543` cycles): the state the
original entry call would reach from a machine holding the table, with `ra`, `sp = DATA_BASE`,
`RodataAt`, and memory below `DATA_BASE` unchanged. -/
theorem rd_call {image : Image} {R : Word} {exitWord : BitVec 32} (hcode : CodeAt image R (rodecCode exitWord))
    (s : MachineState) (offC offT : BitVec 21)
    (hfC : fetch image s = some (.base (.JAL .x1 offC)))
    (hR : s.pc + signExtend21 offC = R)
    (hfT : ∀ t : MachineState, t.pc = R + 108#64 → fetch image t = some (.base (.JAL .x0 offT)))
    (hsp : s.getReg .x2 = 0xfffd60#64) (h16 : s.getReg .x16 = 0#64)
    (h17 : s.getReg .x17 = 0#64) (hleb : LebAt s) :
    ∃ t, Steps image s 6529 7543 t ∧ t.pc = R + 108#64 + signExtend21 offT ∧
      t.getReg .x1 = s.pc + 4#64 ∧ t.getReg .x2 = DATA_BASE ∧ RodataAt t ∧
      (∀ a : Word, a.toNat < 0xfff700 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x1, .x2, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x19] s t := by
  have h1 := Steps.of_jal_ra hfC
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 offC) with hs1
  have hs1r : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1_1 : s1.getReg .x1 = s.pc + 4#64 := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨s2, h2, hs2pc, hs2sp, hro, hmem, hreg⟩ := rd_run hcode s1 hR
    (by rw [hs1r .x2 (by decide), hsp]) ((hs1r .x16 (by decide)).trans h16)
    ((hs1r .x17 (by decide)).trans h17)
    (hleb.of_getMem_eq fun a _ => hs1m a)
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

/-! ### The decoder in the sign image -/

theorem codeAt_SG_rodec : CodeAt signImage 0x3520#64 (rodecCode 0xa9cfe06f#32) := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2376).take 34 = rodecCode 0xa9cfe06f#32 := by decide +kernel
  exact h ▸ List.take_prefix 34 (signImage.code.drop 2376)

/-- `j build_l3_heap` (`0x1828`). -/
theorem codeAt_SG_rodecTail : CodeAt signImage 0x358c#64 [0xa9cfe06f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2403).take 1 = [0xa9cfe06f#32] := by decide +kernel
  exact h ▸ List.take_prefix 1 (signImage.code.drop 2403)

theorem codeAt_VF_rodec : CodeAt verifyImage 0x2918#64 (rodecCode 0xb48ff06f#32) := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1606).take 34 = rodecCode 0xb48ff06f#32 := by decide +kernel
  exact h ▸ List.take_prefix 34 (verifyImage.code.drop 1606)

theorem codeAt_VF_rodecTail : CodeAt verifyImage 0x2984#64 [0xb48ff06f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1633).take 1 = [0xb48ff06f#32] := by decide +kernel
  exact h ▸ List.take_prefix 1 (verifyImage.code.drop 1633)


end ShrincsGolfCandidate.M167_2832.Machine.Rodec
